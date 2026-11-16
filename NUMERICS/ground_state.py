"""Unit-hopping mean-field model V(n)=U/2*n*(n-1-2*mu), x=1/U."""

import numpy as np
from tqdm.auto import tqdm

from settings import (
    ALPHA_MAX, DENSITY_LEVELS,
    HORIZONTAL_XMAX, MUMIN, MUMAX, SAMPLE_MU, SAMPLE_X, XMAX,
)


def _batch_size(cutoff):
    """Limit matrix workspace to roughly 32 MiB as the cutoff increases."""
    return max(1, min(2048, (32 * 1024**2) // (4 * 8 * (cutoff + 1)**2)))


def _inputs(*values):
    arrays = np.broadcast_arrays(*[np.asarray(v, dtype=float) for v in values])
    if any(not np.all(np.isfinite(v)) for v in arrays):
        raise ValueError("All parameters must be finite.")
    if np.any(arrays[0] <= 0):
        raise ValueError("x must be positive; x=0 is only a limiting axis.")
    return arrays[0].shape, [v.ravel() for v in arrays]


def _cutoff(cutoff, accuracy):
    cutoff = accuracy.cutoff if cutoff is None else cutoff
    if isinstance(cutoff, bool) or not isinstance(cutoff, (int, np.integer)) or cutoff < 1:
        raise ValueError("cutoff must be a positive integer.")
    return cutoff


def V(n, U, mu):
    """On-site potential V(n); U and mu broadcast with the occupation n."""
    return 0.5 * np.asarray(U) * np.asarray(n) * (np.asarray(n) - 1 - 2 * np.asarray(mu))


def ground_state(x, mu, alpha, cutoff=None, *, accuracy, progress=False):
    """Lowest unscaled eigenvalue and number-basis vector for h(alpha).

    h(alpha)=V(N)-alpha*(a+a*). Inputs broadcast; the vector's last axis
    corresponds to occupations 0,...,cutoff. At alpha=0, an atomic degeneracy
    does not select a unique ground vector.
    """
    cutoff = _cutoff(cutoff, accuracy)
    shape, (x, mu, alpha) = _inputs(x, mu, alpha)
    if np.any(alpha < 0):
        raise ValueError("alpha must be nonnegative.")
    n = np.arange(cutoff + 1)
    j = np.arange(cutoff)
    energies = np.empty(x.size)
    vectors = np.empty((x.size, cutoff + 1))
    batch_size = _batch_size(cutoff)
    starts = range(0, x.size, batch_size)
    for start in tqdm(starts, disable=not progress, desc="Source response", unit="batch"):
        stop = min(start + batch_size, x.size)
        matrix = np.zeros((stop-start, cutoff+1, cutoff+1))
        matrix[:, n, n] = V(n, 1., mu[start:stop, None])
        off_diagonal = -x[start:stop, None] * alpha[start:stop, None] * np.sqrt(n[1:])
        matrix[:, j, j + 1] = off_diagonal
        matrix[:, j + 1, j] = off_diagonal
        eigenvalues, eigenvectors = np.linalg.eigh(matrix)
        # The matrix is x*h(alpha); return the original unscaled energy.
        energies[start:stop] = eigenvalues[:, 0] / x[start:stop]
        vectors[start:stop] = eigenvectors[:, :, 0]
    return energies.reshape(shape), vectors.reshape(shape + (cutoff+1,))


def response(x, mu, alpha, cutoff=None, *, accuracy, progress=False):
    """Return m=<a>, rho=<N>, and e0(alpha)=alpha**2+lambda_min(h(alpha))."""
    cutoff = _cutoff(cutoff, accuracy)
    energy, vector = ground_state(x, mu, alpha, cutoff, accuracy=accuracy, progress=progress)
    n = np.arange(cutoff + 1)
    m = np.sum(np.sqrt(n[1:]) * vector[..., :-1] * vector[..., 1:], axis=-1)
    rho = np.sum(n * vector * vector, axis=-1)
    return m, rho, np.asarray(alpha, dtype=float) ** 2 + energy


def zero_source_susceptibility(x, mu):
    """Return chi(0)=m'(0), or +infinity at an atomic degeneracy."""
    shape, (x, mu) = _inputs(x, mu)
    n = np.maximum(0, np.ceil(mu)).astype(int)
    plus, minus = n - mu, mu - n + 1
    with np.errstate(divide="ignore", invalid="ignore"):
        chi = x * (n + 1) / plus
        occupied = n > 0
        chi[occupied] += x[occupied] * n[occupied] / minus[occupied]
    return chi.reshape(shape)


def susceptibility(x, mu, alpha, cutoff=None, *, accuracy, progress=False):
    """Return m'(0) at zero and m(alpha)/alpha otherwise.

    At alpha=alpha0 these give the MI and SF susceptibilities, respectively.
    """
    shape, (x, mu, alpha) = _inputs(x, mu, alpha)
    if np.any(alpha < 0):
        raise ValueError("alpha must be nonnegative.")
    chi = zero_source_susceptibility(x, mu).ravel().copy()
    positive = alpha > 0
    if np.any(positive):
        m, _, _ = response(x[positive], mu[positive], alpha[positive],
                           cutoff, accuracy=accuracy, progress=progress)
        chi[positive] = m / alpha[positive]
    return chi.reshape(shape)


def equilibrium(x, mu, cutoff=None, *, accuracy, progress=False):
    """Return alpha0, rho0, e0 using the zero-source criterion and bisection.

    Shapes follow broadcasting. The cutoff must leave at least one number
    state above the zero-source minimizing occupation.
    """
    cutoff = _cutoff(cutoff, accuracy)
    shape, (x, mu) = _inputs(x, mu)
    n = np.maximum(0, np.ceil(mu)).astype(int)
    if np.any(n >= cutoff):
        raise ValueError("Increase cutoff: the zero-source occupation is too high.")
    chi = zero_source_susceptibility(x, mu)
    alpha = np.zeros(x.size)
    rho = n.astype(float)
    energy = V(n, 1 / x, mu)
    active = np.flatnonzero(chi > 1 + accuracy.tolerance)
    batch_size = _batch_size(cutoff)
    starts = range(0, active.size, batch_size)
    # An explicit cutoff override also changes the initial bracket width.
    steps = max(accuracy.bisection_steps,
                int(np.ceil(np.log2(np.sqrt(cutoff) / accuracy.tolerance))) + 1)
    with tqdm(total=len(starts) * steps, disable=not progress,
              desc="Equilibrium", unit="step") as bar:
        for start in starts:
            take = active[start:start + batch_size]
            xx, mm = x[take], mu[take]
            lower = np.zeros(take.size)
            upper = np.full(take.size, np.sqrt(cutoff))
            for _ in range(steps):
                middle = (lower + upper) / 2
                m, _, _ = response(xx, mm, middle, cutoff, accuracy=accuracy)
                positive = m > middle
                lower = np.where(positive, middle, lower)
                upper = np.where(positive, upper, middle)
                bar.update()
            alpha[take] = (lower + upper) / 2
            _, rho[take], energy[take] = response(xx, mm, alpha[take], cutoff, accuracy=accuracy)
    return alpha.reshape(shape), rho.reshape(shape), energy.reshape(shape)


def boundary(n, *, accuracy):
    """Closed analytic n-th Mott boundary in coordinates (1/U, mu)."""
    if isinstance(n, bool) or not isinstance(n, (int, np.integer)) or n < 1:
        raise ValueError("n must be a positive integer.")
    t = np.linspace(0, np.pi, accuracy.boundary_points)
    r = np.cos(t)
    x = np.sin(t)**2 / (2*n + 1 + np.sqrt(4*n*(n+1) + r*r))
    return x, n - .5 - x/2 + r/2


def density_contours(xmax=XMAX, cutoff=None, *, accuracy, progress=False):
    """SF contours rho0=0.1,...,3.9, with analytic limiting endpoints.

    Integer-density curves begin at their Mott tips. Other curves begin on
    x=0 at mu=floor(rho0), where the atomic ground state is degenerate.
    """
    cutoff = _cutoff(cutoff, accuracy)
    xmax = float(xmax)
    if not np.isfinite(xmax) or xmax <= 0:
        raise ValueError("xmax must be finite and positive.")
    count = accuracy.contour_points
    targets = np.asarray(DENSITY_LEVELS)
    levels = np.repeat(targets, count)
    endpoints, x_parts = [], []
    for level in targets:
        if float(level).is_integer():
            tip = 1 / (2*level + 1 + 2*np.sqrt(level*(level+1)))
            endpoint = (tip, np.sqrt(level*(level+1)) - 1)
        else:
            endpoint = (0., np.floor(level))
        if xmax <= endpoint[0]:
            raise ValueError("xmax must exceed every requested Mott tip.")
        offset = min(accuracy.contour_offset, .1*(xmax-endpoint[0]))
        start = endpoint[0] + offset
        endpoints.append(endpoint)
        x_parts.append(start + (xmax-start)*np.linspace(0, 1, count)**1.2)
    x = np.concatenate(x_parts)
    lower, upper = levels - 1 - x, levels + .5
    for _ in range(9):
        low_rho = equilibrium(x, lower, cutoff, accuracy=accuracy, progress=progress)[1]
        high_rho = equilibrium(x, upper, cutoff, accuracy=accuracy, progress=progress)[1]
        bad_low, bad_high = low_rho > levels, high_rho < levels
        if not (np.any(bad_low) or np.any(bad_high)):
            break
        lower = np.where(bad_low, lower - .5, lower)
        upper = np.where(bad_high, upper + .5, upper)
    else:
        raise ValueError("Could not bracket all requested density levels.")
    steps = max(accuracy.bisection_steps,
                int(np.ceil(np.log2(np.max(upper-lower) / accuracy.tolerance))) + 1)
    for _ in tqdm(range(steps), disable=not progress, desc="Density contours", unit="step"):
        middle = (lower + upper) / 2
        below = equilibrium(x, middle, cutoff, accuracy=accuracy)[1] < levels
        lower = np.where(below, middle, lower)
        upper = np.where(below, upper, middle)
    mu = (lower + upper) / 2
    return [(float(level), np.r_[endpoints[i][0], x_parts[i]],
             np.r_[endpoints[i][1], mu[i*count:(i+1)*count]])
            for i, level in enumerate(targets)]


def phase_data(*, accuracy, progress=False):
    """Equilibrium fields at the centres of the phase-diagram grid cells."""
    rows, columns = accuracy.phase_grid
    x_edges = np.linspace(0, XMAX, columns + 1)
    mu_edges = np.linspace(MUMIN, MUMAX, rows + 1)
    x, mu = np.meshgrid((x_edges[:-1] + x_edges[1:]) / 2,
                        (mu_edges[:-1] + mu_edges[1:]) / 2)
    alpha0, rho0, energy = equilibrium(x, mu, accuracy=accuracy, progress=progress)
    fraction = np.divide(alpha0**2, rho0, out=np.full_like(rho0, np.nan), where=rho0 > 0)
    return {"x": x, "mu": mu, "alpha0": alpha0, "rho0": rho0,
            "energy": energy, "condensate_fraction": fraction}


def response_data(*, accuracy, progress=False):
    """Source responses and shifted energies for the six sample parameters."""
    alpha = np.linspace(0, ALPHA_MAX, accuracy.source_points)
    x = np.asarray(SAMPLE_X)
    m, _, energy = response(x[:, None], SAMPLE_MU, alpha[None, :],
                            accuracy=accuracy, progress=progress)
    alpha0, _, minimum = equilibrium(x, SAMPLE_MU, accuracy=accuracy, progress=progress)
    return {"alpha": alpha, "m": m, "alpha0": alpha0,
            "shifted_energy": energy - energy[:, :1],
            "shifted_minimum": minimum - energy[:, 0]}


def horizontal_data(*, accuracy, progress=False):
    """Equilibrium observables at mu=1/2, with exact x=0 limiting values."""
    if SAMPLE_MU != 0.5:
        raise ValueError("The horizontal plot uses the x=0 limits at SAMPLE_MU=0.5.")
    critical = 1 / float(zero_source_susceptibility(1., SAMPLE_MU))
    # Resolve the continuous onset of the order parameter.
    offsets = np.geomspace(accuracy.onset_offset, min(.08, critical*.4),
                           accuracy.onset_points)
    x = np.unique(np.r_[np.linspace(0, HORIZONTAL_XMAX, accuracy.horizontal_points),
                        SAMPLE_X, critical, critical-offsets, critical+offsets])
    x = x[(x >= 0) & (x <= HORIZONTAL_XMAX)]
    alpha0, rho0, energy = equilibrium(x[1:], SAMPLE_MU,
                                       accuracy=accuracy, progress=progress)
    fraction = np.divide(alpha0**2, rho0, out=np.full_like(rho0, np.nan), where=rho0 > 0)
    return {
        "x": x, "alpha0": np.r_[0., alpha0],
        "rho0": np.r_[1., rho0],
        "condensate_fraction": np.r_[0., fraction],
        # In MI, e0/U=x*e0=-1/2, including the x=0 limit.
        "energy_over_U": np.r_[-.5, x[1:] * energy],
        "critical": critical,
    }
