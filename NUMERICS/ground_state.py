"""Unit-interaction mean-field model with hopping x=J and chemical potential mu."""

import numpy as np
from tqdm.auto import tqdm

import state_cache
from settings import (
    ALPHA_MAX, DENSITY_LEVELS, atomic_detuning, critical_hopping, density_levels,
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


def V(n, J, mu):
    """On-site potential V(n); J and mu broadcast with the occupation n."""
    n = np.asarray(n)
    return 0.5 * n * (n - 1) - atomic_detuning(J, mu) * n


def ground_state(x, mu, alpha, cutoff=None, *, accuracy, progress=False):
    """Lowest unscaled eigenvalue and number-basis vector for h(alpha).

    h(alpha)=V(N)-J*alpha*(a+a*). Inputs broadcast; the vector's last axis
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
        matrix[:, n, n] = V(n, x[start:stop, None], mu[start:stop, None])
        off_diagonal = -x[start:stop, None] * alpha[start:stop, None] * np.sqrt(n[1:])
        matrix[:, j, j + 1] = off_diagonal
        matrix[:, j + 1, j] = off_diagonal
        eigenvalues, eigenvectors = np.linalg.eigh(matrix)
        energies[start:stop] = eigenvalues[:, 0]
        # Perron ground states have a nonnegative representative, including
        # canonical number states returned by eigh at zero source.
        vector = np.abs(eigenvectors[:, :, 0])
        vectors[start:stop] = vector / np.linalg.norm(vector, axis=-1, keepdims=True)
    return energies.reshape(shape), vectors.reshape(shape + (cutoff+1,))


def _observables(vector):
    n = np.arange(vector.shape[-1])
    m = np.sum(np.sqrt(n[1:]) * vector[..., :-1] * vector[..., 1:], axis=-1)
    rho = np.sum(n * vector * vector, axis=-1)
    return m, rho


def response(x, mu, alpha, cutoff=None, *, accuracy, progress=False):
    """Return m=<a>, rho=<N>, and e0(alpha)=J*alpha**2+lambda_min(h(alpha))."""
    cutoff = _cutoff(cutoff, accuracy)
    energy, vector = ground_state(x, mu, alpha, cutoff, accuracy=accuracy, progress=progress)
    m, rho = _observables(vector)
    return m, rho, np.asarray(x) * np.asarray(alpha, dtype=float) ** 2 + energy


def zero_source_susceptibility(x, mu):
    """Return chi(0)=m'(0), or +infinity at an atomic degeneracy."""
    shape, (x, mu) = _inputs(x, mu)
    delta = atomic_detuning(x, mu)
    n = np.maximum(0, np.ceil(delta)).astype(int)
    plus, minus = n - delta, delta - (n - 1)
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


def equilibrium(x, mu, cutoff=None, *, accuracy, progress=False, return_state=False):
    """Return alpha0, rho0, e0 using the zero-source criterion and bisection.

    Shapes follow broadcasting. The cutoff must leave at least one number
    state above the zero-source minimizing occupation. With return_state=True,
    append the normalized nonnegative number-basis vector to the usual tuple.
    """
    cutoff = _cutoff(cutoff, accuracy)
    shape, (x, mu) = _inputs(x, mu)
    n = np.maximum(0, np.ceil(atomic_detuning(x, mu))).astype(int)
    if np.any(n >= cutoff):
        raise ValueError("Increase cutoff: the zero-source occupation is too high.")
    chi = zero_source_susceptibility(x, mu)
    alpha = np.zeros(x.size)
    rho = n.astype(float)
    energy = V(n, x, mu)
    if return_state:
        vector = np.zeros((x.size, cutoff + 1))
        vector[np.arange(x.size), n] = 1.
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
            linear_energy, final_vector = ground_state(xx, mm, alpha[take], cutoff,
                                                       accuracy=accuracy)
            _, rho[take] = _observables(final_vector)
            energy[take] = xx * alpha[take]**2 + linear_energy
            if return_state:
                vector[take] = final_vector
    result = alpha.reshape(shape), rho.reshape(shape), energy.reshape(shape)
    return (*result, vector.reshape(shape + (cutoff + 1,))) if return_state else result


def boundary(n, *, accuracy):
    """Closed analytic n-th Mott boundary in coordinates (J, mu)."""
    if isinstance(n, bool) or not isinstance(n, (int, np.integer)) or n < 1:
        raise ValueError("n must be a positive integer.")
    t = np.linspace(0, np.pi, accuracy.boundary_points)
    r = np.cos(t)
    x = np.sin(t)**2 / (2*n + 1 + np.sqrt(4*n*(n+1) + r*r))
    return x, n - .5 + x/2 + r/2


def density_contours(xmax=XMAX, cutoff=None, *, accuracy, progress=False, cache_dir=None):
    """Density contours, optionally persisted as lossless numeric arrays."""
    if cache_dir is None:
        return _density_contours(xmax, cutoff, accuracy=accuracy, progress=progress)
    cutoff = _cutoff(cutoff, accuracy)
    metadata = state_cache.dataset_metadata(accuracy, "density_contours",
                                            xmax=float(xmax), cutoff=int(cutoff))
    metadata["parameters"]["phase_mu_range"] = [float(MUMIN), float(MUMAX)]
    metadata["parameters"]["density_levels"] = list(density_levels(xmax, MUMAX))
    metadata["contour_storage"] = "packed-segments-v1"
    data = state_cache.load(cache_dir, metadata, "density_contours")
    if data is None:
        contours = _density_contours(xmax, cutoff, accuracy=accuracy, progress=progress)
        lengths = [len(item[1]) for item in contours]
        data = {"levels": np.asarray([item[0] for item in contours]),
                "offsets": np.r_[0., np.cumsum(lengths, dtype=float)],
                "x": np.concatenate([item[1] for item in contours]) if contours else np.empty(0),
                "mu": np.concatenate([item[2] for item in contours]) if contours else np.empty(0)}
        state_cache.save(cache_dir, metadata, "density_contours", data)
    offsets = data["offsets"].astype(int)
    return [(float(level), data["x"][a:b], data["mu"][a:b])
            for level, a, b in zip(data["levels"], offsets[:-1], offsets[1:])]


def _density_contours(xmax=XMAX, cutoff=None, *, accuracy, progress=False):
    """Quarter-density SF contours restricted to the configured phase window.

    Integer-density curves begin at their Mott tips. Other curves begin on
    x=0 at mu=floor(rho0), where the atomic ground state is degenerate.
    """
    cutoff = _cutoff(cutoff, accuracy)
    xmax = float(xmax)
    if not np.isfinite(xmax) or xmax <= 0:
        raise ValueError("xmax must be finite and positive.")
    if not (np.isfinite(MUMIN) and np.isfinite(MUMAX) and MUMIN < MUMAX):
        raise ValueError("The mu range must be finite and increasing.")
    count = max(2, accuracy.contour_points)
    targets, endpoints, x_parts = [], [], []
    for level in density_levels(xmax, MUMAX):
        if float(level).is_integer():
            tip = 1 / (2*level + 1 + 2*np.sqrt(level*(level+1)))
            endpoint = (tip, level - .5 + tip/2)
        else:
            endpoint = (0., np.floor(level))
        if xmax <= endpoint[0]:
            continue
        offset = min(accuracy.contour_offset, .1*(xmax-endpoint[0]))
        start = endpoint[0] + offset
        endpoints.append(endpoint)
        targets.append(level)
        row = np.r_[endpoint[0], start + (xmax-start)*np.linspace(0, 1, count)**1.2]
        row[-1] = xmax
        x_parts.append(row)
    if not targets:
        return []
    targets, grid = np.asarray(targets), np.asarray(x_parts)
    edges = [_contour_edge_density(grid, mu, cutoff, accuracy, progress)
             for mu in (MUMIN, MUMAX)]
    roots = [[] for _ in targets]
    left, right, signs, which_level, boundary_mu = [], [], [], [], []
    rho_tolerance = max(32 * accuracy.tolerance, 1e-10)
    for edge_mu, rho in zip((MUMIN, MUMAX), edges):
        difference = rho - targets[:, None]
        near = np.abs(difference) <= rho_tolerance
        for row, column in zip(*np.nonzero(near)):
            roots[row].append((grid[row, column], edge_mu))
        crossing = ((difference[:, :-1] < 0) != (difference[:, 1:] < 0)) & ~near[:, :-1] & ~near[:, 1:]
        for row, column in zip(*np.nonzero(crossing)):
            left.append(grid[row, column])
            right.append(grid[row, column+1])
            signs.append(difference[row, column] < 0)
            which_level.append(row)
            boundary_mu.append(edge_mu)
    steps = max(accuracy.bisection_steps, int(np.ceil(np.log2(xmax / accuracy.tolerance))) + 1)
    if left:
        left, right = np.asarray(left), np.asarray(right)
        signs, which_level, boundary_mu = np.asarray(signs), np.asarray(which_level), np.asarray(boundary_mu)
        for _ in tqdm(range(steps), disable=not progress, desc="Contour intersections", unit="step"):
            middle = (left + right) / 2
            rho = equilibrium(middle, boundary_mu, cutoff, accuracy=accuracy)[1]
            same_sign = (rho < targets[which_level]) == signs
            left = np.where(same_sign, middle, left)
            right = np.where(same_sign, right, middle)
        for row, x, mu in zip(which_level, (left+right)/2, boundary_mu):
            roots[row].append((x, mu))
    nodes = [np.unique(np.r_[row, [point[0] for point in intersections]])
             for row, intersections in zip(grid, roots)]
    midpoints = np.concatenate([(row[:-1] + row[1:])/2 for row in nodes])
    repeated = np.concatenate([np.full(len(row)-1, level) for row, level in zip(nodes, targets)])
    low = _contour_edge_density(midpoints, MUMIN, cutoff, accuracy, progress)
    high = _contour_edge_density(midpoints, MUMAX, cutoff, accuracy, progress)
    visible = (low <= repeated + rho_tolerance) & (high >= repeated - rho_tolerance)
    segments, cursor = [], 0
    for row, level, endpoint, intersections in zip(nodes, targets, endpoints, roots):
        mask = visible[cursor:cursor+len(row)-1]
        cursor += len(row)-1
        changes = np.diff(np.r_[False, mask, False].astype(int))
        for a, b in zip(np.flatnonzero(changes == 1), np.flatnonzero(changes == -1)):
            xx = row[a:b+1]
            if xx[-1] - xx[0] <= accuracy.tolerance:
                continue
            mm = np.full(xx.shape, np.nan)
            for i, x in enumerate(xx):
                if x == endpoint[0] and MUMIN <= endpoint[1] <= MUMAX:
                    mm[i] = endpoint[1]
                else:
                    for root_x, root_mu in intersections:
                        if x == root_x:
                            mm[i] = root_mu
                            break
            segments.append((level, xx, mm))
    if not segments:
        return []
    x = np.concatenate([item[1] for item in segments])
    mu = np.concatenate([item[2] for item in segments])
    levels = np.concatenate([np.full(len(item[1]), item[0]) for item in segments])
    unknown = np.isnan(mu)
    # Solve only at points bracketed by the viewport edges. A feature narrower
    # than the x sampling can be omitted, but cannot introduce outside solves.
    indices = np.flatnonzero(unknown & (x > 0))
    bottom = _contour_edge_density(x[indices], MUMIN, cutoff, accuracy, progress)
    top = _contour_edge_density(x[indices], MUMAX, cutoff, accuracy, progress)
    bracketed = (bottom <= levels[indices] + rho_tolerance) & (top >= levels[indices] - rho_tolerance)
    indices = indices[bracketed]
    lower, upper = np.full(indices.size, MUMIN), np.full(indices.size, MUMAX)
    steps = max(accuracy.bisection_steps, int(np.ceil(np.log2((MUMAX-MUMIN) / accuracy.tolerance))) + 1)
    for _ in tqdm(range(steps), disable=not progress, desc="Density contours", unit="step"):
        if not indices.size:
            break
        middle = (lower + upper) / 2
        below = equilibrium(x[indices], middle, cutoff, accuracy=accuracy)[1] < levels[indices]
        lower = np.where(below, middle, lower)
        upper = np.where(below, upper, middle)
    mu[indices] = (lower + upper) / 2
    result, cursor = [], 0
    for level, xx, _ in segments:
        mm = mu[cursor:cursor+len(xx)]
        cursor += len(xx)
        changes = np.diff(np.r_[False, np.isfinite(mm), False].astype(int))
        for a, b in zip(np.flatnonzero(changes == 1), np.flatnonzero(changes == -1)):
            if b-a >= 2:
                result.append((float(level), xx[a:b], mm[a:b]))
    return result


def _contour_edge_density(x, mu, cutoff, accuracy, progress):
    """Edge density, including its fixed-mu right limit at x=0."""
    x = np.asarray(x)
    occupation = max(0, np.ceil(mu))
    # At integer mu=k>=0 the first-order energy for weight p at k+1
    # is J*(k-k*p+(k+1)*p**2). Its minimizer selects this edge limit.
    limit = mu + mu/(2*(mu+1)) if mu >= 0 and mu == np.floor(mu) else occupation
    rho = np.full(x.shape, limit, dtype=float)
    positive = x > 0
    if np.any(positive):
        rho[positive] = equilibrium(x[positive], mu, cutoff, accuracy=accuracy, progress=progress)[1]
    return rho


def phase_data(*, accuracy, progress=False, cache_dir=None, include_responses=False):
    """Cell-centred equilibrium states and optional source-response lookup data.

    Pass a cache directory to persist keyed, validated runs; None is uncached.
    Adding responses to a saved run reuses its equilibrium states. All returned
    energies are reduced energies J*alpha**2+lambda_min(h(alpha)).
    """
    rows, columns = accuracy.phase_grid
    x_edges = np.linspace(0, XMAX, columns + 1)
    mu_edges = np.linspace(MUMIN, MUMAX, rows + 1)
    x, mu = np.meshgrid((x_edges[:-1] + x_edges[1:]) / 2,
                        (mu_edges[:-1] + mu_edges[1:]) / 2)
    metadata = state_cache.phase_metadata(accuracy, x_edges, mu_edges)
    data = state_cache.load(cache_dir, metadata, "states") if cache_dir is not None else None
    if data is None:
        alpha0, rho0, energy, psi = equilibrium(x, mu, accuracy=accuracy, progress=progress,
                                               return_state=True)
        m0, _ = _observables(psi)
        fraction = np.divide(alpha0**2, rho0, out=np.full_like(rho0, np.nan), where=rho0 > 0)
        data = {"x": x, "mu": mu, "alpha0": alpha0, "rho0": rho0, "psi": psi,
                "m0": m0, "energy": energy, "condensate_fraction": fraction}
        if cache_dir is not None:
            state_cache.save(cache_dir, metadata, "states", data)
    if include_responses:
        response_metadata = state_cache.response_metadata(metadata, data["alpha0"])
        lookup = (state_cache.load(cache_dir, response_metadata, "responses")
                  if cache_dir is not None else None)
        if lookup is None:
            lookup = _phase_responses(x, mu, response_metadata["source_response"]["alpha_max"],
                                     accuracy=accuracy, progress=progress)
            if cache_dir is not None:
                state_cache.save(cache_dir, response_metadata, "responses", lookup)
        data.update(lookup)
    if cache_dir is not None:
        state_cache.record_last_run(cache_dir, metadata,
                                    response_metadata if include_responses else None)
    return data


def _phase_responses(x, mu, alpha_max, *, accuracy, progress):
    alpha = np.linspace(0, alpha_max, accuracy.viewer_source_points)
    shape = x.shape + (alpha.size,)
    m, energy = np.empty(shape), np.empty(shape)
    # Index only one matrix batch at a time, rather than materializing all
    # phase-by-source Hamiltonians or parameter broadcast arrays.
    batch_size = _batch_size(accuracy.cutoff)
    starts = range(0, m.size, batch_size)
    for start in tqdm(starts, disable=not progress, desc="Phase source lookup", unit="batch"):
        stop = min(start + batch_size, m.size)
        index = np.arange(start, stop)
        cell, source = index // alpha.size, index % alpha.size
        values, _, energies = response(x.ravel()[cell], mu.ravel()[cell], alpha[source],
                                      accuracy=accuracy)
        m.ravel()[start:stop], energy.ravel()[start:stop] = values, energies
    delta = atomic_detuning(x, mu)
    degenerate = (delta >= 0) & (delta == np.floor(delta))
    m[..., 0][degenerate] = np.sqrt(delta[degenerate] + 1) / 2
    return {"source_alpha": alpha, "source_m": m, "source_energy": energy}


def response_data(*, accuracy, progress=False, cache_dir=None):
    """Sample-source data with optional persistent reuse."""
    return _cached_auxiliary("response_data", _response_data, cache_dir, accuracy, progress)


def _response_data(*, accuracy, progress=False):
    """Source responses and shifted energies for the six sample parameters."""
    alpha = np.linspace(0, ALPHA_MAX, accuracy.source_points)
    x = np.asarray(SAMPLE_X)
    m, _, energy = response(x[:, None], SAMPLE_MU, alpha[None, :],
                            accuracy=accuracy, progress=progress)
    alpha0, _, minimum = equilibrium(x, SAMPLE_MU, accuracy=accuracy, progress=progress)
    return {"alpha": alpha, "m": m, "alpha0": alpha0,
            "shifted_energy": energy - energy[:, :1],
            "shifted_minimum": minimum - energy[:, 0]}


def horizontal_data(*, accuracy, progress=False, cache_dir=None):
    """Horizontal observables with optional persistent reuse."""
    data = _cached_auxiliary("horizontal_data", _horizontal_data, cache_dir, accuracy, progress)
    data["critical"] = float(data["critical"])
    return data


def _cached_auxiliary(kind, compute, cache_dir, accuracy, progress):
    if cache_dir is None:
        return compute(accuracy=accuracy, progress=progress)
    metadata = state_cache.dataset_metadata(accuracy, kind)
    data = state_cache.load(cache_dir, metadata, kind)
    if data is None:
        data = compute(accuracy=accuracy, progress=progress)
        state_cache.save(cache_dir, metadata, kind, data)
    return data


def _horizontal_data(*, accuracy, progress=False):
    """Equilibrium observables at mu=1/2, with exact x=0 limiting values."""
    if SAMPLE_MU != 0.5:
        raise ValueError("The horizontal plot uses the x=0 limits at SAMPLE_MU=0.5.")
    critical = critical_hopping(SAMPLE_MU, 1)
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
        # In the first Mott lobe the energy is J-mu.
        "energy": np.r_[-.5, energy],
        "critical": critical,
    }
