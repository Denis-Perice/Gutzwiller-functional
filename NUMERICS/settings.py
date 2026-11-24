"""Physical parameters and the common numerical precision control."""

from dataclasses import dataclass
import math
from numbers import Real

import numpy as np

XMAX = 0.5  # J
MUMAX = 4.5
MUMIN = -.2
HORIZONTAL_XMAX = 1.5
SAMPLE_X = (0.025, 0.10, 0.16, 0.175, 0.25, 0.325)
SAMPLE_MU = 0.5
ALPHA_MAX = 1.5

def atomic_detuning(J, mu):
    """Compute mu-J, preserving degeneracy on representable lines mu=J+k."""
    delta = np.asarray(mu) - np.asarray(J)
    nearest = np.rint(delta)
    return np.where(np.asarray(mu) == J + nearest, nearest, delta)


def critical_hopping(mu, n):
    """Positive-occupation Mott boundary at n-1 <= mu <= n."""
    return (n - mu) * (mu - n + 1) / (2 * n - mu)


def density_levels(xmax=None, mu_max=None):
    """Quarter-density candidates using the finite-basis vacuum-trial bound.

    E<=0, alpha**2<=rho and <N**2>>=rho**2 imply rho<=2*mu+1.
    When mu<=0 the equilibrium state is vacuum.
    """
    xmax = XMAX if xmax is None else float(xmax)
    mu_max = MUMAX if mu_max is None else float(mu_max)
    if not (math.isfinite(xmax) and xmax > 0 and math.isfinite(mu_max)):
        raise ValueError("xmax must be finite and positive, and mu_max finite.")
    if mu_max <= 0:
        return ()
    upper = 2 * mu_max + 1
    return tuple(i / 4 for i in range(1, math.floor(4 * upper) + 1))


DENSITY_LEVELS = density_levels()


@dataclass(frozen=True)
class Accuracy:
    """Precision below one reduces cost; above one refines all numerical grids."""

    precision: float

    def __post_init__(self):
        if (isinstance(self.precision, bool)
                or not isinstance(self.precision, Real)
                or not math.isfinite(self.precision) or self.precision <= 0):
            raise ValueError("precision must be a finite positive number.")

    @property
    def cutoff(self):
        return max(12, math.ceil(20 * math.sqrt(self.precision)))

    @property
    def tolerance(self):
        bounded = min(max(self.precision, math.sqrt(1e-5)), math.sqrt(500))
        return min(max(1e-11 / bounded**2, 2e-14), 1e-6)

    @property
    def bisection_steps(self):
        return math.ceil(math.log2(2 * math.sqrt(self.cutoff) / self.tolerance)) + 1

    def count(self, base, minimum=9):
        return max(minimum, math.ceil(base * self.precision))

    @property
    def phase_grid(self):
        """Numbers of cells in the mu and x directions, respectively."""
        return self.count(351, 40), self.count(181, 24)

    @property
    def contour_points(self):
        return self.count(101)

    @property
    def source_points(self):
        return self.count(900, 40) + 1

    @property
    def viewer_source_points(self):
        return self.count(120, 24) + 1

    @property
    def horizontal_points(self):
        return self.count(1300, 64) + 1

    @property
    def onset_points(self):
        return self.count(80, 12)

    @property
    def onset_offset(self):
        return max(10 * self.tolerance, 1e-7 / self.precision)

    @property
    def boundary_points(self):
        return 2 * self.count(500, 30) + 1

    @property
    def contour_offset(self):
        return max(1e-8, 1e-4 / self.precision)

    def as_dict(self):
        """Effective accuracy settings recorded with generated figures."""
        return {
            "precision": self.precision,
            "cutoff": self.cutoff,
            "tolerance": self.tolerance,
            "bisection_steps": self.bisection_steps,
            "phase_grid": list(self.phase_grid),
            "density_points": self.contour_points,
            "source_points": self.source_points,
            "viewer_source_points": self.viewer_source_points,
            "horizontal_base_points": self.horizontal_points,
            "onset_points": self.onset_points,
            "onset_offset": self.onset_offset,
            "boundary_points": self.boundary_points,
            "contour_offset": self.contour_offset,
        }


def run_metadata(accuracy, selected):
    """Parameters and numerical settings accompanying the selected figures."""
    return {
        "model": "V(n)=n*(n-1)/2+(J-mu)*n; h=V(N)-J*alpha*(a+a*)",
        "coordinates": {"x": "J", "vertical": "mu"},
        **accuracy.as_dict(),
        "phase_x_range": [0, XMAX], "phase_mu_range": [MUMIN, MUMAX],
        "density_levels": density_levels(), "source_alpha_range": [0, ALPHA_MAX],
        "sample_mu": SAMPLE_MU, "sample_x": SAMPLE_X,
        "horizontal_x_range": [0, HORIZONTAL_XMAX],
        "horizontal_density": "rho(alpha0)=<N>; atomic limit rho=1 at x=0",
        "horizontal_energy": "e0(alpha0); limit -1/2 at x=0; linear vertical axis",
        "figures": sorted(selected), "random_seed": None,
    }
