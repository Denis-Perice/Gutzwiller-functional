# Mean-field ground states

The manuscript and numerical code share the repository
[Denis-Perice/MF-GF-functional](https://github.com/Denis-Perice/MF-GF-functional).
The manuscript is in [../TEX/](../TEX/) and this README is in NUMERICS/.

Numerical ground states and five figures for the bosonic model with hopping
coefficient one:

```text
V(n) = (U/2) n (n - 1 - 2 mu)
h(alpha) = V(N) - alpha (a + a*)
```

Here `a` is the annihilation operator, `a*` its adjoint, `N=a* a`, `U>0`,
`mu` is dimensionless, and `alpha>=0`. Numerical inputs use `x=1/U>0`
and `mu`.

## Installation and use

Requires Python 3.10+, NumPy, Matplotlib, and tqdm. From the repository root,
run `cd NUMERICS`, then use your Python environment:

```sh
python -m pip install -r requirements.txt
```

Set `precision`, the figure selection, and the output folder at the start
of `main()` in `main.py`. For example, select a finer run with:

```python
precision = 2  # <1 for quick checks; >1 for finer calculations.
figure = "all"
```

Use `0.2` for a quick check, `1.0` for reference accuracy, or `2.0` for finer
calculations, then run:

```sh
python -B main.py --figure 3
python -B main.py
```

These commands generate Figure 3 and all five figures, respectively, using
the precision and selection configured in `main()`. The optional
`--figure` argument overrides the selection in `main()` and accepts `1`,
`2`, `3`, `4`, `5`, or `all`. Computations display tqdm progress bars.

Each selected figure is rendered twice from the same computed data.
The light version uses the filename listed below and the dark version adds
`_dark` before `.pdf`, for example `phase_diagram_dark.pdf`.
Both have transparent backgrounds. Default labels and ticks use black on a light
page and `#CCEFFA` on a dark page. MI labels stay dark on the white lobes.
The default output folder is `figures/`. Its `run_settings.json` records the
latest run's model, parameters, precision, grids, cutoff, and tolerances.
Computations are deterministic and use no random sampling or input data.
Times New Roman is used when available, otherwise the bundled STIX font.
Matplotlib's cache is stored in `.matplotlib/`.

The paper reads these PDFs directly from `../NUMERICS/figures/`, relative to
`TEX/`. Compile `MF-GF-functional.tex` from `TEX/`. Regenerating figures in the
default output folder updates the images used by the next LaTeX compilation.
Generated figures in this folder are available for version control in every
format, including new filenames and subfolders. Commit new or updated figures
with the manuscript so a fresh clone has the required images. The dependency graph is drawn inline in LaTeX;
its standalone exports remain in `TEX/Media/`.

## Code organization

| File | Role |
| --- | --- |
| `main.py` | Editable run choices, command-line selection, computation, and output orchestration. |
| `settings.py` | Physical parameter ranges, sample points, accuracy formulas, and run metadata. |
| `ground_state.py` | Hamiltonian, observables, equilibrium solver, boundaries, and numerical figure data. |
| `figures.py` | Plot appearance, rendering from supplied data, and figure saving. |
| `test_ground_state.py` | Focused checks using the standard-library `unittest` runner. |
| `requirements.txt` | Runtime dependencies. |

The data functions `phase_data`, `response_data`, and `horizontal_data` live
in `ground_state.py`, independently of Matplotlib. `main.py` passes their
results and computed boundaries to the plotting functions in `figures.py`,
which return Matplotlib figures. `save_themes` draws and saves both versions.
The `run_metadata` helper in `settings.py` records the chosen parameters.
The root [../.gitignore](../.gitignore) allows generated figures without a
filename whitelist. It excludes run_settings.json, caches, environments,
verification outputs, and local editor settings.

## One precision control

Choose `precision` only in `main()`. It must be finite and positive. Values
below one trade accuracy for speed; values above one refine the calculation.
`main()` creates one `Accuracy(precision)` object and passes it to every
computation. `settings.py` defines no default precision; `Accuracy` derives:

- number-state cutoff: `max(12, ceil(20 sqrt(precision)))`;
- bisection tolerances and iteration counts;
- phase, response, horizontal-line, and density-contour sample counts;
- sampling near the transition and analytic contour endpoints;
- analytic boundary resolution.

At precision one, the cutoff is 20 and the requested bisection tolerance is
`1e-11`. The phase grid has 351 rows in `mu` and 181 columns in `x`; each
contour has 101 computed points, and each response curve has 901 points.
Figure 3 has a 1301-point base grid plus sample positions, the transition,
and points near its onset. Resolution and tolerances have lower bounds.

The tolerance controls bisection interval widths, not the total error from
basis truncation, diagonalization, or interpolation. Check convergence by
increasing precision. The optional API `cutoff` override supports direct
basis-convergence checks.

## Numerical method and API

The solver diagonalizes

```text
x h(alpha) = (1/2) N (N - 1 - 2 mu) - x alpha (a + a*)
```

in the number basis `|0>, ..., |cutoff>`, in bounded batches. Energies are
returned in the original unscaled units. Ground-state expectations define

```text
m(alpha) = <a>
rho(alpha) = <N>
e0(alpha) = alpha^2 + lambda_min(h(alpha))
```

`equilibrium` returns the order parameter `alpha0`, density `rho0`, and
reduced energy `e0(alpha0)`. It selects `alpha0=0` when the zero-source
susceptibility is at most one within tolerance; otherwise it bisects
`m(alpha0)=alpha0`. These are finite-basis numerical approximations.

The atomic occupation is `max(0, ceil(mu))`. At nonnegative integer `mu`,
the atomic ground state is degenerate and zero-source susceptibility
diverges. The nonlinear vacuum is `mu<=-x`. For occupation `n>=1`,

```text
(n - mu) (mu - n + 1) = x (mu + 1)
x_tip = (sqrt(n+1) - sqrt(n))^2
mu_tip = sqrt(n(n+1)) - 1
```

give the Mott boundary and its tip. Susceptibility means
`chi(alpha)=m(alpha)/alpha` for positive `alpha`, continued by `m'(0)`
at zero. It equals one at positive fixed points and is distinct from
`m'(alpha)`. The condensate fraction is `alpha0^2/rho0`, undefined in vacuum.

```python
from settings import Accuracy
from ground_state import equilibrium, ground_state, susceptibility

accuracy = Accuracy(1.0)
x, mu = 0.2, 0.5
alpha0, rho0, e0 = equilibrium(x, mu, accuracy=accuracy)
chi0 = susceptibility(x, mu, alpha0, accuracy=accuracy)
eigenvalue, psi = ground_state(x, mu, alpha0, accuracy=accuracy)
```

Numerical routines require an explicit `accuracy=accuracy` argument, as
above; `Accuracy` requires a precision value when constructed.
`V(n, U, mu)` evaluates the on-site potential. `response(x, mu, alpha, accuracy=accuracy)`
returns `m`, `rho`, and `e0` at a prescribed source;
`zero_source_susceptibility(x, mu)` gives the analytic atomic response.
State routines accept scalar or broadcast NumPy inputs. Use `progress=True`
for API progress bars; this does not change numerical results.

## Figures

MI means Mott insulator and SF means superfluid.

| Figure | Light PDF in `figures/` | Contents |
| --- | --- | --- |
| 1 | `phase_diagram.pdf` | Order parameter, boundaries, and locally shaded grey density contours every 0.1. |
| 2 | `condensate_fraction.pdf` | Condensate fraction; the undefined vacuum fraction is grey. |
| 3 | `horizontal_observables.pdf` | Order parameter, condensate fraction, density `rho0`, and energy `e0(alpha0)/U` in a separate panel, with labels beside the curves. |
| 4 | `phase_samples.pdf` | Boundaries and six numbered sample points. |
| 5 | `response_energy.pdf` | Response `m0(alpha)` and shifted reduced energy for six points, identity line `m0=alpha`, and minima. |

Phase diagrams span `0<=x<=0.325` and `-0.4<=mu<=3`. “Lobe boundary”
marks the Mott-lobe boundaries. In Figure 1, “Density level curves” marks
the contours of constant ground-state density. Integer-density
contours start at their Mott tips; noninteger contours start at `x=0`,
`mu=floor(rho0)`.

In Figure 1 the contour darkness varies from 0.8 on white to 0.2 on black
on the colormap's perceptual lightness scale. Set `DENSITY_SHARPNESS` in
`figures.py` to tune the transition. Zero gives linear shading, the default
0.8 gives a sigmoid, and 1 switches at background darkness 0.5.

The six response curves in Figure 5 use `mu=1/2`,
`x=0.025, 0.10, 0.16, 0.175, 0.25, 0.325`, and `0<=alpha<=1.5`.
In both figures, samples 1 through 6 use the theme's red, yellow, green,
blue, purple, and pink, respectively, including the numbered labels.
Point 3 is just inside MI.

Figure 3 is specialized to `mu=1/2`, over `0<=x<=1.5`. The transition is
at `x=1/6`. The ground-state density `rho0=<N>` is one in MI and varies in SF;
`horizontal_data` returns it in the `rho0` field. Exact `x=0` limits are
zero for the order parameter and condensate fraction, and one for density.
The scaled energy `e0(alpha0)/U=x e0(alpha0)` equals `-1/2` throughout MI,
including its finite limit at `x=0`. `horizontal_data` returns it in the
`energy_over_U` field. The energy panel uses a linear vertical scale.
From top to bottom at the right edge, density, order parameter, condensate
fraction, and scaled energy use red, yellow, green, and blue, respectively.
Curve labels appear beside their lines in the same colour. `horizontal_data`
rejects other `SAMPLE_MU` values because these atomic limits are specific
to `mu=1/2`.

## Representative checks

```sh
python -B -m unittest -v test_ground_state.py
```

Tests cover the potential and Hamiltonian, broadcasting, phases, atomic
degeneracies, susceptibilities, analytic boundaries, precision, and cutoff
convergence through `x=3`. They produce no figures or full phase grids.
