# Mean-field ground states

The manuscript and numerical code share the repository
[Denis-Perice/MF-GF-functional](https://github.com/Denis-Perice/MF-GF-functional).
The manuscript is in [../TEX/](../TEX/) and this README is in NUMERICS/.

Numerical ground states, six figures, and an interactive viewer for the bosonic model with on-site interaction
coefficient one:

```text
V(n) = n(n-1)/2 + (J-mu)n
h(alpha) = V(N) - J alpha (a + a*)
```

Here `a` is the annihilation operator, `a*` its adjoint, `N=a* a`, `J>0`,
`mu` is the chemical potential, and `alpha>=0`. Numerical inputs use `x=J>0`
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
python -B main.py --no-explore --figure 3
python -B main.py --no-explore --figure 6
python -B main.py --no-explore
python -B main.py --explore
```

`--no-explore --figure 3` generates the horizontal observables;
`--no-explore --figure 6` generates the density map. `--figure` accepts
`1` through `6`, or `all`, and selects the PDFs to write. With no
arguments, `main()` supplies the figure selection and interactive mode.
Computations display tqdm progress bars.

Both modes use the same run preparation: phase-grid ground states and the
source-response lookup are computed or loaded, then the selected light
and dark PDFs are generated. Only interactive mode subsequently opens
the explorer. With a complete matching cache, interactive mode opens
directly without solver calls or PDF regeneration. Missing, stale,
incomplete, or corrupt data takes the common run path; valid components
already saved for the same run are reused.

For PyCharm, choose `interactive = True` or `False` in `main()` and run
`main.py`. `--explore` and `--no-explore` override that choice. Keep
`precision` there as the single accuracy control. The explorer uses the
dark page theme, its `myFont` label/tick colour and pastel curve colours.
Its separate window uses Matplotlib's TkAgg backend and Python's `tkinter`;
PDF generation uses Agg. The explorer opens maximized with the usual
window controls. On Windows it uses the monitor containing the active
window when the run starts. Press Esc to restore the window size.

Each selected figure is rendered twice from the same computed data.
The light version uses the filename listed below and the dark version adds
`_dark` before `.pdf`, for example `phase_diagram_dark.pdf`.
Both have transparent backgrounds. Default labels and ticks use black on a light
page and `#E1F0F5` on a dark page. MI labels stay dark on the white lobes.
The default output folder is `figures/`. Its `run_settings.json` records the
latest run's model, parameters, precision, grids, cutoff, and tolerances.
Computations are deterministic and use no random sampling. Matching saved
numerical datasets are loaded from `solved-ground-states/`; a first run or
changed numerical settings computes and saves the missing datasets.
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
| `ground_state.py` | Hamiltonian, observables, equilibrium solver, boundaries, and cached numerical datasets. |
| `state_cache.py` | Validated latest-run cache, read-only viewer lookup, and atomic replacement. |
| `figures.py` | Plot appearance, rendering from supplied data, and figure saving. |
| `explorer.py` | Mouse interaction and panels drawn entirely from precomputed arrays. |
| `tests/` | Solver, persistence, and headless hover checks using `unittest`. |
| `requirements.txt` | Runtime dependencies. |

The data functions `phase_data`, `response_data`, and `horizontal_data` live
in `ground_state.py`, independently of Matplotlib. `main.py` passes their
results and computed boundaries to the plotting functions in `figures.py`,
which return Matplotlib figures. `save_themes` draws and saves both versions.
The `run_metadata` helper in `settings.py` records the chosen parameters.
The root [../.gitignore](../.gitignore) allows generated figures without a
filename whitelist and excludes Python caches, environments, verification
outputs, and local editor settings.

## One precision control

Choose `precision` only in `main()`. It must be finite and positive. Values
below one trade accuracy for speed; values above one refine the calculation.
`main()` creates one `Accuracy(precision)` object and passes it to every
computation. `settings.py` defines no default precision; `Accuracy` derives:

- number-state cutoff: `max(12, ceil(20 sqrt(precision)))`;
- bisection tolerances and iteration counts;
- phase, response, horizontal-line, and density-contour sample counts;
- sampling near the transition and analytic contour endpoints;
- analytic boundary resolution;
- source sampling for the hover viewer (`max(24, ceil(120*precision))+1`).

At precision one, the cutoff is 20 and the requested bisection tolerance is
`1e-11`. The phase grid has 351 rows in `mu` and 181 columns in `x`; each
contour has 101 computed points, and each response curve has 901 points.
Figure 3 has a 1301-point base grid plus sample positions, the transition,
and points near its onset. Resolution and tolerances have lower bounds.

The tolerance controls bisection interval widths, not the total error from
basis truncation, diagonalization, or interpolation. Check convergence by
increasing precision. The optional API `cutoff` override supports direct
basis-convergence checks.

## Saved ground states and the hover viewer

`main.py` uses `solved-ground-states/` beside the source files.
The location is derived from `main.py`, so moving or cloning the project
does not require changing an absolute path. Its `last_run.json` contains
only the latest run's parameter values. Uniform grids are described by
`start`, `end`, `step`, and `count` rather than full coordinate arrays.
Paths, checksums, solver identity, and explanatory text belong in the
dataset manifests instead of this parameter summary.

The cache keeps only the latest run. Its data directories and files have
readable names, with matching JSON manifests. Matching uses the complete
metadata, so a readable name cannot cause reuse of incompatible data.
A successful save with new run parameters replaces the previous saved
run. Failed computation or validation leaves the previous save available.
Datasets belonging to the same run are retained together, so drawing
another figure does not discard already computed data. Replacement commits
per dataset: successfully saved states remain cached if later preparation
of optional source-response curves fails.

JSON manifests record grids, cutoff, precision, tolerances, solver identity,
array shapes,
and checksums; compressed NPZ files store lossless numeric arrays without
pickle. Identical valid settings reload the arrays without equilibrium
solves or diagonalization. Changes to solver code, physical parameters,
effective accuracy, or NumPy version require new data and replace the
previous run after a successful save. Incomplete or corrupt entries warn
and are recomputed;
arrays and manifests are published atomically, with the manifest last.
The contour, horizontal-observable, and sample-response datasets are also
cached, so unchanged full figure runs reuse those computations.

At every phase-grid cell the cache stores `x=J`, `mu`, `alpha0`, `rho0`,
`m0=<a>`, the reduced ground energy, condensate fraction, and the normalized
nonnegative number-basis vector `psi[..., n]`, for `0<=n<=cutoff`.
MI and vacuum vectors are canonical number states.

The common run also prepares source-response and energy curves for every
cell, in both modes. This first preparation costs more than a static phase
map and is performed once for a given run. The curves are saved separately
from equilibrium vectors, allowing either valid component to be reused.
A completed noninteractive run therefore already contains everything the
explorer needs. Its read-only cache check validates the actual data and
manifests rather than relying only on `last_run.json`.

At precision one the viewer uses 121 source samples per cell, on a range
containing every computed fixed point. This sampling follows the same
`precision` control.

Hover over the condensate-fraction map to update:

- a histogram of the nonnegative amplitudes `<n|phi0>` versus occupation
  `n`, alongside analytic MI and coherent-state references;
- density, order parameter, and condensate fraction;
- ground-state energy $E_0(\varphi_0)$, stored as `energy`;
- $m_0(\alpha)$ with the identity line $\alpha$ and the fixed point;
- reduced energy $\widetilde{E}_0(\alpha)-\widetilde{E}_0(0)$ with its minimum.

The amplitude histogram shows amplitudes, not occupation probabilities.
The MI reference is drawn with scatter dots and the SF reference with crosses.
The MI reference is the unit delta at `n0=max(0, ceil(mu-J))`, obtained
analytically from the on-site potential. At nonnegative integer `mu-J` there
are two minimizing occupations; this reference chooses the lower one.
The SF reference is the coherent state of density `rho0`, with amplitudes
`exp(-rho0/2) rho0^(n/2) / sqrt(n!)`. For `rho0=0` it is the vacuum.
Only coefficients within the displayed basis are shown, without
renormalizing the truncated coherent reference. Neither reference invokes
the solver.

The displayed `J` and `mu` are those of the nearest saved grid-cell centre,
including at the plot edges. No interpolation between physical states
or new solve is performed during hover. Increasing `precision` makes
spatial updates finer. The viewer reuses its plot artists and supports
blitting for responsive updates. The `x=0` axis is only a limiting axis;
the first saved column has `x>0`, so the viewer always reports positive `J`.
In vacuum the condensate fraction is labelled undefined. At `mu=J+k` with nonnegative integer `k`, the viewer's source curve uses the right limit
`m0(0+)=sqrt(k+1)/2`; the low-level `response()` convention is unchanged.

The [Matplotlib event-handling documentation](https://matplotlib.org/stable/users/event_handling.html)
describes the mouse callbacks used by the viewer.

## Numerical method and API

The solver diagonalizes

```text
h(alpha) = (1/2) N (N - 1) + (J-mu) N - J alpha (a + a*)
```

in the number basis `|0>, ..., |cutoff>`, in bounded batches. Energies are
returned in the original unscaled units. Ground-state expectations define

```text
m(alpha) = <a>
rho(alpha) = <N>
e0(alpha) = J alpha^2 + lambda_min(h(alpha))
```

`equilibrium` returns the order parameter `alpha0`, density `rho0`, and
reduced energy `e0(alpha0)`. With `return_state=True`, a fourth result is
the normalized nonnegative number-basis vector. It selects `alpha0=0` when the zero-source
susceptibility is at most one within tolerance; otherwise it bisects
`m(alpha0)=alpha0`. These are finite-basis numerical approximations.

The atomic occupation is `max(0, ceil(mu-J))`. At nonnegative integer `mu-J`,
the atomic ground state is degenerate and zero-source susceptibility
diverges. The nonlinear vacuum is `mu<=0`. For occupation `n>=1`,

```text
(n - mu) (mu - n + 1) = J (2n - mu),  n-1 <= mu <= n
x_tip = (sqrt(n+1) - sqrt(n))^2
mu_tip = n - 1/2 + x_tip/2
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
`V(n, J, mu)` evaluates the on-site potential. `response(x, mu, alpha, accuracy=accuracy)`
returns `m`, `rho`, and `e0` at a prescribed source;
`zero_source_susceptibility(x, mu)` gives the analytic atomic response.
State routines accept scalar or broadcast NumPy inputs. Use `progress=True`
for API progress bars; this does not change numerical results.
`phase_data(accuracy=accuracy, cache_dir=path, include_responses=True)`
loads or computes the complete viewer dataset. `phase_data`,
`density_contours`, `horizontal_data`, and `response_data` accept an
optional `cache_dir`; `None` keeps library calls uncached and writes
nothing. Direct `equilibrium`, `ground_state`, and `response` calls remain
uncached numerical primitives.

## Figures

MI means Mott insulator and SF means superfluid.

| Figure | Light PDF in `figures/` | Contents |
| --- | --- | --- |
| 1 | `phase_diagram.pdf` | Order parameter, boundaries, and locally shaded grey density contours every 0.25 over the selected range. |
| 2 | `condensate_fraction.pdf` | Condensate fraction; the undefined vacuum fraction is grey. |
| 3 | `horizontal_observables.pdf` | Order parameter, condensate fraction, density `rho0`, and energy `e0(alpha0)` in a separate panel, with labels beside the curves. |
| 4 | `phase_samples.pdf` | Boundaries and six numbered sample points. |
| 5 | `response_energy.pdf` | Response `m0(alpha)` and shifted reduced energy for six points, identity line `m0=alpha`, and minima. |
| 6 | `density.pdf` | Ground-state density `rho0` over the phase diagram, with lobe boundaries and a density colour scale. |

Phase-diagram limits follow `XMAX`, `MUMIN`, and `MUMAX` in `settings.py`.
“Lobe boundary” marks every Mott lobe whose occupation interval
`(n-1, n)` overlaps the displayed `mu` range, including partially visible
lobes at its edges. This selection is shared by the PDF figures and the
explorer; MI labels follow the visible range. In Figure 1, “Density level curves” marks
the contours of constant ground-state density. Positive levels are
multiples of `1/4` and follow the selected phase-diagram range.
Before clipping to the viewport, integer-density SF contours start at their
Mott tips; noninteger contours start at `x=0`, `mu=floor(rho0)`.
Curves that do not enter the viewport are omitted, and curves entering
through its top or bottom stop at that boundary. Density labels on the
right axis remain spaced by `0.5` and mark only curves reaching that axis.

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
The energy `e0(alpha0)` equals `J-1/2` throughout MI and tends to `-1/2` as `J` tends to zero. `horizontal_data` returns it in the
`energy` field. The energy panel uses a linear vertical scale.
Density, order parameter, condensate fraction, and energy use red, yellow, green, and blue, respectively.
Curve labels appear beside their lines in the same colour. `horizontal_data`
rejects other `SAMPLE_MU` values because these atomic limits are specific
to `mu=1/2`.

## Representative checks

```sh
python -B -m unittest discover -s tests -v
```

All test files are in `tests/`. Run discovery from `NUMERICS/`.
Tests cover the potential and Hamiltonian, broadcasting, phases, atomic
degeneracies, susceptibilities, analytic boundaries, precision, and cutoff
convergence through `x=3`. Small-grid checks cover lossless cache reuse,
invalidation, corruption, interrupted writes, response upgrades, and hover
updates with solver calls disabled. Pipeline checks verify that a warm
interactive launch uses no solver and that a cold launch follows the same
run path as noninteractive mode before opening the window. The viewer
tests are headless.
They do not generate production figures or full phase grids. Cache-test
temporary files are cleaned up; in the research workspace they are placed
under `AGENTS/`.
