# High-density limit for actual minimizers

`Gutzwiller.High.high_density` in `High.lean` proves Proposition 2(d), `item:model-large-density-limit` in `Content/1_Intro.tex`, with $U=1$. The argument follows `Content/3_Diagram.tex`. It imports `AtomicRay` and `Density`.

Fix $J>0$ and choose any family $u_\mu$ of complex occupation states minimizing `State.energy J μ` for all sufficiently large real $\mu$. Write $\rho$ for `Coercivity.density` and $\alpha$ for `State.radius`, the modulus of the field. Then, as $\mu\to+\infty$,
\[
  \frac{\alpha}{\sqrt\mu}\to1,\qquad
  \frac{\rho}{\mu}\to1,\qquad
  u_\mu\rightharpoonup0,\qquad
  \frac{\alpha^2}{\rho}\to1.
\]
The weak limit means convergence of $\sum_n\overline{w_n}u_\mu(n)$ to zero for every complex sequence $w$ with $\sum_n|w_n|^2<\infty$. The proof establishes absolute convergence of these pairings. No phase convention, uniqueness, response data or spectral assumptions are required. `minimizing_family` supplies existence by `Attainment.ground_state`.

## Proof map

1. `spread_sum` identifies $V=\langle(N-\mu-1/2)^2\rangle$. The square completion in `shifted_energy` gives $E+(\mu+1/2)^2/2=J(\rho-\alpha^2)+V/2$. The centered second moment bounds both the squared displacement of the mean and each weighted coordinate.
2. `window b k` has constant amplitude $(2k+1)^{-1/2}$ at occupations $b,\ldots,b+2k$ and zero elsewhere. `window_density` gives $\rho=b+k$. The $2k$ interior bonds in `window_field` give $\alpha\ge 2k\sqrt b/(2k+1)$. The formulas include $k=0$.
3. Put $m=\lfloor\mu+1\rfloor$ and $b=m-k$ once $m\ge k$. The window has $\rho-\alpha^2\le k+2m/(2k+1)$ and $V\le(k+1/2)^2$. By minimality, `comparison` proves `eq:large-density-comparison` with the floor intact. `scalar_limits` applies `Density.high_density_limits`, first taking $\mu\to\infty$ at fixed $k$ and then letting $k$ grow.
4. `coordinates` gives convergence to zero in each occupation. In `weak_of_coordinates` a finite initial sum tends to zero and Cauchy–Schwarz bounds the remaining sum uniformly by the norm of the tail of $w$.

Check with `lean High.lean` using Lean 4.24.0, Mathlib and the compiled project imports on `LEAN_PATH`.
