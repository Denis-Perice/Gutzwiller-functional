# High-density comparison

In Proposition 2(d), fix $J>0$ and let $\mu\to\infty$.
[Density.lean](Density.lean) proves the scalar limits. [High.lean](High.lean)
constructs the trial and checks the hypotheses for actual complex minimizers.

Write $\rho=\langle N\rangle$, $\alpha=|\langle a\rangle|$ and
$V=\langle(N-\mu-1/2)^2\rangle$. The structure `HighEstimates` records
$\alpha\ge0$, $\rho-\alpha^2\ge0$ and $0\le (\rho-\mu-1/2)^2\le V$.

1. `floor_free_trial_bound` replaces $\lfloor\mu+1\rfloor$ with $\mu+1$ in
   the comparison from the manuscript. At each fixed window width $k$,
   `trialBound_limit` gives the limiting upper bound $2J/(2k+1)$.
   In `high_comparison_limit`, choosing $k$ large makes this arbitrarily small.
2. `high_density_limits` obtains both nonnegative limits
   $$
   \frac{\rho-\alpha^2}{\mu+1/2}\to0,\qquad
   \frac{V}{2\mu+1}\to0.
   $$
   For $\mu\ge2$, the second quantity bounds
   $(\rho/(\mu+1/2)-1)^2$. Subtracting the defect gives the same
   asymptotic for $\alpha^2$. Since $(\mu+1/2)/\mu\to1$, this proves
   $\rho/\mu\to1$, $\alpha/\sqrt\mu\to1$ and $\alpha^2/\rho\to1$.
3. At fixed occupation $n$, if $\mu\ge2n+2$, then
   $(\mu+1/2-n)^2\ge2\mu+1$. Thus
   $|\varphi_n|^2\le V/(2\mu+1)$, proving `fixed_occupation_limit`.
   [High.weak_of_coordinates](High.lean) gives weak convergence against every
   square-summable complex test sequence.

The separate [low-density argument](Low.md) uses the filter `Density.low`,
the right neighbourhood of zero. All declarations here are in
`Gutzwiller.Density`. Run `lean Density.lean` with Lean and Mathlib 4.24.0
on the import path.
