# Coercivity on the occupation form domain

`Coercivity.lean` checks the lower bounds in `prop:ground-linear` (a) and the coercivity used in the scalar reduction. It imports the normalized complex occupation states in `Occupation.lean`. The namespace is `Gutzwiller.Coercivity`.

## Checked estimates

- `radius_sq_le` sums a Cauchy–Schwarz estimate over the full occupation sequence. It gives the nonnegativity of the kinetic term ρ − |α|².
- `diagonal_lower` sums a tangent to the on-site quadratic at the mean occupation. `lower_start` gives the resulting lower bound before applying Young’s inequality.
- `quartic_young` and `explicit_lower` prove the exact bound in `eq:lower-bound-h` with the positive part squared and the factor 3 multiplying ((Jr)⁴/4)^(1/3).
- `moment_estimate` bounds the second moment by four times the linear energy plus 4(μ + 1/2)², uniformly for J ≥ 0 and r ≥ 0. `second_moment_bound` packages this estimate for the compactness argument.
- `quadratic_lower` gives the independent bound Jr²/2 − (μ + J + 1/2)²/2. For J > 0, `coercive` proves that any function L attained by normalized states at each nonnegative source tends to infinity. `grows` then supplies some b > 0 with L(b) > L(0).

All series estimates use normalization and summability in the state definition. Only the last two growth results take attainment as an input. [Attainment.lean](Attainment.lean) proves it for the actual variational problem. The estimates require no spectral assumptions.
