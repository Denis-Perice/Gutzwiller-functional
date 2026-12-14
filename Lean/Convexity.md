# Strict convexity and self-consistency

`Gutzwiller.Convexity` formalizes the scalar claims of Theorem 1(b) and the response convention used in Theorem 1(d).

- `m J μ r` agrees with the selected variational response for r > 0. At r = 0 it takes the value zero for a simple level and √(μ−J+1)/2 at a tie. `response_limit` proves that this is the right limit in both cases. The tied case uses the two-state trial and the leakage estimate in `Rays`.
- `strict_minimum` proves that the modulus of the minimizer's field is the unique minimizing source for the linear energy L. `strict_squared_minimum` gives the corresponding minimizer for ρ ↦ L(√ρ).
- `self_consistent` includes the zero-amplitude case. `branch_self_consistent` is the same result for the original branch selection. `iterations` proves convergence with the response convention at zero.
- For ρ > 0, `first_derivative` and `second_derivative` give J(1 − χ(√ρ)) and −J χ′(√ρ)/(2√ρ), respectively. `strict_convex` proves strict convexity on the closed half-line using continuity at zero.

The response limit only needs J > 0. The remaining scalar conclusions use the strict susceptibility derivative supplied by `Gutzwiller.Decay`. [Paper.lean](Paper.lean) proves this input in `strict_decay` and applies it in `convexity`, `self_consistency` and `monotone_iteration`. The ratio in this module is used at positive sources only. The extended-real susceptibility at zero is `Phase.chi`.

With Lean and Mathlib 4.24.0 and compiled dependencies on `LEAN_PATH`, run `lean Convexity.lean`.
