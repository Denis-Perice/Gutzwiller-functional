# Fourth-order energy and cubic response

`Quartic.lean` uses Lean 4.24.0 and matching Mathlib. With Mathlib and the compiled local `Phase` module on `LEAN_PATH`, run `lean Quartic.lean` in this directory. The declarations belong to `Gutzwiller.Quartic`.

## Checked results

The potential and occupation are aliases of `Phase.V` and `Phase.n₀`. For μ − J outside the nonnegative integers, `gap_positive` applies `Phase.atomic_strict` to show that every occupation other than n₀ = ⌈μ − J⌉₊ has strictly higher energy. The reduced resolvent inverts the gap away from n₀ and annihilates the ground vector.

For V − JαΦ + Jα², the ground coordinate of the formal eigenvector is fixed at one. The theorem `coefficient_equations` constructs its first four corrections. Conversely, `unique_energy` proves that every solution of the four normalized coefficient equations has energy coefficients

- zero at orders one and three,
- J − J² ⟨n₀|ΦRΦ|n₀⟩ at order two,
- J⁴ times `kato J μ n₀` at order four.

The field acts on real sequences by the actual square-root ladder coefficients. The proofs of `single` and `double` expand the two-step and four-step paths. The identities `particle_hole_sum` and `kato_paths` recover the manuscript’s gap expressions. At n₀ = 0 and n₀ = 1 the downward paths that would reach negative occupations vanish by their ladder factors. The proofs `vacuum_paths` and `one_paths` leave unused denominators arbitrary. Every denominator used for cancellation is strictly positive.

For J > 0, `fourth_positive` and `cubic_positive` prove positivity after scaling by 24 and dividing the result by 12J, respectively.

## Analytic scope

[Cubic.lean](Cubic.lean) connects these formal identities to actual linear minimizers. `Cubic.law` proves the joint cubic response at positive nonintegral lobe boundaries. `Cubic.energy_peano` gives the two-sided fourth-order expansion and `Cubic.energy_boundary` identifies the boundary coefficient as `Critical.fourthAt μ / 24`. The proof of [SmoothEnergy.fourth_eq](SmoothEnergy.lean) uses local smoothness and Taylor’s theorem to identify the fourth iterated derivative. At degeneracy, [Ties.lean](Ties.lean) proves divergence of the susceptibility and `Convexity.tied_response_limit` gives the response itself.
