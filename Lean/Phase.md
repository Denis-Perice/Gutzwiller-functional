# Phase boundary in the ground-state paper

The file `Phase.lean` uses Lean 4.24.0 and the matching Mathlib release. With Mathlib on `LEAN_PATH`, run `lean Phase.lean` in this directory.

## Analytic input

The zero-source perturbation calculation gives an infinite susceptibility at an atomic degeneracy. Otherwise it gives a particle term and, at positive occupation, a hole term involving energy differences. The definition `Gutzwiller.Phase.chi` encodes exactly that input. Its values lie in the extended reals, and all finite algebra uses the reals. [Zero.lean](Zero.lean) and [Ties.lean](Ties.lean) justify the zero-source limits by variational comparisons. [Paper.lean](Paper.lean) applies the criterion to nonlinear minimizers in `conclusions`.

## Checked results

- `atomic_minimizers` proves that the least minimizing occupation is the natural ceiling of μ−J. Its successor also minimizes exactly when μ−J is a nonnegative integer.
- `particle_hole` and `chi_on_lobe` combine the two gap terms and express the finite positive-occupation response using the lobe function.
- `Jc_on_lobe` includes the integer endpoint. `critical_difference` factors the difference between susceptibility and one. The complementary case μ above the atomic occupation includes μ less than J, μ equal to J, and all higher atomic degeneracies.
- `phase_criterion` and `subcritical_iff` prove the three comparisons of susceptibility with one for positive μ. `mott_occupation` excludes degeneracy at and below the boundary. `vacuum` covers μ at or below zero.
- For every J > 0, `supercritical_iff` and `threshold_iff` identify the strict and equality cases globally. At μ = 0 the susceptibility equals one for all positive J.

The code uses natural floor and ceiling in `Jc`, whose physical domain is μ > 0. On this domain they agree with the floor and ceiling used in the paper. Neither global criterion uses a lobe comparison to decide the vacuum case.
