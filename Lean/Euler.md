# Variational equation in the occupation basis

`Gutzwiller.Euler.component` proves the recurrence in Proposition 5(b), equation `eq:EL-ground-state`, for arbitrary complex coefficients. The only hypotheses are a lower bound e for the linear energy on all normalized form-domain states and equality at u. The parameters J, μ, p and e are real, of either sign.

## Checked argument

1. `rayleigh` divides a nonzero test sequence by its norm. A separate argument shows every coordinate is zero if the squared norm vanishes.
2. `weighted` gives the exact difference in a diagonal expectation after changing one occupation coefficient by an arbitrary complex z. `perturbed_field` computes the two affected hopping terms. At occupation zero the lower term vanishes.
3. `variation` cancels the original energy and proves the real quadratic inequality in z. Its linear coefficient is the complex residual of the proposed Jacobi equation.
4. `stationary` takes the negative residual divided by one plus the absolute diagonal coefficient. A nonzero residual gives a strict contradiction.

The proof works with infinite sums and the actual normalized state from `Occupation.lean`. [Attainment.lean](Attainment.lean) supplies the variational hypotheses for nonnegative hopping and source.

## Verification

With Lean and Mathlib 4.24.0 and the compiled `Occupation` module and dependencies on `LEAN_PATH`, run `lean Euler.lean`.
