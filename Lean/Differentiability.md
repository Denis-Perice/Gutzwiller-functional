# Differentiability of the minimizing branch

`Gutzwiller.Differentiability.bare_differentiable` proves ℓ² differentiability at every α > 0 of the normalized, nonnegative amplitudes selected by the linear variational principle. It applies for J > 0. No continuous choice of the phase of a minimizing state is needed.

## Proof

1. Divide the amplitude vector by its positive vacuum coordinate. The vacuum coordinate of the resulting vector w is one. The Jacobi recurrence now determines any fixed finite list of its coordinates in terms of the source and the scalar ground energy L.
2. The graph identity in `Regularity` gives (1 + N)w = B(x)w, where B(x) is a bounded operator on ℓ². Write P for projection onto occupations below K and T for the diagonal operator equal to 1/(n+1) for n ≥ K and zero below K. Then (1 − TB(x))w = Pw.
3. At the point α choose K with K+1 > ‖B(α)‖. The norm bound ‖T‖ ≤ 1/(K+1) makes 1 − TB(x) invertible throughout a neighborhood. This reconstructs the full vector from the finite coordinates, without truncating the eigenvalue equation.
4. Continuity of L first gives ℓ² continuity. The graph identity and variational Hellmann–Feynman formula from `Regularity` then give the derivative of L. Differentiating the same reconstruction and normalizing by the Hilbert norm proves ℓ² differentiability.
5. The result can be passed directly to `Regularity.differentiable_graph` and `Regularity.susceptibility_of_differentiable`.

The proof concerns differentiability in the source at positive real values. [Cubic.lean](Cubic.lean) derives the zero-source expansions independently of analytic continuation.

## Verification

With Lean and Mathlib 4.24.0 and the compiled `Regularity` module and dependencies on `LEAN_PATH`, run `lean Differentiability.lean`.
