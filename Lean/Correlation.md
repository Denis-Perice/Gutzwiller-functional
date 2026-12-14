# Strict correlation and susceptibility decay

Run `lean Correlation.lean` with Lean 4.24.0 and matching Mathlib on `LEAN_PATH`. All results are in `Gutzwiller.Correlation`. The two principal conclusions are `Ground.strict_correlation` and `hilbert_susceptibility`.

## The doubled operator

The variable `r` is Jα. Use `d = diagonal J μ α E` for the rotated Hamiltonian shifted by twice the ground energy. The comparison proof allows an arbitrary real diagonal. It assumes the spectral facts in `Ground`, namely a real ground vector Ψ in the form domain with positive vacuum coefficient, KΨ = 0, nonnegative quadratic form and simple nullspace. The domain is defined by square summability with weight 1 + n + m.

- `negative_row` proves the sign comparison for the negative part N(u) at any negative coordinate. There K N(u) ≤ −Ku. Nonnegativity of the form and simplicity force N(u) to be a multiple of Ψ for a supersolution. The vacuum coordinate then fixes its sign. This proves Ψ ≥ 0.
- `K_odd` proves commutation with projection onto odd occupation in the second mode. Simplicity implies that Ψ has no odd coordinates. Both cΨ and c*Ψ are odd.
- `three_rows` computes the equations at (1,0), (2,0), (0,2) from the square-root matrix entries. `Ground.strict_coefficients` propagates positivity to all three coordinates. Both cΨ and c*Ψ are strictly positive at (0,1).
- `Ground.resolvent_entry` applies comparison to the odd part of any solution of Kx = cΨ in the form domain. It proves ⟨c*Ψ,x⟩ > 0 from the positive term at (0,1) and summability. This gives a direct proof of the resolvent sign without integrating the semigroup.
- `Ground.correlation_bound` proves the finite-time estimate
  m² − Cₜ ≥ √2 Ψ₀₀ Ψ₀₂ exp(−t d₀₁) > 0.
  It uses the centered heat pairing and the coordinatewise implicit Euler limit. The proof checks positivity of each implicit solve and retains a lower bound through every step.

## The one-site derivative

Write D = φ′ and X = (αD − Nφ)/(2Jα). The commutator and the differentiated eigenvalue equation give (h − E)X = aφ − mφ. X can differ from the reduced-resolvent solution by a multiple of φ. Centering the target removes this freedom.

`Linearized.local_identity` combines the two nearest-neighbour equations. `moment.mixed` and `flux_sum` show that the resulting boundary term has zero sum. Consequently `Response.centered` gives

    4Jα ⟨a*φ − mφ, X⟩ = αm′ − m.

`hilbert_response` derives the orthogonality and expectation derivatives in real ℓ². `susceptibility_derivative` uses the quotient rule. `hilbert_susceptibility` gives the negative derivative required by `LinearData` in `Ground.lean`. `LinearData.response` in `Ground.lean` uses the mean value theorem to prove strict decrease on the entire positive axis.

## Analytic inputs

The code takes a differentiable normalized ground branch and differentiable annihilation image in real ℓ², the local coordinate eigenvalue equations, the derivative 2Jm of the shifted diagonal, and the number moments of φ and D. [Attainment.lean](Attainment.lean), [Differentiability.lean](Differentiability.lean) and [Regularity.lean](Regularity.lean) supply these inputs for the actual minimizing branch.

`Doubles` expresses transport of the one-site equation and the centered pairing to the rotated doubled basis, together with the spectral hypotheses of `Ground`. It imposes no sign condition on either pairing. [Paper.lean](Paper.lean) proves `strict_decay` for J > 0 by combining `Signed.rotation`, `Decomposition.physical` and the one-site form theorem `pullback` with the branch estimates. The finite-time statement independently uses the heat pairing and the Euler limit in `Heat`. The differential inequality needs neither of these finite-time inputs.
