# Regularity of the minimizing branch

`Regularity.lean` supplies the one-site hypotheses for strict susceptibility decay. Use Lean 4.24.0 with matching Mathlib and the compiled local dependencies `Ground`, `Euler`, `Envelope`, `Attainment`, `Correlation` and `Tensor` on `LEAN_PATH`. Run `lean Regularity.lean`.

## Main result

`Gutzwiller.Regularity.susceptibility_of_differentiable` proves that the derivative of f(α)/α exists and is strictly negative. It applies for J > 0 and α > 0 to a family of complex linear minimizers U and its variational envelope. The input `bare (U α)` is the real ℓ² vector with entries |U(α)ₙ|. Different choices of minimizing vectors give the same amplitude.

This lemma takes ordinary ℓ² differentiability of the nonnegative branch at α and the transport predicate `Correlation.Doubles` as inputs. `Differentiability.bare_differentiable` and `Bridge.doubles` provide them in the proof of `strict_decay` in [Paper.lean](Paper.lean).

## Checked argument

1. A coefficientwise modulus comparison and `Euler.component` give the Jacobi equation for the chosen representative. Simplicity fixes its amplitude, strict positivity follows from the recurrence, and the given response equals the annihilator expectation.
2. Writing φ for the nonnegative state and L for its ground energy, `square_identity` rearranges the recurrence into

       (1+N)² φ = 2Jα (a+a*) φ + (3−2J+2μ) Nφ + (1−2Jα²+2L) φ.

   Every term on the right is square summable. This improves the finite second occupation moment in the form domain to a finite fourth moment.
3. Dividing by 1+N replaces the unbounded ladder terms with bounded shifts. Continuity of L from the envelope first gives continuity of the weighted vector and of f. The two variational comparisons in `Envelope.Family.derivative` now give the Hellmann–Feynman derivative of L without using susceptibility decay.
4. Differentiating the bounded formula yields differentiability of (1+N)φ. Two contractions recover φ and aφ, with the required moment for φ′. The shifted diagonal derivative is 2Jf. These facts supply the hypotheses of `Correlation.hilbert_susceptibility`.
