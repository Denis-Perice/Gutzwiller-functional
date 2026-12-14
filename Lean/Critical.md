# Critical exponent

`Critical.lean` checks the proof of Theorem 1(e) in the namespace `Gutzwiller.Critical`. All parameters and the order parameter are real. The boundary point has μ > 0 and μ outside the nonnegative integers.

## Checked results

- `stable_occupation` and `boundary_factor` derive the local occupation and the product of the two gaps from the lobe equation. `fourthAt_positive` excludes atomic degeneracy and applies the fourth-order calculation in `Quartic`.
- `linear_limit` uses the exact susceptibility difference in `Phase`. `cubic_limit` evaluates the joint cubic limit on the positive fixed point. `square_limit` divides the two limits and cancels the boundary hopping.
- `horizontal` proves the asymptotic equivalence α₀ ∼ C √(J − Jc(μ)) as J decreases to the boundary, with C² = 12(2⌈μ⌉ − μ) / ((1 + μ − Jc(μ)) E₄). Here E₄ is `Quartic.fourth (Jc μ) μ`.
- `transverse` proves α₀ ∼ C √(|v| |t|) with v = J′(0) − Jc′(μ(0)) μ′(0) ≠ 0 and C evaluated at μ(0). The proof checks differentiability of Jc and deduces the superfluid side from the sign of v. The two orientations correspond to t tending to zero through positive or negative values.

## Inputs from earlier results

[Cubic.law](Cubic.lean) supplies the joint cubic limit. [Boundary.radius_tendsto_zero](Boundary.lean) gives α₀ → 0. Together with the positive fixed-point identity these prove `Gutzwiller.horizontal` and `Gutzwiller.crossing` for minimizers. In [SmoothEnergy.lean](SmoothEnergy.lean), `critical_exponent` and `transverse_exponent` express both prefactors using the fourth derivative of the variational energy.

## Verification

Use Lean and Mathlib 4.24.0. With Mathlib and the current directory on `LEAN_PATH`, run the following in the Lean folder.

```text
lean -o Phase.olean Phase.lean
lean -o Quartic.olean Quartic.lean
lean Critical.lean
```
