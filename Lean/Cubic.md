# Joint cubic law

`Gutzwiller.Cubic.law` proves the joint limit required by `Critical.CubicLaw` for the actual minimizing response. Its only hypotheses are μ > 0 and μ outside the nonnegative integers. The limit covers independent variations of J and the chemical potential approaching (Jc(μ), μ), with the source r tending to zero through positive values.

## Argument

1. On a neighborhood of the limiting point, the unique atomic occupation is n = ⌈μ⌉. A positive gap, the variational trial |n⟩ and a density bound force concentration at n. The vector x obtained by dividing the positive representative by its nth coordinate tends coordinatewise to |n⟩.
2. Write R for the diagonal reduced inverse at the atomic point, a = JR and Φ for the field. The occupation equations give x = |n⟩ + r F(x), with F(x) = a(Φx − (Φx)ₙ x). The normalized energy shift N(r) is (ΦF(x))ₙ.
3. For y at source qr, set D = (x−y)/((1−q)r). The secant of F gives an exact equation D = F(x) + qr G(x,y,D), linear in D on the right. For q = 1 ± r³, concentration gives r⁴D → 0. Each use of this equation removes one power of r until D converges. Each row uses only its two neighbors.
4. Let b = (Φu₃)ₙ in the notation of `Quartic.lean`. The two limits of (N(r)−N(qr))/((1−q)r²) are b for comparison with the atomic value at q = 0, and 2b for q = 1 ± r³. The linear response is evaluated at the current parameters throughout.
5. The variational upper and lower secants squeeze the cubic defect to −2b. The formal fourth-order identity identifies this with the boundary value of the fourth energy coefficient divided by 12J, in the derivative normalization of the paper.

The argument does not assume the sign of the susceptibility derivative, differentiability of the minimizing branch or a uniform Taylor estimate.

## The actual energy

`energy_peano` evaluates the energy itself for arbitrary joint approaches to a fixed simple occupation in the open interval n−1 < s−J < n. The source r can tend to zero through either sign. Indeed, the number rotation by π proves `energy_abs`. With χ = `Critical.response`, for (J,s) → (J₀,s₀) and r → 0,

    L(J,s,r) = L(J,s,0) + J(1−χ(J,s))r² + fourth(J₀,s₀)r⁴/24 + o(r⁴).

In `energy_boundary`, (J,s) = (Jc(μ),μ) is fixed and χ = 1, so the two-sided limit of (L(J,s,r)−L(J,s,0))/r⁴ is `Critical.fourthAt μ / 24`. This identifies the coefficient of the fourth power. [SmoothEnergy.fourth_eq](SmoothEnergy.lean) identifies 24 times this value with the classical fourth derivative. `SmoothEnergy.critical_exponent` and `SmoothEnergy.transverse_exponent` use the derivative directly in the horizontal and transverse prefactors. At a positive-hopping lobe crossing, the transverse statement also specifies which one-sided limit to take through the sign of the normal velocity.

## Verification

Use Lean 4.24.0 and matching Mathlib with the compiled local modules `Critical`, `Model`, `Regularity` and their dependencies on `LEAN_PATH`. Run `lean Cubic.lean`.
