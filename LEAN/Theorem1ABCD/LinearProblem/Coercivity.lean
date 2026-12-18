import Theorem1ABCD.LinearProblem.Occupation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Form-domain estimates and growth of the linear ground energy

Lower bounds from `prop:ground-linear` (a) and coercivity for the scalar reduction.

* `radius_sq_le` proves the kinetic inequality directly from the
  occupation series. `diagonal_lower` sums a tangent to the on-site potential.
* `lower_start` and `explicit_lower` are eq:lower-bound-start and
  eq:lower-bound-h in Content/2_Proofs.tex.
* `moment_estimate` controls the second occupation moment uniformly
  in every nonnegative source, for use in the compactness argument.
* `quadratic_lower` and `coercive` prove the divergence of every attained
  energy as the source tends to infinity. `grows` gives the strict comparison.
-/

open Filter Topology ComplexConjugate
noncomputable section
namespace Gutzwiller.Coercivity
open Phase
variable {J μ r : ℝ}

/-- The expected occupation. -/
def density (u : State) : ℝ := ∑' n : ℕ, (n:ℝ) * ‖u.ψ n‖ ^ 2

theorem density_nonneg (u : State) : 0 ≤ density u :=
  tsum_nonneg fun n => by positivity

/-- Shift the annihilation sum by one. Its zeroth term in the original
number expectation vanishes identically. -/
theorem shifted_density (u : State) :
    HasSum (fun n : ℕ => ((n:ℝ) + 1) * ‖u.ψ (n+1)‖ ^ 2) (density u) := by
  simpa [density] using (hasSum_nat_add_iff' 1).mpr u.firstMoment.hasSum

/-- The Cauchy–Schwarz estimate for the actual infinite occupation series. -/
theorem radius_sq_le (u : State) : u.radius ^ 2 ≤ density u := by
  letI : FiniteDimensional ℝ ℂ := .of_fintype_basis Complex.basisOneI
  have hs := summable_norm_iff.mpr u.summableField
  have ha := norm_tsum_le_tsum_norm hs
  have hp : 0 ≤ u.radius := norm_nonneg _
  have bound := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * u.radius by positivity)
  have hc : 2 * u.radius *
      (∑' n : ℕ, ‖conj (u.ψ n) * (Real.sqrt (n+1) : ℂ) * u.ψ (n+1)‖) ≤
      u.radius ^ 2 * 1 + density u := by
    refine hasSum_le ?_ (hs.hasSum.mul_left (2 * u.radius))
      ((u.unit.mul_left (u.radius ^ 2)).add (shifted_density u))
    intro n
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := sq_nonneg (u.radius * ‖u.ψ n‖ - √(↑n+1) * ‖u.ψ (n+1)‖)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h
    linarith
  have hh : 2 * u.radius * u.radius ≤ u.radius ^ 2 * 1 + density u := bound.trans hc
  linarith

theorem kinetic_nonneg (u : State) : 0 ≤ density u - u.radius ^ 2 :=
  sub_nonneg.mpr (radius_sq_le u)

theorem radius_le (u : State) : u.radius ≤ √(density u) :=
  Real.le_sqrt_of_sq_le (radius_sq_le u)

/-- Sum the tangent inequality for the on-site quadratic at the mean density. -/
theorem diagonal_lower (J μ : ℝ) (u : State) :
    (density u)^2 / 2 - (μ - J + 1/2) * density u ≤ State.diagonal J μ u := by
  have h : (density u - (μ-J+1/2)) * density u - (density u ^ 2 / 2) * 1 ≤
      State.diagonal J μ u := by
    refine hasSum_le ?_
      ((u.firstMoment.hasSum.mul_left (density u - (μ-J+1/2))).sub
        (u.unit.mul_left (density u ^ 2 / 2))) (u.summableDiagonal J μ).hasSum
    intro n
    unfold V
    linarith [mul_nonneg (sq_nonneg ((n:ℝ) - density u)) (sq_nonneg ‖u.ψ n‖)]
  linarith

/-- The nonlinear energy controls density, independently of the hopping. -/
theorem nonlinear_lower (hJ : 0 ≤ J) (μ : ℝ) (u : State) :
    (density u)^2 / 2 - (μ + 1/2) * density u ≤ State.energy J μ u := by
  unfold State.energy
  linarith [diagonal_lower J μ u, mul_nonneg hJ (kinetic_nonneg u)]

/-- Linear ground state, eq:lower-bound-start. -/
theorem lower_start (hJ : 0 ≤ J) (hr : 0 ≤ r) (μ : ℝ) (u : State) :
    J*r^2 + (density u)^2 / 2 - (μ-J+1/2) * density u - 2*J*r*√(density u) ≤
      State.linear J μ u r := by
  have h : u.field.re ≤ √(density u) := (Complex.re_le_norm _).trans (radius_le u)
  unfold State.linear
  linarith [diagonal_lower J μ u, mul_le_mul_of_nonneg_left h (show 0 ≤ 2*J*r by positivity)]

/-- A form-domain bound uniform in the nonnegative source. -/
theorem moment_estimate (hJ : 0 ≤ J) (hr : 0 ≤ r) (μ : ℝ) (u : State) :
    (∑' n : ℕ, (n:ℝ)^2 * ‖u.ψ n‖ ^ 2) ≤ 4 * (State.linear J μ u r + (μ+1/2)^2) := by
  have hc : (∑' n : ℕ, (n:ℝ)^2 * ‖u.ψ n‖ ^ 2) ≤
      4 * (State.diagonal J μ u - J * density u + (μ+1/2)^2 * 1) := by
    refine hasSum_le ?_ u.moment.hasSum
      ((((u.summableDiagonal J μ).hasSum.sub (u.firstMoment.hasSum.mul_left J)).add
        (u.unit.mul_left ((μ+1/2)^2))).mul_left 4)
    intro n
    unfold V
    linarith [mul_nonneg (sq_nonneg ((n:ℝ) - 2 * (μ+1/2))) (sq_nonneg ‖u.ψ n‖)]
  have he : u.field.re ≤ √(density u) := (Complex.re_le_norm _).trans (radius_le u)
  have h := mul_nonneg hJ (sq_nonneg (r - √(density u)))
  rw [sub_sq, Real.sq_sqrt (density_nonneg u)] at h
  unfold State.linear
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*J*r by positivity)]

/-- The sublevel-set estimate for the compactness argument. -/
theorem second_moment_bound (hJ : 0 ≤ J) (hr : 0 ≤ r) :
    ∃ B : ℝ, ∀ u : State, (∑' n : ℕ, (n:ℝ)^2 * ‖u.ψ n‖ ^ 2) ≤
      4 * (State.linear J μ u r + B) :=
  ⟨(μ+1/2)^2, moment_estimate hJ hr μ⟩

/-- The factor 3 and the denominator 4 in eq:lower-bound-h. -/
theorem quartic_young {y x : ℝ} (hy : 0 ≤ y) :
    2*y*x ≤ x^4 / 4 + 3*(y^4 / 4) ^ (1/3:ℝ) := by
  let z := (2*y) ^ (1/3:ℝ)
  have hc : ∀ a : ℝ, 0 ≤ a → (a ^ (1/3:ℝ)) ^ (3:ℕ) = a := by
    intro a ha
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have hz : z ^ 3 = 2*y := hc _ (by positivity)
  have he : z ^ 4 / 4 = (y^4 / 4) ^ (1/3:ℝ) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
    rw [hc _ (by positivity)]
    calc
      _ = (z^3)^4 / 64 := by ring
      _ = _ := by rw [hz]; ring
  rw [← he, ← hz]
  linarith [mul_nonneg (sq_nonneg (x - z))
    (add_nonneg (sq_nonneg (x + z)) (show (0:ℝ) ≤ 2*z^2 by positivity))]

/-- Linear ground state, eq:lower-bound-h, on the full normalized form domain. -/
theorem explicit_lower (hJ : 0 ≤ J) (hr : 0 ≤ r) (μ : ℝ) (u : State) :
    J*r^2 - max (μ-J+1/2) 0 ^ 2 - 3*((J*r)^4 / 4) ^ (1/3:ℝ) ≤
      State.linear J μ u r := by
  have h₁ : (μ-J+1/2) * density u ≤ (density u)^2 / 4 + max (μ-J+1/2) 0 ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right (le_max_left (μ-J+1/2) 0) (density_nonneg u)
    linarith [sq_nonneg (density u / 2 - max (μ-J+1/2) 0)]
  have h₂ := quartic_young (mul_nonneg hJ hr) (x := √(density u))
  rw [show (√(density u))^4 = (density u)^2 by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (density_nonneg u)]] at h₂
  linarith [lower_start hJ hr μ u]

/-- Completing squares gives a simpler global quadratic lower bound. -/
theorem quadratic_lower (hJ : 0 ≤ J) (hr : 0 ≤ r) (μ : ℝ) (u : State) :
    (J/2) * r^2 - (μ+J+1/2)^2 / 2 ≤ State.linear J μ u r := by
  have h := mul_nonneg hJ (sq_nonneg (r - 2*√(density u)))
  rw [sub_sq, mul_pow, Real.sq_sqrt (density_nonneg u)] at h
  linarith [lower_start hJ hr μ u, sq_nonneg (density u - (μ+J+1/2))]

/-- Any attained linear energy tends to infinity at large positive source. -/
theorem coercive (hJ : 0 < J) (L : ℝ → ℝ)
    (attain : ∀ r, 0 ≤ r → ∃ u, State.linear J μ u r = L r) :
    Tendsto L atTop atTop := by
  have hh : Tendsto (fun r : ℝ => (J/2) * r^2 + -((μ+J+1/2)^2 / 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
      (show 0 < J/2 by positivity))
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hh.eventually (eventually_ge_atTop b), eventually_ge_atTop 0] with r hb hr
  obtain ⟨u,hu⟩ := attain r hr
  rw [← hu]
  exact hb.trans (quadratic_lower hJ.le hr μ u)

/-- The strict growth test used when applying the fixed-point criterion. -/
theorem grows (hJ : 0 < J) (L : ℝ → ℝ)
    (attain : ∀ r, 0 ≤ r → ∃ u, State.linear J μ u r = L r) :
    ∃ b, 0 < b ∧ L 0 < L b :=
  ((eventually_gt_atTop 0).and
    ((coercive hJ L attain).eventually (eventually_gt_atTop (L 0)))).exists

end Gutzwiller.Coercivity
