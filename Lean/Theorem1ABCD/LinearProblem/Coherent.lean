import Theorem1ABCD.LinearProblem.Occupation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
## Coherent trial for the Gutzwiller energy

We normalize the weights μⁿ/n! by their convergent sum and use the exact
recursion to compute both number moments and the complex field. The theorem
`Gutzwiller.Coherent.trial` gives the trial energy used in the occupation
bound, also at μ = 0.
-/

noncomputable section
namespace Gutzwiller.Coherent
open Phase ComplexConjugate

variable {μ : ℝ}

def raw (μ : ℝ) (n : ℕ) : ℝ := μ^n / (n.factorial : ℝ)

def Z (μ : ℝ) := ∑' n, raw μ n

def prob (μ : ℝ) (n : ℕ) := raw μ n / Z μ

theorem raw_summable (μ : ℝ) : Summable (raw μ) :=
  Real.summable_pow_div_factorial μ

theorem Z_eq_exp (μ : ℝ) : Z μ = Real.exp μ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

theorem Z_pos (_hm : 0 ≤ μ) : 0 < Z μ := by
  rw [Z_eq_exp]
  exact Real.exp_pos μ

theorem prob_nonneg (hm : 0 ≤ μ) (n : ℕ) : 0 ≤ prob μ n := by
  exact div_nonneg (by unfold raw; positivity) (Z_pos hm).le

theorem prob_sum (hm : 0 ≤ μ) : HasSum (prob μ) 1 := by
  have h := (raw_summable μ).hasSum.div_const (Z μ)
  change HasSum (prob μ) (Z μ / Z μ) at h
  rwa [div_self (Z_pos hm).ne'] at h

theorem recurrence (μ : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * prob μ (n+1) = μ * prob μ n := by
  unfold prob raw
  rw [← mul_div_assoc, ← mul_div_assoc μ, pow_succ', Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  have hfn : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  field_simp

theorem first (hm : 0 ≤ μ) :
    HasSum (fun n : ℕ => (n:ℝ) * prob μ n) μ := by
  have step := (hasSum_nat_add_iff (f := fun i : ℕ => (i:ℝ)*prob μ i) (g:=μ) 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero] at step
  apply step
  have h := (prob_sum hm).mul_left μ
  rw [mul_one] at h
  exact h.congr_fun (fun i => by rw [Nat.cast_add, Nat.cast_one, recurrence])

theorem second (hm : 0 ≤ μ) :
    HasSum (fun n : ℕ => (n:ℝ)^2 * prob μ n) (μ^2 + μ) := by
  have step := (hasSum_nat_add_iff (f := fun i : ℕ => (i:ℝ)^2*prob μ i) (g:=μ^2+μ) 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero] at step
  apply step
  have h := ((first hm).add (prob_sum hm)).mul_left μ
  rw [show μ*(μ+1) = μ^2+μ by ring] at h
  apply h.congr_fun
  intro n
  rw [Nat.cast_add, Nat.cast_one, pow_two, mul_assoc ((n:ℝ)+1), recurrence]
  ring

theorem norm_sq (hm : 0 ≤ μ) (n : ℕ) :
    ‖(Real.sqrt (prob μ n) : ℂ)‖^2 = prob μ n := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (prob_nonneg hm n)]

def state (μ : ℝ) (hm : 0 ≤ μ) : State where
  ψ n := (Real.sqrt (prob μ n) : ℂ)
  unit := (prob_sum hm).congr_fun fun n => norm_sq hm n
  moment := (second hm).summable.congr fun n => by rw [norm_sq hm]

/-- Occupation coefficients of the coherent state of amplitude √μ in Proposition 3(a). -/
theorem state_apply (hm : 0 ≤ μ) (n : ℕ) :
    (state μ hm).ψ n =
      ((Real.exp (-μ / 2) * Real.sqrt μ ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  have hp : Real.sqrt (μ^n) = Real.sqrt μ ^ n := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm, Real.sq_sqrt hm]
  change (Real.sqrt (prob μ n) : ℂ) = _
  rw [prob, raw, Z_eq_exp, Real.sqrt_div (by positivity), Real.sqrt_div (pow_nonneg hm n),
    hp, ← Real.exp_half, neg_div, Real.exp_neg]
  congr 1
  ring

theorem annihilation (hm : 0 ≤ μ) (n : ℕ) :
    Real.sqrt ((n:ℝ)+1) * Real.sqrt (prob μ (n+1)) =
      Real.sqrt μ * Real.sqrt (prob μ n) := by
  rw [← Real.sqrt_mul (by positivity), recurrence, Real.sqrt_mul hm]

theorem field_sum (hm : 0 ≤ μ) :
    HasSum (fun n : ℕ => conj ((state μ hm).ψ n) *
        (Real.sqrt (n+1) : ℂ) * (state μ hm).ψ (n+1))
      (Real.sqrt μ : ℂ) := by
  have h := (prob_sum hm).mul_left (Real.sqrt μ)
  rw [mul_one] at h
  apply (Complex.hasSum_ofReal.mpr h).congr_fun
  intro n
  simp only [state, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [mul_assoc, annihilation hm, mul_left_comm, Real.mul_self_sqrt (prob_nonneg hm n)]

theorem field (hm : 0 ≤ μ) : (state μ hm).field = (Real.sqrt μ : ℂ) :=
  (field_sum hm).tsum_eq

theorem radius (hm : 0 ≤ μ) : (state μ hm).radius = Real.sqrt μ := by
  rw [State.radius, field hm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem diagonal_sum (J : ℝ) (hm : 0 ≤ μ) :
    HasSum (fun n => V J μ n * ‖(state μ hm).ψ n‖^2) (J*μ - μ^2/2) := by
  have h := ((first hm).mul_left (J-μ-1/2)).add ((second hm).mul_left (1/2))
  rw [show (J-μ-1/2)*μ + 1/2*(μ^2+μ) = J*μ-μ^2/2 by ring] at h
  apply h.congr_fun
  intro n
  simp only [state, norm_sq hm, V]
  ring

theorem energy (J : ℝ) (hm : 0 ≤ μ) :
    State.energy J μ (state μ hm) = -(μ^2)/2 := by
  rw [State.energy, State.diagonal, (diagonal_sum J hm).tsum_eq, radius hm, Real.sq_sqrt hm]
  ring

theorem trial (J μ : ℝ) (hm : 0 ≤ μ) : ∃ u : State, State.energy J μ u = -(μ^2)/2 :=
  ⟨state μ hm, energy J hm⟩

end Gutzwiller.Coherent
