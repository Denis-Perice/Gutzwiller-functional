import Theorem1ABCD.Minimization.Model
import Theorem1ABCD.Correlation.Bridge
import Theorem1ABCD.Correlation.Regularity

/-!
# Linking the doubled operator and the full occupation model

The right derivative at the origin, the variational problem, the sign
calculation and the fixed point argument are proved in their respective
modules. This file records the precise analytic inputs for this route.
-/

namespace Gutzwiller
open Attainment Regularity Correlation

variable {J μ : ℝ}

def SmoothBranch (J μ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (fun z => bare (branch J μ z)) r

def DoubleForm (J μ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → Bridge.Spectral (Correlation.diagonal J μ r (L J μ r)) (J*r)

def ChangeOfBasis (J μ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → Nonempty (Tensor.Rotation (δ J μ (L J μ) r) (J*r)
    (K (Correlation.diagonal J μ r (L J μ r)) (J*r)) destroy create)

/-- No assumption about the sign of a correlation or a derivative. -/
theorem decay_from_operators (hj : 0 < J) (hd : SmoothBranch J μ)
    (hT : ChangeOfBasis J μ) (hs : DoubleForm J μ) : Decay J μ := by
  intro r hr
  have H := family hj μ
  have hu := branch_minimum hj μ r hr.le
  let u := branch J μ r
  apply susceptibility_of_differentiable hj hr H
    (fun z hz => branch_minimum hj μ z hz.le) (hd r hr)
  obtain ⟨T⟩ := hT r hr
  exact Bridge.doubles T (hs r hr) (amplitude_positive hj hr H hu 0).ne'
    (amplitude_unit u) (amplitude_moment u) (amplitude_field hj hr H hu)
    (amplitude_equation hj hr H hu)

/-- Relate the real quadratic form in the tensor calculation directly to
the already minimized complex variational functional. -/
theorem real_form {u : State} {x : Site} (hx : ∀ n, u.ψ n = (x n : ℂ))
    (J μ r e : ℝ) :
    Bridge.siteEnergy (fun n => Phase.V J μ n + J*r^2-e) (J*r) x =
    State.linear J μ u r - e := by
  have hb : ∀ n, ‖u.ψ n‖^2 = x n ^ 2 := by
    intro n
    rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hs : HasSum (fun n => x n * Correlation.lower x n) u.field.re := by
    apply (Complex.hasSum_re u.summableField.hasSum).congr_fun
    intro n
    simp only [hx,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,Correlation.lower]
    ring
  have ht : HasSum (fun n => x n * raiseOp x n) u.field.re := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,raiseOp,Nat.cast_zero, Real.sqrt_zero,
      zero_mul,mul_zero,sub_zero]
    apply hs.congr_fun
    intro n
    simp only [Correlation.lower, Nat.add_sub_cancel, Nat.cast_succ]
    ring
  have hg := ((u.summableDiagonal J μ).hasSum.add (u.unit.mul_left (J*r^2-e))).sub
    ((hs.add ht).mul_left (J*r))
  unfold Bridge.siteEnergy State.linear State.diagonal
  convert hg.tsum_eq using 1
  · apply tsum_congr
    intro n
    simp only [siteK,hb]
    ring
  · ring

theorem normalize_real {x : Site} (hx : moment x) (hne : ∃ n, x n ≠ 0) :
    ∃ (v : State) (y : Site) (c : ℝ), 0 < c ∧
      (∀ n, v.ψ n = (y n : ℂ)) ∧ ∀ n, x n = c * y n := by
  have hs : Summable (fun n => x n ^ 2) :=
    Tensor.summable_sq (⟨x,Tensor.moment.mem hx⟩ : Tensor.Site)
  have ht : Summable (fun n : ℕ => (n:ℝ)^2 * x n ^2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hx
    intro n
    rw [mul_pow]
    gcongr
    linarith
  let c := √(∑' n, x n ^2)
  have hp : 0 < ∑' n, x n ^2 := by
    obtain ⟨i,hi⟩ := hne
    exact (sq_pos_of_ne_zero hi).trans_le (hs.le_tsum i (fun _ _ => sq_nonneg _))
  have hc : 0 < c := Real.sqrt_pos_of_pos hp
  let y := fun n => x n / c
  have he (n : ℕ) : ‖(y n : ℂ)‖^2 = x n ^2 / c^2 := by
    simp [y,Real.norm_eq_abs,div_pow]
  let v : State := {
    ψ := fun n => ↑(y n)
    unit := by
      have hh := hs.hasSum.div_const (c^2)
      have hd : (∑' n, x n ^ 2)/c^2 = 1 := by
        unfold c
        rw [Real.sq_sqrt hp.le, div_self hp.ne']
      rw [hd] at hh
      simpa only [he] using hh
    moment := by
      simp only [he,← mul_div_assoc]
      exact ht.div_const _ }
  exact ⟨v,y,c,hc,fun _ => rfl,fun _ => (mul_div_cancel₀ _ hc.ne').symm⟩

theorem pullback {r : ℝ} (hj : 0 < J) (hr : 0 < r) :
    Bridge.OneSite (δ J μ (L J μ) r) (J*r) (amplitude (branch J μ r)) := by
  let d := δ J μ (L J μ) r
  have test (x : Site) (hx : moment x) (hne : ∃ n, x n ≠ 0) :
      ∃ (v : State) (y : Site) (c : ℝ), 0 < c ∧
        (∀ n, v.ψ n = (y n : ℂ)) ∧ (∀ n, x n = c * y n) ∧
        Bridge.siteEnergy d (J*r) x = c^2 * (State.linear J μ v r - L J μ r) := by
    obtain ⟨v,y,c,hc,hv,he⟩ := normalize_real hx hne
    refine ⟨v,y,c,hc,hv,he,?_⟩
    rw [← real_form hv J μ r, Bridge.siteEnergy, Bridge.siteEnergy,← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [siteK,he,Correlation.lower,raiseOp,d,δ]
    ring
  constructor
  · intro x hx
    by_cases hn : ∃ n, x n ≠ 0
    · obtain ⟨v,_,_,hc,_,_,he⟩ := test x hx hn
      rw [he]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Attainment.lower hj.le _ _ hr.le))
    push_neg at hn
    simp [Bridge.siteEnergy,hn]
  · intro x hx hz
    by_cases hn : ∃ n, x n ≠ 0
    · obtain ⟨v,y,c,hc,hv,he,hs⟩ := test x hx hn
      rw [hs] at hz
      have hm := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
      have hmw := modulus_minimizer hj hr (family hj μ) (branch_minimum hj μ r hr.le)
      have hl := fun t => Attainment.lower (μ := μ) hj.le t r hr.le
      obtain ⟨z,_,hzz⟩ := State.simple hj hr (Euler.component hl hm) (Euler.component hl hmw)
      refine ⟨c*z.re,fun n => ?_⟩
      have hy := congrArg Complex.re (hzz n)
      simp only [hv,State.modulus,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        mul_zero,sub_zero] at hy
      rw [he n,hy,mul_assoc]
      rfl
    push_neg at hn
    exact ⟨0,fun n => by rw [hn,zero_mul]⟩

end Gutzwiller
