import Regularity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Differentiability of the nonnegative minimizing branch

Proposition 5(c), the Hilbert-space differentiability used in the response proof.

* `tail_norm` controls the high modes of the inverse number weight.
* `split_identity` and `reconstruct` use the bounded graph identity
  from Regularity to recover the infinite vector from a finite block.
* `bare_continuous` uses continuity of the scalar ground energy and
  the finite Jacobi recurrence at positive source.
* `bare_differentiable` applies the Hellmann–Feynman formula only after
  proving continuity, then differentiates the reconstruction. It can be
  used directly as input to Regularity.susceptibility_of_differentiable.
-/

open Filter Topology
noncomputable section
namespace Gutzwiller.Differentiability
open Correlation Regularity Phase
variable {J μ α : ℝ} {L f : ℝ → ℝ} {U : ℝ → State}

/-- High modes of the inverse weight. -/
def tail (N : ℕ) : H →L[ℝ] H := contract 0
  (fun n => if n < N then 0 else ((n:ℝ)+1)⁻¹) (by
    intro n
    dsimp only
    split
    · simp
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp))

theorem tail_apply (N n : ℕ) (u : H) :
    tail N u n = (if n < N then 0 else ((n:ℝ)+1)⁻¹) * u n := rfl

theorem sq_sum (u : H) : HasSum (fun n => u n ^ 2) (‖u‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [sq] using Tensor.hasSum_dot u u

theorem tail_norm (N : ℕ) : ‖tail N‖ ≤ ((N:ℝ)+1)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le ?_ (sq_sum (tail N u)) ((sq_sum u).mul_left _)
  intro n
  rw [tail_apply, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  · rename_i h
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.add_le_add_right (le_of_not_gt h) 1

def head (N : ℕ) (w : H) : H :=
  ∑ n ∈ Finset.range N, w n • (lp.single 2 n (1:ℝ) : H)

theorem head_apply (N n : ℕ) (w : H) :
    head N w n = if n < N then w n else 0 := by
  rw [head,lp.coeFn_sum,Finset.sum_apply]
  simp [lp.single_apply,Pi.single_apply,Finset.sum_ite_eq,mul_ite]

/-- The Jacobi equation solved for the number-operator graph vector. -/
def graphOp (J μ : ℝ) (L : ℝ → ℝ) (x : ℝ) : H →L[ℝ] H :=
  (2*J*x) • (lo + hi) + (3-2*J+2*μ) • (1 - unweight) +
    (1-2*J*x^2+2*L x) • unweight

/-- At sufficiently high occupation cutoff the tail operator is a strict contraction. -/
theorem small_tail (A : H →L[ℝ] H) : ∃ N : ℕ, ‖tail N * A‖ < 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖A‖
  refine ⟨N,lt_of_le_of_lt (norm_mul_le _ _) ?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (tail_norm N) (norm_nonneg A))
  rw [inv_mul_lt_iff₀ (by positivity)]
  linarith

/-- Vacuum normalization removes the otherwise undetermined scale. -/
def anchor (U : ℝ → State) (x : ℝ) : H :=
  (amplitude (U x) 0)⁻¹ • bare (U x)

theorem anchor_apply (U : ℝ → State) (x : ℝ) (n : ℕ) :
    anchor U x n = (amplitude (U x) 0)⁻¹ * amplitude (U x) n := by
  rw [anchor,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,bare_apply]

theorem split_identity (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) (N : ℕ) :
    (1 - tail N * graphOp J μ L α : H →L[ℝ] H) (anchor U α) = head N (anchor U α) := by
  have he : graphOp J μ L α (bare (U α)) = weighted (U α) :=
    (graph_identity hJ hα h (hu α hα)).symm
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    anchor,map_smul,he]
  apply lp.ext
  funext n
  rw [lp.coeFn_sub,Pi.sub_apply,tail_apply,head_apply]
  by_cases hn : n < N
  · simp only [if_pos hn,zero_mul,sub_zero]
  · rw [if_neg hn,if_neg hn]
    change (amplitude (U α) 0)⁻¹ * bare (U α) n - ((n:ℝ)+1)⁻¹ *
      ((amplitude (U α) 0)⁻¹ * (((n:ℝ)+1) * amplitude (U α) n)) = 0
    rw [bare_apply,mul_left_comm _ (amplitude (U α) 0)⁻¹,
      inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1 ≠ 0)]
    ring

/-- The initial coordinate equals one. -/
theorem first (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) :
    anchor U α 0 = 1 := by
  rw [anchor_apply,inv_mul_cancel₀ (amplitude_positive hJ hα h (hu α hα) 0).ne']

/-- The recurrence generates every finite list of coordinates. -/
theorem successor (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) (n : ℕ) :
    anchor U α (n+1) =
      (δ J μ L α n * anchor U α n - J*α*√(n:ℝ) * anchor U α (n-1)) /
        (J*α*√(n+1)) := by
  have he := amplitude_equation hJ hα h (hu α hα) n
  unfold siteK lower raiseOp at he
  rw [eq_div_iff (by positivity)]
  simp only [anchor_apply]
  linear_combination -(amplitude (U α) 0)⁻¹ * he

theorem coordinate_continuous (hJ : 0 < J) (hα : 0 < α)
    (h : Envelope.Family J μ L f) (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r)
    (hc : ContinuousAt L α) (n : ℕ) :
    ContinuousAt (fun x => anchor U x n) α := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      apply (continuousAt_const (y := (1:ℝ))).congr
      filter_upwards [lt_mem_nhds hα] with x hx
      exact (first hJ hx h hu).symm
    | succ k =>
      have h₁ := ih k (by omega)
      have h₂ := ih (k-1) (by omega)
      have hh : ContinuousAt (fun x =>
          (δ J μ L x k * anchor U x k - J*x*√(k:ℝ) * anchor U x (k-1)) /
            (J*x*√(k+1))) α := by
        have hδ : ContinuousAt (fun x => δ J μ L x k) α := by unfold δ; fun_prop
        have hq : ContinuousAt (fun x : ℝ => J*x*√(k:ℝ)) α := by fun_prop
        have hp : ContinuousAt (fun x : ℝ => J*x*√(k+1)) α := by fun_prop
        exact ((hδ.mul h₁).sub (hq.mul h₂)).div hp (show J*α*√(k+1) ≠ 0 by positivity)
      apply hh.congr
      filter_upwards [lt_mem_nhds hα] with x hx
      exact (successor hJ hx h hu k).symm

theorem coordinate_differentiable (hJ : 0 < J) (hα : 0 < α)
    (h : Envelope.Family J μ L f) (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r)
    (hd : DifferentiableAt ℝ L α) (n : ℕ) :
    DifferentiableAt ℝ (fun x => anchor U x n) α := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      apply (differentiableAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hα] with x hx
      exact first hJ hx h hu
    | succ k =>
      have h₁ := ih k (by omega)
      have h₂ := ih (k-1) (by omega)
      have hh : DifferentiableAt ℝ (fun x =>
          (δ J μ L x k * anchor U x k - J*x*√(k:ℝ) * anchor U x (k-1)) /
            (J*x*√(k+1))) α := by
        have hδ : DifferentiableAt ℝ (fun x => δ J μ L x k) α := by unfold δ; fun_prop
        have hq : DifferentiableAt ℝ (fun x : ℝ => J*x*√(k:ℝ)) α := by fun_prop
        have hp : DifferentiableAt ℝ (fun x : ℝ => J*x*√(k+1)) α := by fun_prop
        exact ((hδ.mul h₁).sub (hq.mul h₂)).div hp (show J*α*√(k+1) ≠ 0 by positivity)
      apply hh.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hα] with x hx
      exact successor hJ hx h hu k

def reconstruction (J μ : ℝ) (L : ℝ → ℝ) (N : ℕ) (x : ℝ) : H →L[ℝ] H :=
  1 - tail N * graphOp J μ L x

theorem reconstruct (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) (hc : ContinuousAt L α) :
    ∃ N : ℕ, IsUnit (reconstruction J μ L N α) ∧
      ∀ᶠ x in 𝓝 α, anchor U x =
        Ring.inverse (reconstruction J μ L N x) (head N (anchor U x)) := by
  obtain ⟨N,hN⟩ := small_tail (graphOp J μ L α)
  refine ⟨N,isUnit_one_sub_of_norm_lt_one hN,?_⟩
  have ht : ContinuousAt (fun x => tail N * graphOp J μ L x) α := by
    unfold graphOp
    fun_prop
  filter_upwards [lt_mem_nhds hα,ht.norm.tendsto.eventually_lt_const hN] with x hx h1
  have hu' : IsUnit (reconstruction J μ L N x) := isUnit_one_sub_of_norm_lt_one h1
  have hh : reconstruction J μ L N x (anchor U x) = head N (anchor U x) :=
    split_identity hJ hx h hu N
  rw [← hh, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel _ hu',
    ContinuousLinearMap.one_apply]

/-- At first we only use continuity of the scalar ground energy. -/
theorem continuous_anchor (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) :
    ContinuousAt (anchor U) α := by
  have hc : ContinuousAt L α :=
    (h.continuous hJ).continuousAt (Ici_mem_nhds hα)
  obtain ⟨N,hN,he⟩ := reconstruct hJ hα h hu hc
  have hA : ContinuousAt (reconstruction J μ L N) α := by
    unfold reconstruction graphOp
    fun_prop
  have hp : ContinuousAt (fun x => head N (anchor U x)) α := by
    unfold head
    apply tendsto_finset_sum
    intro n _
    exact ((coordinate_continuous hJ hα h hu hc n).smul continuousAt_const).tendsto
  have hi := (differentiableAt_inverse (𝕜 := ℝ) hN).continuousAt.comp hA
  exact (hi.clm_apply hp).congr (he.mono fun _ hx => hx.symm)

theorem anchor_norm (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) :
    ‖anchor U α‖ = (amplitude (U α) 0)⁻¹ := by
  have hp := amplitude_positive hJ hα h (hu α hα) 0
  rw [anchor,norm_smul,bare,normalized,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_one]

theorem normalize (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) :
    ‖anchor U α‖⁻¹ • anchor U α = bare (U α) := by
  have hp := amplitude_positive hJ hα h (hu α hα) 0
  rw [anchor_norm hJ hα h hu, inv_inv, anchor, smul_smul, mul_inv_cancel₀ hp.ne',one_smul]

theorem bare_continuous (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) :
    ContinuousAt (fun x => bare (U x)) α := by
  have hc := continuous_anchor hJ hα h hu
  have hn : ‖anchor U α‖ ≠ 0 := by
    rw [anchor_norm hJ hα h hu]
    exact (inv_pos.mpr (amplitude_positive hJ hα h (hu α hα) 0)).ne'
  apply ((hc.norm.inv₀ hn).smul hc).congr
  filter_upwards [lt_mem_nhds hα] with x hx
  exact normalize hJ hx h hu

/-- Continuity of the amplitudes gives graph continuity and thus the
Hellmann–Feynman derivative used when differentiating the finite recurrence. -/
theorem differentiable_anchor (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) :
    DifferentiableAt ℝ (anchor U) α := by
  have hc := continuous_graph hJ hα h hu (bare_continuous hJ hα h hu)
  have hd := (hellmann_feynman hJ hα h hu hc).differentiableAt
  obtain ⟨N,hN,he⟩ := reconstruct hJ hα h hu hd.continuousAt
  have hA : DifferentiableAt ℝ (reconstruction J μ L N) α := by
    unfold reconstruction graphOp
    fun_prop
  have hp : DifferentiableAt ℝ (fun x => head N (anchor U x)) α := by
    unfold head
    apply DifferentiableAt.fun_sum
    intro n _
    exact (coordinate_differentiable hJ hα h hu hd n).fun_smul (differentiableAt_const _)
  have hi := (differentiableAt_inverse (𝕜 := ℝ) hN).comp α hA
  exact (hi.clm_apply hp).congr_of_eventuallyEq he

/-- Hilbert space differentiability of any selected minimizing amplitude. -/
theorem bare_differentiable (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → State.linear J μ (U r) r = L r) :
    DifferentiableAt ℝ (fun x => bare (U x)) α := by
  have ha := differentiable_anchor hJ hα h hu
  have hp : 0 < ‖anchor U α‖ := by
    rw [anchor_norm hJ hα h hu]
    exact inv_pos.mpr (amplitude_positive hJ hα h (hu α hα) 0)
  have hs : DifferentiableAt ℝ (fun x => ‖anchor U x‖^2) α := by
    let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
    have hh : DifferentiableAt ℝ (fun x => inner ℝ (anchor U x) (anchor U x)) α :=
      (B.differentiableAt.comp α ha).clm_apply ha
    simpa only [real_inner_self_eq_norm_sq] using hh
  have hn : DifferentiableAt ℝ (fun x => ‖anchor U x‖) α := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hs.sqrt (sq_pos_of_pos hp).ne'
  apply ((hn.inv hp.ne').fun_smul ha).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hα] with x hx
  exact (normalize hJ hx h hu).symm

end Gutzwiller.Differentiability
