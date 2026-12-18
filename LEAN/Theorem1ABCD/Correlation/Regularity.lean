import Theorem1ABCD.Minimization.Ground
import Theorem1ABCD.LinearProblem.Euler
import Theorem1ABCD.LinearProblem.Envelope
import Theorem1ABCD.Correlation.Correlation
import Theorem1ABCD.Correlation.Tensor

/-!
# Regularity of the one-site minimizing branch

This module connects the variational problem in Occupation.lean to
Correlation.hilbert_susceptibility. It takes any selecting family of
linear minimizers and works with its nonnegative representative.

* amplitude_equation and amplitude_positive follow from Euler.component,
  the modulus comparison and the Jacobi recurrence.
* amplitude_graph proves square summability with weight (1 + n)².
* hellmann_feynman applies the variational envelope, before establishing
  the sign of the susceptibility derivative.
* differentiable_graph recovers number-operator graph differentiability
  from ordinary ℓ² differentiability at a positive source.
* susceptibility_of_differentiable combines these steps. The remaining
  analytic inputs are ordinary ℓ² differentiability and the doubled
  representation. No sign hypothesis on the derivative is used.
-/

namespace Gutzwiller.Regularity

noncomputable section

open Filter Topology State Phase Correlation

variable {J μ α : ℝ} {L f : ℝ → ℝ} {u : State}

/-- The nonnegative representative, independent of the phase of a minimizer. -/
def amplitude (u : State) : Site := fun n => ‖u.ψ n‖

/-- Diagonal of the shifted Jacobi operator. -/
def δ (J μ : ℝ) (L : ℝ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  V J μ n + J*r^2 - L r

theorem amplitude_unit (u : State) : HasSum (fun n => amplitude u n ^ 2) 1 := u.unit

theorem amplitude_moment (u : State) : moment (amplitude u) := by
  apply ((u.moment.add (u.firstMoment.mul_left 2)).add u.unit.summable).congr
  intro n
  unfold amplitude
  ring

/-- The state in the number-operator graph norm, represented in real ℓ². -/
def weighted (u : State) : H :=
  ⟨fun n => ((n:ℝ)+1) * amplitude u n, Tensor.mem_two (amplitude_moment u)⟩

private theorem sqSum (w : H) : HasSum (fun n => w n ^ 2) (‖w‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [sq] using Tensor.hasSum_dot w w

/-- A shift followed by a multiplier of modulus at most one is a contraction. -/
def contract (k : ℕ) (b : Site) (hb : ∀ n, |b n| ≤ 1) : H →L[ℝ] H := by
  have bound (g : H) (n : ℕ) : (b n * g (n+k))^2 ≤ g (n+k)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb n) 2)
  have hs (g : H) : Summable (fun n => (b n * g (n+k))^2) :=
    ((summable_nat_add_iff k).mpr (sqSum g).summable).of_nonneg_of_le
      (fun _ => sq_nonneg _) (bound g)
  let A : H →ₗ[ℝ] H :=
    { toFun := fun g => ⟨fun n => b n * g (n+k), Tensor.mem_two (hs g)⟩
      map_add' := by
        intro u v
        apply lp.ext
        funext n
        exact mul_add _ _ _
      map_smul' := by
        intro a u
        apply lp.ext
        funext n
        exact mul_left_comm _ a _ }
  apply A.mkContinuous 1
  intro g
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have ht := (hasSum_nat_add_iff' k).mpr (sqSum g)
  exact (hasSum_le (bound g) (sqSum (A g)) ht).trans
    (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _))

@[simp] theorem contract_apply (k : ℕ) (b : Site) (hb : ∀ n, |b n| ≤ 1) (g : H) (n : ℕ) :
    contract k b hb g n = b n * g (n+k) := rfl

def unweight : H →L[ℝ] H :=
  contract 0 (fun n => ((n:ℝ)+1)⁻¹) (by
    intro n
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp))

def annihilate : H →L[ℝ] H :=
  contract 1 (fun n => √(n+1) / ((n:ℝ)+2)) (by
    intro n
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [(show 0 ≤ (n:ℝ) by positivity)]⟩)

theorem unweight_apply (g : H) (n : ℕ) :
    unweight g n = ((n:ℝ)+1)⁻¹ * g n := rfl

theorem unweight_moment (g : H) : moment (unweight g) := by
  refine (Tensor.summable_sq g).congr ?_
  intro n
  rw [unweight_apply, mul_inv_cancel_left₀ (by positivity : (n:ℝ)+1 ≠ 0)]

theorem recover (u : State) : ⇑(unweight (weighted u)) = amplitude u := by
  funext n
  rw [unweight_apply]
  exact inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1 ≠ 0) _

theorem annihilate_apply (u : State) (n : ℕ) :
    annihilate (weighted u) n = lower (amplitude u) n := by
  change √(n+1) / ((n:ℝ)+2) * ((((n+1:ℕ):ℝ)+1) * amplitude u (n+1)) = _
  unfold lower
  push_cast
  field_simp
  ring

theorem normalized (u : State) : ‖unweight (weighted u)‖ = 1 := by
  have h := sqSum (unweight (weighted u))
  rw [recover] at h
  nlinarith [h.unique (amplitude_unit u), norm_nonneg (unweight (weighted u))]

theorem modulus_minimizer (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) : linear J μ u.modulus α = L α := by
  refine le_antisymm ((u.modulus_linear μ hJ hα.le).trans ?_) (h.lower _ _ hα.le)
  rw [← hu]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
    (by positivity : 0 ≤ 2*J*α)) _

theorem modulus_field (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) : u.modulus.field.re = u.field.re := by
  have he := (modulus_minimizer hJ hα h hu).trans hu.symm
  have hdiag : State.diagonal J μ u.modulus = State.diagonal J μ u := by
    simp only [State.diagonal, modulus, Complex.norm_real,Real.norm_eq_abs,abs_norm]
  rw [linear, linear, hdiag] at he
  exact mul_left_cancel₀ (by positivity : 2*J*α ≠ 0) (by linarith)

theorem amplitude_jacobi (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) : Jacobi J μ α (L α) u.modulus :=
  Euler.component (fun v => h.lower v _ hα.le) (modulus_minimizer hJ hα h hu)

theorem amplitude_positive (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) : ∀ n, 0 < amplitude u n :=
  State.strictly_positive hJ hα (amplitude_jacobi hJ hα h hu)

theorem amplitude_equation (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) :
    ∀ n, siteK (δ J μ L α) (J*α) (amplitude u) n = 0 := by
  intro n
  have he := congrArg Complex.re (amplitude_jacobi hJ hα h hu n)
  simp only [modulus, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re] at he
  unfold siteK δ lower raiseOp amplitude
  linarith only [he]

/-- Every selection of complex minimizers yields the same amplitude. -/
theorem amplitude_unique (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) {v : State} (hv : linear J μ v α = L α) :
    amplitude u = amplitude v := by
  obtain ⟨z,hz,he⟩ := State.simple hJ hα
    (amplitude_jacobi hJ hα h hu) (amplitude_jacobi hJ hα h hv)
  funext n
  simpa only [modulus, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_norm] using congrArg norm (he n)

/-- The reference value f is identified without differentiating L. -/
theorem amplitude_field (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) :
    HasSum (fun n => amplitude u n * lower (amplitude u) n) (f α) := by
  obtain ⟨v,hv,hf⟩ := h.source α hα.le
  rw [amplitude_unique hJ hα h hu hv, ← hf, ← modulus_field hJ hα h hv]
  refine (Complex.hasSum_re v.modulus.summableField.hasSum).congr_fun ?_
  intro n
  simp only [lower, amplitude, modulus, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

theorem response_inner (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) :
    f α = inner ℝ (unweight (weighted u)) (annihilate (weighted u)) := by
  apply (amplitude_field hJ hα h hu).unique
  apply (Tensor.hasSum_dot _ _).congr_fun
  intro n
  rw [recover, annihilate_apply]

theorem raised_summable (u : State) :
    Summable (fun n => (raiseOp (amplitude u) n)^2) := by
  apply (summable_nat_add_iff 1).mp
  apply (u.firstMoment.add u.unit.summable).congr
  intro n
  rw [raiseOp, mul_pow, Real.sq_sqrt (by positivity), Nat.add_sub_cancel]
  unfold amplitude
  push_cast
  ring

/-- Rearrange the Jacobi equation to isolate the highest power of n. -/
theorem square_identity (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) (n : ℕ) :
    ((n:ℝ)+1)^2 * amplitude u n =
      2*J*α * (lower (amplitude u) n + raiseOp (amplitude u) n) +
      (3-2*J+2*μ) * ((n:ℝ) * amplitude u n) +
      (1-2*J*α^2+2*L α) * amplitude u n := by
  have he := amplitude_equation hJ hα h hu n
  unfold siteK δ V at he
  linear_combination 2 * he

private theorem sqadd {a b : Site} (ha : Summable (fun n => a n ^ 2))
    (hb : Summable (fun n => b n ^ 2)) : Summable (fun n => (a n + b n) ^ 2) := by
  apply ((ha.add hb).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  linarith only [sq_nonneg (a n - b n)]

private theorem sqmul {a : Site} (c : ℝ) (ha : Summable (fun n => a n ^ 2)) :
    Summable (fun n => (c * a n) ^ 2) := by
  simpa only [mul_pow] using ha.mul_left (c^2)

/-- The form domain gives a finite second occupation moment. The
    minimizing equation improves this to a finite fourth moment. -/
theorem amplitude_graph (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) : graphMoment (amplitude u) := by
  have hl : Summable (fun n => lower (amplitude u) n ^ 2) := by
    simpa only [annihilate_apply] using Tensor.summable_sq (annihilate (weighted u))
  have hm : Summable (fun n : ℕ => ((n:ℝ) * amplitude u n)^2) := by
    simpa only [mul_pow, amplitude] using u.moment
  unfold graphMoment
  simp only [square_identity hJ hα h hu]
  exact sqadd (sqadd (sqmul _ (sqadd hl (raised_summable u)))
    (sqmul _ hm)) (sqmul _ (amplitude_unit u).summable)

variable {U : ℝ → State}

/-- Continuity of the order parameter follows from continuity of the
    selected amplitudes in the number-operator graph norm. -/
theorem continuous_response (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → linear J μ (U r) r = L r)
    (hc : ContinuousAt (fun z => weighted (U z)) α) : ContinuousAt f α := by
  have ha := unweight.continuous.continuousAt.comp hc
  have hb := annihilate.continuous.continuousAt.comp hc
  refine (ha.inner (𝕜 := ℝ) hb).congr ?_
  filter_upwards [lt_mem_nhds hα] with z hz
  exact (response_inner hJ hz h (hu z hz)).symm

/-- Hellmann–Feynman from the variational envelope, before proving
    the differential inequality for the susceptibility. -/
theorem hellmann_feynman (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → linear J μ (U r) r = L r)
    (hc : ContinuousAt (fun z => weighted (U z)) α) :
    HasDerivAt L (2*J*(α-f α)) α := by
  apply h.derivative hα
  exact (continuous_response hJ hα h hu hc).div continuousAt_id hα.ne'

theorem shifted_derivative (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → linear J μ (U r) r = L r)
    (hc : ContinuousAt (fun z => weighted (U z)) α) (n : ℕ) :
    HasDerivAt (fun z => δ J μ L z n) (2*J*f α) α := by
  have hs := (((hasDerivAt_id' α).pow 2).const_mul J).const_add (V J μ n)
  apply (hs.sub (hellmann_feynman hJ hα h hu hc)).congr_deriv
  norm_num
  ring

/-- The state and its annihilation image are bounded linear images of
    the same differentiated graph vector. Thus no derivative of f,
    no equation for the tangent and no moment of the tangent are assumed. -/
theorem susceptibility (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → linear J μ (U r) r = L r)
    (hd : DifferentiableAt ℝ (fun z => weighted (U z)) α)
    (hdb : Doubles (Correlation.diagonal J μ α (L α)) (δ J μ L α) (J*α)
      (f α) (amplitude (U α))) :
    ∃ c : ℝ, HasDerivAt (fun z => f z / z) c α ∧ c < 0 := by
  have ha := unweight.hasFDerivAt.comp_hasDerivAt α hd.hasDerivAt
  have hb := annihilate.hasFDerivAt.comp_hasDerivAt α hd.hasDerivAt
  refine hilbert_susceptibility (v := δ J μ L) (d := Correlation.diagonal J μ α (L α))
    hJ hα ha hb ?_ ?_ ?_ (shifted_derivative hJ hα h hu hd.continuousAt)
    ?_ ?_ (unweight_moment _) ?_
  · apply Eventually.of_forall
    intro z n
    simp only [Function.comp_apply, recover, annihilate_apply]
  · exact Eventually.of_forall fun z => normalized (U z)
  · filter_upwards [lt_mem_nhds hα] with z hz
    exact response_inner hJ hz h (hu z hz)
  · filter_upwards [lt_mem_nhds hα] with z hz
    simpa only [Function.comp_apply, recover] using amplitude_equation hJ hz h (hu z hz)
  · simpa only [Function.comp_apply, recover] using amplitude_graph hJ hα h (hu α hα)
  · simpa only [Function.comp_apply, recover] using hdb

/-! ## Recover graph regularity from an ordinary ℓ² derivative -/

/-- The unweighted vector of absolute values of the occupations. -/
def bare (u : State) : H := unweight (weighted u)

theorem bare_apply (u : State) (n : ℕ) : bare u n = amplitude u n := congrFun (recover u) n

private def shiftData (w : H) (n : ℕ) : ℝ :=
  if n = 0 then 0 else w (n-1)

private theorem shift_unit (w : H) : HasSum (fun n => shiftData w n ^ 2) (‖w‖ ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa only [shiftData, Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel,
    Finset.sum_range_one, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] using sqSum w

/-- The unilateral shift, with the vacuum coordinate explicitly zero. -/
def rightShift : H →L[ℝ] H := by
  let A : H →ₗ[ℝ] H :=
    { toFun := fun w => ⟨shiftData w, Tensor.mem_two (shift_unit w).summable⟩
      map_add' := by
        intro u v
        apply lp.ext
        funext n
        change shiftData (u+v) n = shiftData u n + shiftData v n
        cases n <;> simp [shiftData]
      map_smul' := by
        intro a u
        apply lp.ext
        funext n
        change shiftData (a • u) n = a * shiftData u n
        cases n <;> simp [shiftData] }
  apply A.mkContinuous 1
  intro w
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact ((sqSum (A w)).unique (shift_unit w)).le

/-- The ladder operators after division by 1 + N. -/
def lo : H →L[ℝ] H := contract 1 (fun n => √(n+1) / ((n:ℝ)+1)) (by
  intro n
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [(show 0 ≤ (n:ℝ) by positivity)]⟩)

def hi : H →L[ℝ] H := (contract 0 (fun n => √(n:ℝ) / ((n:ℝ)+1)) (by
  intro n
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [(show 0 ≤ (n:ℝ) by positivity)]⟩)).comp
    rightShift

theorem lo_value (u : State) (n : ℕ) :
    lo (bare u) n = lower (amplitude u) n / ((n:ℝ)+1) := by
  change √(n+1)/((n:ℝ)+1) * bare u (n+1) = _
  rw [bare_apply, lower]
  ring

theorem hi_value (u : State) (n : ℕ) :
    hi (bare u) n = raiseOp (amplitude u) n / ((n:ℝ)+1) := by
  change √(n:ℝ)/((n:ℝ)+1) * shiftData (bare u) n = _
  by_cases hn : n = 0
  · simp [hn, shiftData, raiseOp]
  rw [shiftData, if_neg hn, bare_apply, raiseOp]
  ring

/-- Bounded-operator version of the Jacobi identity for the graph vector. -/
def liftGraph (J μ r e : ℝ) (w : H) : H :=
  (2*J*r) • (lo w + hi w) +
  (3-2*J+2*μ) • (w - unweight w) +
  (1-2*J*r^2+2*e) • unweight w

theorem graph_identity (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : linear J μ u α = L α) :
    weighted u = liftGraph J μ α (L α) (bare u) := by
  apply lp.ext
  funext n
  change ((n:ℝ)+1) * amplitude u n =
    2*J*α * (lo (bare u) n + hi (bare u) n) +
      (3-2*J+2*μ) * (bare u n - unweight (bare u) n) +
      (1-2*J*α^2+2*L α) * unweight (bare u) n
  rw [lo_value, hi_value, unweight_apply, bare_apply]
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
  rw [← mul_assoc, ← sq, square_identity hJ hα h hu]
  field_simp
  ring

/-- Weighted continuity uses the energy envelope, hence does not
    presuppose a derivative of either the energy or the response. -/
theorem continuous_graph (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → linear J μ (U r) r = L r)
    (hc : ContinuousAt (fun z => bare (U z)) α) :
    ContinuousAt (fun z => weighted (U z)) α := by
  have he : ContinuousAt L α :=
    (h.continuous hJ).continuousAt (Ici_mem_nhds hα)
  have ht : ContinuousAt (fun z => liftGraph J μ z (L z) (bare (U z))) α := by
    let w : ℝ → H := fun z => bare (U z)
    change ContinuousAt w α at hc
    change ContinuousAt (fun z => liftGraph J μ z (L z) (w z)) α
    unfold liftGraph
    fun_prop
  refine ht.congr ?_
  filter_upwards [lt_mem_nhds hα] with z hz
  exact (graph_identity hJ hz h (hu z hz)).symm

/-- After establishing continuity, Hellmann–Feynman supplies the
    energy derivative in the bounded-operator formula. -/
theorem differentiable_graph (hJ : 0 < J) (hα : 0 < α) (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → linear J μ (U r) r = L r)
    (hd : DifferentiableAt ℝ (fun z => bare (U z)) α) :
    DifferentiableAt ℝ (fun z => weighted (U z)) α := by
  have hc := continuous_graph hJ hα h hu hd.continuousAt
  have he := (hellmann_feynman hJ hα h hu hc).differentiableAt
  have ht : DifferentiableAt ℝ (fun z => liftGraph J μ z (L z) (bare (U z))) α := by
    let w : ℝ → H := fun z => bare (U z)
    change DifferentiableAt ℝ w α at hd
    change DifferentiableAt ℝ (fun z => liftGraph J μ z (L z) (w z)) α
    unfold liftGraph
    fun_prop
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hα] with z hz
  exact graph_identity hJ hz h (hu z hz)

/-- Strict decay from ordinary ℓ² differentiability of the nonnegative
    branch of linear minimizers and the tensor transport. -/
theorem susceptibility_of_differentiable (hJ : 0 < J) (hα : 0 < α)
    (h : Envelope.Family J μ L f)
    (hu : ∀ r, 0 < r → linear J μ (U r) r = L r)
    (hd : DifferentiableAt ℝ (fun z => bare (U z)) α)
    (hdb : Doubles (Correlation.diagonal J μ α (L α)) (δ J μ L α) (J*α)
      (f α) (amplitude (U α))) :
    ∃ c : ℝ, HasDerivAt (fun z => f z / z) c α ∧ c < 0 :=
  susceptibility hJ hα h hu (differentiable_graph hJ hα h hu hd) hdb

end
end Gutzwiller.Regularity
