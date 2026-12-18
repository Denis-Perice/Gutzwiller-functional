import Theorem1ABCD.Minimization.Model
import Theorem1ABCD.Correlation.Regularity
import Theorem1ABCD.ZeroSource.Leakage
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar convexity and the response at zero

Theorem 1(b,d), eq:chi0 and eq:chi0-bis in Content/1_Intro.tex.

* `m` uses the actual linear ground-state response at every positive source.
  `response_limit` verifies its convention at zero even at an atomic tie.
* `self_consistent` and `strict_minimum` give the scalar fixed-point and
  uniqueness statements for any minimizer, including insulating states.
* `first_derivative` and `second_derivative` compute the derivatives in
  the new variable ρ on the positive half-line. `strict_convex` includes
  the endpoint by continuity.
-/

open Filter Set Topology
noncomputable section
namespace Gutzwiller.Convexity
open Phase Attainment
variable {J μ ρ : ℝ} {u : State}

/-- The paper's convention for m₀ at an atomic tie is independent of
the arbitrary minimizing state chosen at source zero in Model.lean. -/
def m (J μ r : ℝ) : ℝ :=
  if r = 0 then
    if μ-J = (n₀ J μ:ℝ) then √(μ-J+1)/2 else 0
  else response J μ r

theorem m_positive_source (J μ : ℝ) {r : ℝ} (hr : 0 < r) :
    m J μ r = response J μ r := if_neg hr.ne'

theorem m_zero_simple (hd : ¬ Degenerate J μ) : m J μ 0 = 0 := by
  rw [m, if_pos rfl, if_neg (mt degenerate_iff.mpr hd)]

theorem m_zero_tied (hd : Degenerate J μ) : m J μ 0 = √(μ-J+1)/2 := by
  rw [m, if_pos rfl, if_pos (degenerate_iff.mp hd)]

/-- At every simple atomic point the arbitrary branch already gives
the correct value of the response at zero. -/
theorem response_zero_simple (hJ : 0 < J) (hd : ¬ Degenerate J μ) :
    response J μ 0 = 0 := by
  let v := branch J μ 0
  have he := (branch_minimum hJ μ 0 le_rfl).le.trans
    (Attainment.lower hJ.le (State.number (n₀ J μ)) _ le_rfl)
  have hc : State.diagonal J μ v ≤ V J μ (n₀ J μ) := by
    simpa only [State.linear,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero,
      sub_zero,State.diagonal_number] using he
  have hs := State.atomic_support hd hc
  have hf : v.field = 0 := by
    apply v.summableField.hasSum.unique
    apply hasSum_zero.congr_fun
    intro k
    by_cases hk : k = n₀ J μ
    · simp [hs (k+1) (by omega)]
    · simp [hs k hk]
  exact congrArg Complex.re hf

/-- Selection of the scalar ground state, including the insulating case. -/
theorem selected (hJ : 0 < J) (hd : Decay J μ) (hu : LinearData.Minimizes J μ u) :
    Selected (response J μ) u.radius := by
  have H := data hJ hd
  obtain ⟨p,hp,_⟩ := (H.response hJ).select
  rw [(((H.scalar hJ hp).2.2 u).mp hu).1]
  exact hp

theorem simple_at_zero (hJ : 0 < J) (hd : Decay J μ)
    (hu : LinearData.Minimizes J μ u) (hz : u.radius = 0) : ¬ Degenerate J μ := by
  intro ht
  obtain ⟨hμ,hc,_⟩ := degenerate_supercritical hJ ht
  exact (((data hJ hd).selected_phase hJ (selected hJ hd hu)).mpr ⟨hμ,hc⟩).ne' hz

/-- The fixed-point identity includes zero when the minimizer is insulating. -/
theorem self_consistent (hJ : 0 < J) (hd : Decay J μ)
    (hu : LinearData.Minimizes J μ u) : m J μ u.radius = u.radius := by
  rcases selected hJ hd hu with hp|⟨hz,_⟩
  · rw [m_positive_source J μ hp.1, hp.2]
  · rw [hz, m_zero_simple (simple_at_zero hJ hd hu hz)]

theorem branch_self_consistent (hJ : 0 < J) (hd : Decay J μ)
    (hu : LinearData.Minimizes J μ u) : response J μ u.radius = u.radius := by
  rcases selected hJ hd hu with hp|⟨hz,_⟩
  · exact hp.2
  · rw [hz, response_zero_simple hJ (simple_at_zero hJ hd hu hz)]

/-- Strict scalar minimization with respect to the nonnegative source. -/
theorem strict_minimum (hJ : 0 < J) (hd : Decay J μ) (hu : LinearData.Minimizes J μ u)
    {r : ℝ} (hr : 0 ≤ r) (hne : r ≠ u.radius) : L J μ u.radius < L J μ r :=
  ((data hJ hd).response hJ).strict_minimum (selected hJ hd hu) hJ
    (data hJ hd).energy_cont (data hJ hd).derivative hr hne

theorem iterations (hJ : 0 < J) (hd : Decay J μ) (hu : LinearData.Minimizes J μ u)
    (x : ℕ → ℝ) (hx : 0 < x 0) (hs : ∀ i, x (i+1) = m J μ (x i)) :
    (Monotone x ∨ Antitone x) ∧ Tendsto x atTop (𝓝 u.radius) := by
  have H := data hJ hd
  have hp : ∀ i, 0 < x i := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [hs,m_positive_source J μ ih]
      exact (H.response hJ).pos _ ih
  apply H.converge hJ (selected hJ hd hu) hx
  intro i
  rw [hs,m_positive_source J μ (hp i)]

/-- Squaring the minimizing source gives the unique minimizing density
parameter of the convex scalar problem. -/
theorem strict_squared_minimum (hJ : 0 < J) (hd : Decay J μ)
    (hu : LinearData.Minimizes J μ u) (hρ : 0 ≤ ρ) (hne : ρ ≠ u.radius^2) :
    L J μ (√(u.radius^2)) < L J μ (√ρ) := by
  rw [Real.sqrt_sq (show 0 ≤ u.radius from norm_nonneg _)]
  apply strict_minimum hJ hd hu (Real.sqrt_nonneg _)
  intro he
  apply hne
  rw [← he, Real.sq_sqrt hρ]

/-- The selected linear minimizer has the true moment and field sums. -/
theorem branch_moments (hJ : 0 < J) (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    let u := branch J μ r
    Tail.Moments (Regularity.amplitude u) (response J μ r)
      (Compactness.rho u.ψ) (q u) := by
  let u := branch J μ r
  refine ⟨fun _ => norm_nonneg _,u.unit,u.firstMoment.hasSum,u.moment.hasSum,?_⟩
  apply (Regularity.amplitude_field hJ hr (family hJ μ)
    (branch_minimum hJ μ r hr.le)).congr_fun
  intro i
  unfold Correlation.lower
  ring

/-- At a tie, leakage outside the two resonant sites is bounded by the
diagonal cost. The resonant bond contributes at most √(n+1)/2. -/
theorem tied_bound (hJ : 0 < J) (ht : Degenerate J μ)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    let n := n₀ J μ
    let C := ((n:ℝ)+3) * (4*J*|response J μ 1|)
    (response J μ r - √((n:ℝ)+1)/2)^2 ≤ C*r*((n:ℝ)+2+C) := by
  let n := n₀ J μ
  let u := branch J μ r
  let ψ := Regularity.amplitude u
  let ρ := Compactness.rho u.ψ
  let C := ((n:ℝ)+3) * (4*J*|response J μ 1|)
  change (response J μ r - √((n:ℝ)+1)/2)^2 ≤ C*r*((n:ℝ)+2+C)
  have he : μ-J = (n:ℝ) := degenerate_iff.mp ht
  have hm : Tail.Moments ψ (response J μ r) ρ (q u) := branch_moments hJ μ hr
  obtain ⟨hmass,hmiss,hgap,hle⟩ := Rays.leakage hm n
  have hg : Rays.gap n ρ (q u) = 2 * (State.diagonal J μ u - V J μ n) := by
    rw [diagonal_eq, Rays.gap, V]
    unfold ρ
    rw [show J-μ = -(n:ℝ) by linarith]
    ring
  have hc : State.diagonal J μ u - V J μ n ≤
      2*J*r*(response J μ r - √((n:ℝ)+1)/2) := by
    have hh := (branch_minimum hJ μ r hr.le).le.trans (tied_trial hJ ht hr.le)
    change State.linear J μ u r ≤ V J μ n + J*r^2 - J*r*√((n:ℝ)+1) at hh
    rw [State.linear,show u.field.re = response J μ r from rfl] at hh
    linarith
  have hn : 0 ≤ response J μ r - √((n:ℝ)+1)/2 :=
    nonneg_of_mul_nonneg_right (by linarith only [hgap,hg,hc]) (by positivity : 0 < 2*J*r)
  have hb : Rays.mass n ψ + Rays.missing n ψ ρ ≤ C*r := by
    have hh := (family hJ μ).monotone hJ (mem_Ici.mpr hr.le) (mem_Ici.mpr zero_le_one) hr'
    have hupper : response J μ r - √((n:ℝ)+1)/2 ≤ |response J μ 1| :=
      (sub_le_self _ (by positivity)).trans (hh.trans (le_abs_self _))
    apply hle.trans
    unfold C
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hg,hc,mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ 2*J*r)]
  have he' : Rays.edge n ψ ≤ √((n:ℝ)+1)/2 := by
    unfold Rays.edge
    unfold Rays.mass at hmass
    have hh : ψ n * ψ (n+1) ≤ 1/2 := by linarith [sq_nonneg (ψ n - ψ (n+1))]
    linarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg ((n:ℝ)+1))]
  have hρ : 1+ρ ≤ (n:ℝ)+2+C := by
    have h₁ := mul_le_of_le_one_right (show 0 ≤ C by unfold C; positivity) hr'
    have h₂ := mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hmass
    unfold Rays.mass at h₂
    unfold Rays.missing at hb
    linarith only [h₁,h₂,hb,hmass,sq_nonneg (ψ n)]
  refine (pow_le_pow_left₀ hn (sub_le_sub_left he' _) 2).trans ?_
  exact (Rays.edge_error hm n).trans (mul_le_mul hb hρ
    (by linarith [sq_nonneg (response J μ r), (Tail.moment_bounds hm).2.1])
    (by unfold C; positivity))

theorem tied_response_limit (hJ : 0 < J) (ht : Degenerate J μ) :
    Tendsto (response J μ) (𝓝[>] 0) (𝓝 (√(μ-J+1)/2)) := by
  let n := n₀ J μ
  let C := ((n:ℝ)+3) * (4*J*|response J μ 1|)
  rw [degenerate_iff.mp ht]
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb := (hid.const_mul C).mul_const ((n:ℝ)+2+C)
  rw [mul_zero,zero_mul] at hb
  have hsq : Tendsto (fun r => (response J μ r - √((n:ℝ)+1)/2)^2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) ?_ hb
    filter_upwards [self_mem_nhdsWithin,hid.eventually_lt_const zero_lt_one] with r hr h1
    exact tied_bound hJ ht hr h1.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs,Real.sqrt_zero] using hsq.sqrt

/-- The convention at zero agrees with the actual one-sided response limit. -/
theorem response_limit (hJ : 0 < J) (μ : ℝ) :
    Tendsto (response J μ) (𝓝[>] 0) (𝓝 (m J μ 0)) := by
  by_cases ht : Degenerate J μ
  · rw [m_zero_tied ht]
    exact tied_response_limit hJ ht
  rw [m_zero_simple ht]
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := (Zero.simple_limit hJ ht (family hJ μ)).mul hid
  rw [mul_zero] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_mul_cancel₀ _ (ne_of_gt hr)

/-- Positive-source susceptibility, used only at r > 0. -/
def ratio (J μ r : ℝ) : ℝ := m J μ r / r

theorem ratio_derivative (hd : Decay J μ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ratio J μ) (deriv (ratio J μ) r) r ∧ deriv (ratio J μ) r < 0 := by
  obtain ⟨d,h,k⟩ := hd r hr
  have he : HasDerivAt (ratio J μ) d r := by
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    rw [ratio, m_positive_source J μ hx]
  rw [he.deriv]
  exact ⟨he,k⟩

/-- The derivative J(1 − χ₀(√ρ)) at positive density. -/
theorem first_derivative (hJ : 0 < J) (hd : Decay J μ) (hρ : 0 < ρ) :
    HasDerivAt (fun t => L J μ (√t)) (J * (1 - ratio J μ (√ρ))) ρ := by
  have hp := Real.sqrt_pos.mpr hρ
  have he := (data hJ hd).derivative (√ρ) hp
  apply (he.comp ρ (Real.hasDerivAt_sqrt hρ.ne')).congr_deriv
  rw [ratio,m_positive_source J μ hp]
  field_simp

/-- The derivative of the previous expression, with the factor 1/(2√ρ). -/
theorem second_derivative (hJ : 0 < J) (hd : Decay J μ) (hρ : 0 < ρ) :
    HasDerivAt (deriv (fun t => L J μ (√t)))
      (-J / (2 * √ρ) * deriv (ratio J μ) (√ρ)) ρ := by
  have he := (ratio_derivative hd (Real.sqrt_pos.mpr hρ)).1
  have h := ((he.comp ρ (Real.hasDerivAt_sqrt hρ.ne')).const_sub 1).const_mul J
  have heq : J * -(deriv (ratio J μ) (√ρ) * (1 / (2 * √ρ))) =
      -J / (2 * √ρ) * deriv (ratio J μ) (√ρ) := by ring
  apply (h.congr_deriv heq).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hρ] with x hx
  exact (first_derivative hJ hd hx).deriv

/-- Strict convexity on the closed half-line uses only continuity at zero. -/
theorem strict_convex (hJ : 0 < J) (hd : Decay J μ) :
    StrictConvexOn ℝ (Ici (0:ℝ)) (fun t => L J μ (√t)) := by
  have hc : ContinuousOn (fun t => L J μ (√t)) (Ici (0:ℝ)) :=
    (data hJ hd).energy_cont.comp Real.continuous_sqrt.continuousOn
      (fun x _ => Real.sqrt_nonneg x)
  apply strictConvexOn_of_deriv2_pos (convex_Ici _) hc
  rw [interior_Ici]
  intro x hx
  change 0 < x at hx
  change 0 < deriv (deriv (fun t => L J μ (√t))) x
  rw [(second_derivative hJ hd hx).deriv]
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hJ) (by positivity))
    (ratio_derivative hd (Real.sqrt_pos.mpr hx)).2

end Gutzwiller.Convexity
