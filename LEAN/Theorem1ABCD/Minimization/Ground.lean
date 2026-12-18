import Theorem1ABCD.LinearProblem.Coercivity
import Theorem1ABCD.Minimization.FixedPoint
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Topology ComplexConjugate
namespace Gutzwiller
open Phase State
noncomputable section

/-- Linear inputs. The gap formula is only assumed for the right limit.
The assumptions on the positive half-line concern the derivative of the
susceptibility, not any fixed point, nonlinear minimizer or phase. -/
structure LinearData (J μ : ℝ) (L f : ℝ → ℝ) : Prop where
  lower : ∀ u r, 0 ≤ r → L r ≤ linear J μ u r
  attain : ∀ r, 0 ≤ r → ∃ u, linear J μ u r = L r
  component : ∀ u r, 0 < r → linear J μ u r = L r → Jacobi J μ r (L r) u
  energy_cont : ContinuousOn L (Ici 0)
  derivative : ∀ r : ℝ, 0 < r → HasDerivAt L (2 * J * (r - f r)) r
  susceptibility : ∀ r : ℝ, 0 < r → ∃ d : ℝ,
    HasDerivAt (fun x => f x / x) d r ∧ d < 0
  simple_limit : ¬ Degenerate J μ →
    Tendsto (fun x => f x / x) (𝓝[>] (0:ℝ)) (𝓝 (simpleResponse J μ (n₀ J μ)))
  tied_limit : Degenerate J μ → Tendsto (fun x => f x / x) (𝓝[>] (0:ℝ)) atTop

namespace LinearData
variable {J μ p : ℝ} {L f : ℝ → ℝ}

theorem reduction (h : LinearData J μ L f) (hJ : 0 < J) :
    Reduction State (energy J μ) radius L (aligned J μ) J where
  radius u := norm_nonneg _
  square u r _ := by unfold aligned energy; ring
  lower u r hr := by
    obtain ⟨z,hz,hzr⟩ := align u J μ
    rw [← hzr]
    exact h.lower _ _ hr
  attain r hr := by
    obtain ⟨u,hu⟩ := h.attain r hr
    refine ⟨u,le_antisymm ?_ ?_⟩
    · rw [← hu]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
        (by positivity : 0 ≤ 2*J*r)) _
    · obtain ⟨z,hz,hzr⟩ := align u J μ
      rw [← hzr]
      exact h.lower _ _ hr

theorem field_value (h : LinearData J μ L f) (hJ : 0 < J)
    (u : State) (r : ℝ) (hr : 0 < r) (hu : linear J μ u r = L r) :
    u.field.re = f r := by
  have hm : IsLocalMin (fun x => linear J μ u x - L x) r := by
    filter_upwards [lt_mem_nhds hr] with x hx
    change linear J μ u r - L r ≤ linear J μ u x - L x
    rw [hu,sub_self]
    exact sub_nonneg.mpr (h.lower u x hx.le)
  have hd : HasDerivAt (linear J μ u) (J*(2*r)-2*J*u.field.re) r := by
    have hc := (((hasDerivAt_id' r).pow 2).const_mul J).const_add (diagonal J μ u)
    have hl := ((hasDerivAt_id' r).const_mul (2*J)).mul_const u.field.re
    simpa [linear] using hc.sub hl
  have he := hm.hasDerivAt_eq_zero (hd.sub (h.derivative r hr))
  apply mul_left_cancel₀ hJ.ne'
  linarith

theorem nonnegative (h : LinearData J μ L f) (hJ : 0 < J)
    (r : ℝ) (hr : 0 < r) : 0 ≤ f r := by
  obtain ⟨u,hu⟩ := h.attain r hr.le
  have he := (h.reduction hJ).lower u r hr.le
  rw [← hu] at he
  have ha := h.field_value hJ u r hr hu
  unfold linear aligned at he
  have hh : u.radius ≤ u.field.re := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*J*r by positivity)
    linarith
  rw [← ha]
  exact (norm_nonneg _).trans hh

/-- Comparison of the two test states makes the response monotone. -/
theorem monotone (h : LinearData J μ L f) (hJ : 0 < J) :
    MonotoneOn f (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he | hlt
  · rw [he]
  obtain ⟨u,hu⟩ := h.attain x (le_of_lt hx)
  obtain ⟨v,hv⟩ := h.attain y (le_of_lt hy)
  have ex := h.field_value hJ _ _ hx hu
  have ey := h.field_value hJ _ _ hy hv
  have a := hu.le.trans (h.lower v x (le_of_lt hx))
  have b := hv.le.trans (h.lower u y (le_of_lt hy))
  simp only [linear,ex,ey] at a b
  by_contra! hgt
  linarith [mul_pos (mul_pos hJ (sub_pos.mpr hlt)) (sub_pos.mpr hgt)]

theorem phase_iff (h : LinearData J μ L f) (hJ : 0 < J) :
    AboveOne f ↔ 0 < μ ∧ Jc μ < J := by
  by_cases hd : Degenerate J μ
  · obtain ⟨hμ,hc,-⟩ := degenerate_supercritical hJ hd
    exact iff_of_true (infinite_threshold (h.tied_limit hd)) ⟨hμ,hc⟩
  rw [← supercritical_iff hJ, finite_threshold (h.simple_limit hd)]
  rw [chi, if_neg (mt degenerate_iff.mpr hd), ← EReal.coe_one, EReal.coe_lt_coe_iff]

theorem response (h : LinearData J μ L f) (hJ : 0 < J) : Response f := by
  have hc : ContinuousOn (fun x => f x / x) (Ioi 0) := by
    intro x hx
    obtain ⟨d,hd,-⟩ := h.susceptibility x hx
    exact hd.continuousAt.continuousWithinAt
  have ha : StrictAntiOn (fun x => f x / x) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0) hc
    rw [isOpen_Ioi.interior_eq]
    intro x hx
    obtain ⟨d,hd,hn⟩ := h.susceptibility x hx
    exact hd.deriv.symm ▸ hn
  refine ⟨?_,?_,h.monotone hJ,ha,?_⟩
  · intro x hx
    have hx' : 0 < x+1 := by linarith
    have hn := div_nonneg (h.nonnegative hJ _ hx') hx'.le
    have hg : 0 < f x / x := hn.trans_lt (ha hx hx' (by linarith))
    exact (by simpa using (lt_div_iff₀ hx).mp hg)
  · apply (hc.mul continuousOn_id).congr
    intro x hx
    exact (div_mul_cancel₀ _ (ne_of_gt hx)).symm
  · by_contra! hno
    obtain ⟨b,hb,hb'⟩ := Coercivity.grows hJ L h.attain
    have ha : AntitoneOn L (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) h.energy_cont
      · rw [interior_Ici]
        exact fun x hx => (h.derivative x hx).differentiableAt.differentiableWithinAt
      rw [interior_Ici]
      intro x hx
      rw [(h.derivative x hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hno x hx))
    exact hb'.not_ge (ha (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hb.le) hb.le)

theorem selected_phase (h : LinearData J μ L f) (hJ : 0 < J) (hp : Selected f p) :
    0 < p ↔ 0 < μ ∧ Jc μ < J :=
  ((h.response hJ).selected_pos hp).trans (h.phase_iff hJ)

theorem converge (h : LinearData J μ L f) (hJ : 0 < J) (hp : Selected f p)
    {u : ℕ → ℝ} (h0 : 0 < u 0) (step : ∀ i, u (i+1) = f (u i)) :
    (Monotone u ∨ Antitone u) ∧ Tendsto u atTop (𝓝 p) := by
  obtain ⟨q,hq,hm,hl⟩ := (h.response hJ).iterations h0 step
  have he : q = p := (h.response hJ).select.unique hq hp
  exact ⟨hm,he ▸ hl⟩

def Minimizes (J μ : ℝ) (u : State) : Prop :=
  ∀ v, energy J μ u ≤ energy J μ v

def SameOrbit (u v : State) : Prop :=
  ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ∀ n : ℕ, u.ψ n = a * b^n * v.ψ n

theorem scalar (h : LinearData J μ L f) (hJ : 0 < J) (hp : Selected f p) :
    (∃ u, energy J μ u = L p) ∧ (∀ u, L p ≤ energy J μ u) ∧
    ∀ u, Minimizes J μ u ↔ u.radius = p ∧ aligned J μ u p = L p :=
  (h.response hJ).ground hp hJ h.energy_cont h.derivative (h.reduction hJ)

theorem insulator (h : LinearData J μ L f) (hJ : 0 < J) (hp : Selected f 0)
    {u : State} (hu : Minimizes J μ u) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ n, u.ψ n = a * (number (n₀ J μ)).ψ n := by
  have hd : ¬ Degenerate J μ := by
    intro ht
    obtain ⟨hm,hc,-⟩ := degenerate_supercritical hJ ht
    exact (lt_irrefl (0:ℝ)) ((h.selected_phase hJ hp).mpr ⟨hm,hc⟩)
  have he := (((h.scalar hJ hp).2.2 u).mp hu).2.le.trans
    (h.lower (number (n₀ J μ)) 0 le_rfl)
  have hdg : diagonal J μ u ≤ V J μ (n₀ J μ) := by
    simpa [linear,aligned,diagonal_number] using he
  have ha (n : ℕ) : u.ψ n = u.ψ (n₀ J μ) * (number (n₀ J μ)).ψ n := by
    by_cases hn : n = n₀ J μ
    · simp [hn,number]
    · simp [hn,number,atomic_support hd hdg n hn]
  exact ⟨_, phase_norm ha,ha⟩

theorem orbit (h : LinearData J μ L f) (hJ : 0 < J) (hp : Selected f p)
    {u v : State} (hu : Minimizes J μ u) (hv : Minimizes J μ v) :
    SameOrbit u v := by
  rcases hp.nonneg.eq_or_lt with he | hpos
  · subst p
    obtain ⟨a,ha,ua⟩ := h.insulator hJ hp hu
    obtain ⟨b,hb,vb⟩ := h.insulator hJ hp hv
    refine ⟨a/b,1,by simp [ha,hb],norm_one,fun n => ?_⟩
    rw [ua n,vb n,one_pow,mul_one,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mp
      (show ‖b‖ ≠ 0 by rw [hb]; exact one_ne_zero))]
  obtain ⟨a,ha,ua⟩ := align u J μ
  obtain ⟨b,hb,vb⟩ := align v J μ
  have hlin := (h.scalar hJ hp).2.2
  obtain ⟨z,hz,hz'⟩ := State.simple hJ hpos
    (h.component _ p hpos ((ua p).trans ((hlin u).mp hu).2))
    (h.component _ p hpos ((vb p).trans ((hlin v).mp hv).2))
  refine ⟨z,b/a,hz,by simp [ha,hb],fun n => ?_⟩
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  apply mul_left_cancel₀ (pow_ne_zero n hne)
  change a^n * u.ψ n = _
  rw [show a^n * u.ψ n = z * (b^n * v.ψ n) from hz' n,div_pow]
  field_simp

/-- Nonlinear conclusions from the one-site linear assumptions. In particular
the zero-field tie is included and the phase is decided by J and μ alone. -/
theorem ground_state (h : LinearData J μ L f) (hJ : 0 < J) :
    (∃ u, Minimizes J μ u) ∧
    (∀ u v, Minimizes J μ u → Minimizes J μ v → SameOrbit u v) ∧
    ∀ u, Minimizes J μ u →
      (0 < u.radius ↔ 0 < μ ∧ Jc μ < J) ∧
      (0 < u.radius → f u.radius = u.radius) ∧
      (u.radius = 0 → ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ n,
        u.ψ n = a * (number (n₀ J μ)).ψ n) ∧
      ∀ x : ℕ → ℝ, 0 < x 0 → (∀ i, x (i+1) = f (x i)) →
        (Monotone x ∨ Antitone x) ∧ Tendsto x atTop (𝓝 u.radius) := by
  obtain ⟨q,hq,-⟩ := (h.response hJ).select
  obtain ⟨⟨w,hw⟩,hl,hs⟩ := h.scalar hJ hq
  refine ⟨⟨w,fun v => hw.trans_le (hl v)⟩,fun _ _ => h.orbit hJ hq,fun u hu => ?_⟩
  have hp : Selected f u.radius := ((hs u).mp hu).1.symm ▸ hq
  refine ⟨h.selected_phase hJ hp,fun hpos => ?_,fun hz => h.insulator hJ (hz ▸ hp) hu,
    fun _ => h.converge hJ hp⟩
  exact (hp.resolve_right (fun he => hpos.ne he.1.symm)).2

end LinearData

namespace State

def modulus (u : State) : State where
  ψ n := ↑‖u.ψ n‖
  unit := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_norm] using u.unit
  moment := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_norm] using u.moment

theorem field_modulus (u : State) :
    u.modulus.field.re = ∑' n : ℕ, √(n+1)*‖u.ψ n‖*‖u.ψ (n+1)‖ := by
  rw [field, Complex.re_tsum u.modulus.summableField]
  apply tsum_congr
  intro n
  simp only [modulus,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem radius_le (u : State) : u.radius ≤ u.modulus.field.re := by
  rw [radius,field,field_modulus]
  have hs := (Complex.hasSum_re u.modulus.summableField.hasSum).summable
  have hn : (fun n : ℕ => ‖conj (u.ψ n) * (Real.sqrt (n+1) : ℂ) * u.ψ (n+1)‖) =
      fun n : ℕ => √(n+1)*‖u.ψ n‖*‖u.ψ (n+1)‖ := by
    funext n
    simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (congrArg (fun a : ℕ → ℝ => ∑' i, a i) hn)
  rw [hn]
  refine hs.congr fun n => ?_
  simp only [modulus,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem modulus_linear (u : State) {J r : ℝ} (μ : ℝ) (hj : 0 < J) (hr : 0 ≤ r) :
    linear J μ u.modulus r ≤ aligned J μ u r := by
  have he : diagonal J μ u.modulus = diagonal J μ u := by
    simp only [diagonal,modulus,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  rw [linear,he,aligned]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left u.radius_le (by positivity)) _

theorem strictly_positive {J μ p e : ℝ} {u : State} (hj : 0 < J) (hp : 0 < p)
    (hu : Jacobi J μ p e u.modulus) : ∀ n : ℕ, 0 < ‖u.ψ n‖ := by
  intro n
  induction n with
  | zero =>
    apply norm_pos_iff.mpr
    intro he
    exact first_ne_zero hj hp hu (by simp [modulus,he])
  | succ k ih =>
    by_contra! h
    have hz := le_antisymm h (norm_nonneg _)
    have he := congrArg Complex.re (hu (k+1))
    simp only [modulus, Nat.add_sub_cancel, hz, Complex.ofReal_zero, mul_zero,
      ← Complex.ofReal_mul, Complex.sub_re,Complex.ofReal_re, Complex.zero_re] at he
    have hn : 0 < J*p*√((↑(k+1:ℕ)):ℝ)*‖u.ψ k‖ := by positivity
    have hm : 0 ≤ J*p*√((↑(k+1:ℕ):ℝ)+1)*‖u.ψ (k+1+1)‖ := by positivity
    linarith

end State

namespace LinearData
variable {J μ p : ℝ} {L f : ℝ → ℝ} {u : State}

theorem modulus_ground (h : LinearData J μ L f) (hJ : 0 < J)
    (hp : Selected f p) (hu : Minimizes J μ u) :
    linear J μ u.modulus p = L p := by
  have he := ((h.scalar hJ hp).2.2 u).mp hu
  exact le_antisymm ((u.modulus_linear μ hJ hp.nonneg).trans_eq he.2)
    (h.lower _ _ hp.nonneg)

theorem positive_occupations (h : LinearData J μ L f) (hJ : 0 < J)
    (hs : 0 < μ ∧ Jc μ < J) (hu : Minimizes J μ u) :
    ∀ n : ℕ, 0 < ‖u.ψ n‖ := by
  obtain ⟨p,hp,-⟩ := (h.response hJ).select
  have hpos := (h.selected_phase hJ hp).mpr hs
  exact strictly_positive hJ hpos
    (h.component _ _ hpos (h.modulus_ground hJ hp hu))

end LinearData

end
end Gutzwiller
