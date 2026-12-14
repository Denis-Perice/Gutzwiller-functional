import Quartic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Critical exponent of the mean-field order parameter

Theorem 1(e), proof in Content/3_Diagram.tex.

* `boundary_geometry`, `stable_occupation` and `boundary_factor` derive the
  fixed occupation and gap identities directly from the lobe in `Phase`.
* `fourthAt_positive` checks nondegeneracy and applies `Quartic.fourth_positive`.
* `linear_limit` and `cubic_limit` implement the two limits in the proof.
  The hypotheses `CubicLaw`, `Selected` and convergence of the minimizer's
  order parameter to zero are the analytic inputs from the earlier results.
* `path_equivalence` derives the leading term at any positive normal scale.
  `horizontal` gives the exact fixed-μ coefficient and `transverse` treats
  either orientation of a differentiable crossing at positive hopping.
-/

open Filter Topology Asymptotics

noncomputable section
namespace Gutzwiller.Critical
open Gutzwiller.Phase

variable {ι : Type} {L : Filter ι} {μ E₄ v : ℝ}

def NotInteger (μ : ℝ) : Prop := ∀ n : ℕ, μ ≠ (n : ℝ)

def gapProduct (n : ℕ) (J s : ℝ) : ℝ :=
  ((n:ℝ) + J - s) * (s - J - n + 1)

/-- The square of the constant in eq:ground-critical-equivalence. -/
def coefficientSq (μ E₄ : ℝ) : ℝ :=
  12 * (2 * (⌈μ⌉₊:ℝ) - μ) / ((1 + μ - Jc μ) * E₄)

def response (J s : ℝ) : ℝ := simpleResponse J s (n₀ J s)

/-- Joint form of the locally uniform expansion eq:ground-fourth-expansion.
Here m J s a is the one-site response and E₄ is the fourth derivative of
the ground energy at zero source, evaluated at the boundary parameters. -/
def CubicLaw (m : ℝ → ℝ → ℝ → ℝ) (μ E₄ : ℝ) : Prop :=
  Tendsto (fun p : (ℝ × ℝ) × ℝ =>
    (response p.1.1 p.1.2 * p.2 - m p.1.1 p.1.2 p.2) / p.2 ^ 3)
    ((𝓝 (Jc μ, μ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 (E₄ / (12 * Jc μ)))

/-- The superfluid part of Theorem 1(b,c), imposed only where it applies. -/
def Selected (m : ℝ → ℝ → ℝ → ℝ) (J s a : ℝ) : Prop :=
  0 < s → Jc s < J → 0 < a ∧ m J s a = a

theorem boundary_geometry (hμ : 0 < μ) (hi : NotInteger μ) :
    0 < Jc μ ∧ μ < (⌈μ⌉₊:ℝ) ∧ (⌈μ⌉₊:ℝ) - 1 < μ - Jc μ := by
  have hu := lt_of_le_of_ne (Nat.le_ceil μ) (hi ⌈μ⌉₊)
  have hl := Nat.ceil_lt_add_one hμ.le
  have hn : (0:ℝ) < ⌈μ⌉₊ := hμ.trans hu
  have hd : 0 < 2 * (⌈μ⌉₊:ℝ) - μ := by linarith
  rw [Jc_on_lobe hμ rfl]
  refine ⟨div_pos (mul_pos (by linarith) (by linarith)) hd, hu, ?_⟩
  rw [lt_sub_comm, div_lt_iff₀ hd]
  nlinarith [mul_pos hn (show 0 < μ - (⌈μ⌉₊:ℝ) + 1 by linarith)]

theorem boundary_factor (hμ : 0 < μ) :
    gapProduct ⌈μ⌉₊ (Jc μ) μ = Jc μ * (1 + μ - Jc μ) := by
  have hd : 0 < 2 * (⌈μ⌉₊:ℝ) - μ := by linarith [Nat.le_ceil μ]
  have he := (eq_div_iff hd.ne').mp (Jc_on_lobe hμ rfl)
  unfold gapProduct
  nlinarith

theorem boundary_positive (hμ : 0 < μ) (hi : NotInteger μ) :
    0 < gapProduct ⌈μ⌉₊ (Jc μ) μ ∧ 0 < 1 + μ - Jc μ := by
  obtain ⟨hj,hu,hl⟩ := boundary_geometry hμ hi
  exact ⟨mul_pos (by linarith) (by linarith), by linarith⟩

theorem coefficient_positive (hμ : 0 < μ) (hi : NotInteger μ) (he : 0 < E₄) :
    0 < coefficientSq μ E₄ := by
  have hp := (boundary_positive hμ hi).2
  exact div_pos (mul_pos (by norm_num) (by linarith [Nat.le_ceil μ])) (mul_pos hp he)

/-- Local stability of the shifted ceiling at nonintegral positive μ. -/
theorem stable_occupation {J s : ι → ℝ} (hμ : 0 < μ) (hi : NotInteger μ)
    (hj : Tendsto J L (𝓝 (Jc μ))) (hs : Tendsto s L (𝓝 μ)) :
    ∀ᶠ t in L, 0 < J t ∧ 0 < s t ∧ s t ≤ (n₀ (J t) (s t):ℝ) ∧ n₀ (J t) (s t) = ⌈μ⌉₊ := by
  obtain ⟨hc,hu,hl⟩ := boundary_geometry hμ hi
  filter_upwards [hj.eventually_const_lt hc, hs.eventually_const_lt hμ, hs.eventually_lt_const hu,
    (hs.sub hj).eventually_const_lt hl] with t ht ht' hup hlo
  have hn : 0 < ⌈μ⌉₊ := Nat.ceil_pos.mpr hμ
  have he : n₀ (J t) (s t) = ⌈μ⌉₊ := by
    apply (Nat.ceil_eq_iff hn.ne').mpr
    rw [Nat.cast_sub hn, Nat.cast_one]
    exact ⟨hlo,by linarith⟩
  exact ⟨ht,ht',by rw [he]; exact hup.le,he⟩

/-- The lobe is differentiable at every positive nonintegral μ. -/
theorem critical_differentiable (hμ : 0 < μ) (hi : NotInteger μ) :
    DifferentiableAt ℝ Jc μ := by
  let n := ⌈μ⌉₊
  let F : ℝ → ℝ := fun s => ((n:ℝ) - s) * (s - n + 1) / (2 * n - s)
  have hu : μ < (n:ℝ) := lt_of_le_of_ne (Nat.le_ceil μ) (hi n)
  have hl : (n:ℝ) - 1 < μ := by
    unfold n
    linarith [Nat.ceil_lt_add_one hμ.le]
  have hg : Jc =ᶠ[𝓝 μ] F := by
    filter_upwards [eventually_gt_nhds hμ, eventually_gt_nhds hl,
      eventually_lt_nhds hu] with s hs h₁ h₂
    have hn : 0 < n := Nat.ceil_pos.mpr hμ
    apply Jc_on_lobe hs
    apply (Nat.ceil_eq_iff hn.ne').mpr
    rw [Nat.cast_sub hn, Nat.cast_one]
    exact ⟨h₁,h₂.le⟩
  have hF : DifferentiableAt ℝ F μ := by
    have hid : DifferentiableAt ℝ (fun x : ℝ => x) μ := differentiableAt_id
    exact ((hid.const_sub (n:ℝ)).mul ((hid.sub_const (n:ℝ)).add_const 1)).div
      (hid.const_sub (2*(n:ℝ))) (show 2*(n:ℝ)-μ ≠ 0 by linarith)
  exact hF.congr_of_eventuallyEq hg

/-- The fourth derivative from the normalized perturbation equations. -/
def fourthAt (μ : ℝ) : ℝ := Quartic.fourth (Jc μ) μ

/-- Positive hopping on an open lobe excludes a degenerate atomic ground state. -/
theorem fourthAt_positive (hμ : 0 < μ) (hi : NotInteger μ) :
    0 < fourthAt μ := by
  have hj := (boundary_geometry hμ hi).1
  exact Quartic.fourth_positive hj (fun n hn => (mott_occupation hj hμ le_rfl).1 ⟨n, hn⟩)

variable {J s a d : ι → ℝ} {m : ℝ → ℝ → ℝ → ℝ}

/-- The linear term in eq:ground-transverse-linear-limit. Here d is a
positive scale such as J−Jc or |t|, and v is the speed relative to it. -/
theorem linear_limit (hμ : 0 < μ) (hi : NotInteger μ)
    (hj : Tendsto J L (𝓝 (Jc μ))) (hs : Tendsto s L (𝓝 μ))
    (hv : Tendsto (fun t => (J t - Jc (s t)) / d t) L (𝓝 v)) :
    Tendsto (fun t => (response (J t) (s t) - 1) / d t) L
      (𝓝 ((2 * (⌈μ⌉₊:ℝ) - μ) * v / gapProduct ⌈μ⌉₊ (Jc μ) μ)) := by
  let n := ⌈μ⌉₊
  have hd : Tendsto (fun t => gapProduct n (J t) (s t)) L (𝓝 (gapProduct n (Jc μ) μ)) :=
    ((tendsto_const_nhds.add hj).sub hs).mul
      (((hs.sub hj).sub tendsto_const_nhds).add tendsto_const_nhds)
  have hn : Tendsto (fun t => 2 * (n:ℝ) - s t) L (𝓝 (2 * (n:ℝ) - μ)) :=
    tendsto_const_nhds.sub hs
  have h := (hn.mul hv).div hd (boundary_positive hμ hi).1.ne'
  apply h.congr'
  filter_upwards [stable_occupation hμ hi hj hs] with t ht
  obtain ⟨hj',hs',hl,he⟩ := ht
  simp only [Pi.div_apply, response]
  rw [critical_difference hj' hs' hl, he]
  unfold gapProduct n
  ring

/-- Substitution in the local cubic expansion, eq:ground-critical-asymptotic. -/
theorem cubic_limit (hc : CubicLaw m μ E₄)
    (hj : Tendsto J L (𝓝 (Jc μ))) (hs : Tendsto s L (𝓝 μ))
    (ha : Tendsto a L (𝓝 0)) (hfp : ∀ᶠ t in L, 0 < a t ∧ m (J t) (s t) (a t) = a t) :
    Tendsto (fun t => (response (J t) (s t) - 1) / a t ^ 2) L
      (𝓝 (E₄ / (12 * Jc μ))) := by
  have hpos : Tendsto a L (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ha,hfp.mono fun _ h => h.1⟩
  apply (hc.comp ((hj.prodMk_nhds hs).prodMk hpos)).congr'
  filter_upwards [hfp] with t ht
  simp only [Function.comp_apply, ht.2]
  have h := ht.1
  field_simp

/-- The superfluid condition follows from a positive normal speed. -/
theorem selected_branch (hμ : 0 < μ) (hs : Tendsto s L (𝓝 μ))
    (hd : ∀ᶠ t in L, 0 < d t) (hv : 0 < v)
    (hn : Tendsto (fun t => (J t - Jc (s t)) / d t) L (𝓝 v))
    (hsel : ∀ᶠ t in L, Selected m (J t) (s t) (a t)) :
    ∀ᶠ t in L, 0 < a t ∧ m (J t) (s t) (a t) = a t := by
  filter_upwards [hs.eventually_const_lt hμ, hd, hn.eventually_const_lt hv, hsel]
    with t ht hd' hnorm hsel'
  have hg : Jc (s t) < J t := sub_pos.mp ((div_pos_iff_of_pos_right hd').mp hnorm)
  exact hsel' ht hg

theorem square_limit (hμ : 0 < μ) (hi : NotInteger μ) (he : 0 < E₄) (hc : CubicLaw m μ E₄)
    (hj : Tendsto J L (𝓝 (Jc μ))) (hs : Tendsto s L (𝓝 μ)) (ha : Tendsto a L (𝓝 0))
    (hd : ∀ᶠ t in L, 0 < d t) (hv : 0 < v)
    (hn : Tendsto (fun t => (J t - Jc (s t)) / d t) L (𝓝 v))
    (hsel : ∀ᶠ t in L, Selected m (J t) (s t) (a t)) :
    Tendsto (fun t => a t ^ 2 / d t) L (𝓝 (coefficientSq μ E₄ * v)) := by
  have hfp := selected_branch hμ hs hd hv hn hsel
  have hlin := linear_limit hμ hi hj hs hn
  have hcub := cubic_limit hc hj hs ha hfp
  have hp := (boundary_geometry hμ hi).1
  have hb : 0 < E₄ / (12 * Jc μ) := by positivity
  have h := hlin.div hcub hb.ne'
  have heq : ((2 * (⌈μ⌉₊:ℝ) - μ) * v / gapProduct ⌈μ⌉₊ (Jc μ) μ) /
      (E₄ / (12 * Jc μ)) = coefficientSq μ E₄ * v := by
    have := (boundary_positive hμ hi).2
    rw [boundary_factor hμ, coefficientSq]
    field_simp
  rw [heq] at h
  apply h.congr'
  filter_upwards [hcub.eventually_const_lt hb, hd, hfp] with t ht hd' hfp'
  have hne : response (J t) (s t) - 1 ≠ 0 := by
    intro hz
    rw [hz, zero_div] at ht
    exact (lt_irrefl _) ht
  simp only [Pi.div_apply]
  have ha' := hfp'.1
  field_simp

/-- Passing from the squared order parameter to the exact asymptotic
equivalence uses positivity on the branch under consideration. -/
theorem sqrt_equivalence {B : ℝ} (hb : 0 < B) (ha : ∀ᶠ t in L, 0 < a t)
    (hd : ∀ᶠ t in L, 0 < d t) (h : Tendsto (fun t => a t ^ 2 / d t) L (𝓝 B)) :
    a ~[L] (fun t => Real.sqrt B * Real.sqrt (d t)) := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have hs : Tendsto (fun t => a t / Real.sqrt (d t)) L (𝓝 (Real.sqrt B)) := by
      apply h.sqrt.congr'
      filter_upwards [ha] with t ht
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht.le]
    have hp := Real.sqrt_pos.mpr hb
    have hlim := hs.div (tendsto_const_nhds (x := Real.sqrt B)) hp.ne'
    rw [div_self hp.ne'] at hlim
    apply hlim.congr'
    exact Eventually.of_forall (fun t => by simp only [Pi.div_apply]; ring)
  · filter_upwards [hd] with t ht
    exact (mul_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ht)).ne'

/-- A general positive normal scale. Both straight and curved approaches
are covered, with no regularity needed away from the limit. -/
theorem path_equivalence (hμ : 0 < μ) (hi : NotInteger μ) (he : 0 < E₄)
    (hc : CubicLaw m μ E₄)
    (hj : Tendsto J L (𝓝 (Jc μ))) (hs : Tendsto s L (𝓝 μ)) (ha : Tendsto a L (𝓝 0))
    (hd : ∀ᶠ t in L, 0 < d t) (hv : 0 < v)
    (hn : Tendsto (fun t => (J t - Jc (s t)) / d t) L (𝓝 v))
    (hsel : ∀ᶠ t in L, Selected m (J t) (s t) (a t)) :
    a ~[L] (fun t => Real.sqrt (coefficientSq μ E₄ * v) * Real.sqrt (d t)) := by
  have hp := (selected_branch hμ hs hd hv hn hsel).mono (fun _ h => h.1)
  exact sqrt_equivalence (mul_pos (coefficient_positive hμ hi he) hv) hp hd
    (square_limit hμ hi he hc hj hs ha hd hv hn hsel)

/-- Theorem 1(e), eq:ground-critical-equivalence with fixed μ. -/
theorem horizontal {α : ℝ → ℝ} (hμ : 0 < μ) (hi : NotInteger μ)
    (hc : CubicLaw m μ (fourthAt μ)) (ha : Tendsto α (𝓝[>] (Jc μ)) (𝓝 0))
    (hsel : ∀ᶠ J in 𝓝[>] (Jc μ), Selected m J μ (α J)) :
    α ~[𝓝[>] (Jc μ)] (fun J =>
      Real.sqrt (12 * (2 * (⌈μ⌉₊:ℝ) - μ) / ((1 + μ - Jc μ) * fourthAt μ)) *
      Real.sqrt (J - Jc μ)) := by
  have hj : Tendsto (fun J : ℝ => J) (𝓝[>] (Jc μ)) (𝓝 (Jc μ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun _ : ℝ => μ) (𝓝[>] (Jc μ)) (𝓝 μ) := tendsto_const_nhds
  have hd : ∀ᶠ J in 𝓝[>] (Jc μ), 0 < J - Jc μ := by
    filter_upwards [self_mem_nhdsWithin] with J hJ
    exact sub_pos.mpr hJ
  have hn : Tendsto (fun J => (J-Jc μ)/(J-Jc μ)) (𝓝[>] (Jc μ)) (𝓝 (1:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hd] with J ht
    exact (div_self ht.ne').symm
  simpa only [mul_one, coefficientSq] using
    path_equivalence hμ hi (fourthAt_positive hμ hi) hc hj hs ha hd zero_lt_one hn hsel

/-- At nonzero speed, approach from the side pointing into the superfluid region. -/
def toward (w : ℝ) : Filter ℝ := if 0 < w then 𝓝[>] 0 else 𝓝[<] 0

def speed (j u : ℝ → ℝ) : ℝ := deriv j 0 - deriv Jc (u 0) * deriv u 0

theorem signed_slope {g : ℝ → ℝ} {w : ℝ} (hg : HasDerivAt g w 0) (h0 : g 0 = 0)
    (hw : w ≠ 0) :
    Tendsto (fun t => g t / |t|) (toward w) (𝓝 |w|) := by
  have hs := hg.tendsto_slope_zero
  simp only [zero_add,h0,sub_zero,smul_eq_mul] at hs
  rcases hw.lt_or_gt with hw'|hw'
  · rw [toward, if_neg hw'.not_gt, abs_of_neg hw']
    apply (hs.neg.mono_left (nhdsLT_le_nhdsNE 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < 0 at ht
    rw [abs_of_neg ht]
    ring
  · rw [toward, if_pos hw', abs_of_pos hw']
    apply (hs.mono_left (nhdsGT_le_nhdsNE 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [abs_of_pos ht]
    ring

theorem abs_pos_toward (w : ℝ) : ∀ᶠ t in toward w, 0 < |t| := by
  unfold toward
  split
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact abs_pos.mpr (ne_of_gt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact abs_pos.mpr (ne_of_lt ht)

/-- Theorem 1(e) at a transverse crossing in either orientation.
Differentiability just at the crossing suffices. -/
theorem transverse {j u α : ℝ → ℝ} (hj : DifferentiableAt ℝ j 0)
    (hu : DifferentiableAt ℝ u 0) (h0 : j 0 = Jc (u 0))
    (hμ : 0 < u 0) (hi : NotInteger (u 0)) (hw : speed j u ≠ 0)
    (hc : CubicLaw m (u 0) (fourthAt (u 0)))
    (ha : Tendsto α (toward (speed j u)) (𝓝 0))
    (hsel : ∀ᶠ t in toward (speed j u), Selected m (j t) (u t) (α t)) :
    α ~[toward (speed j u)] (fun t =>
      Real.sqrt (coefficientSq (u 0) (fourthAt (u 0)) * |speed j u|) * Real.sqrt |t|) := by
  have derivGap : HasDerivAt (fun t => j t - Jc (u t)) (speed j u) 0 :=
    hj.hasDerivAt.sub ((critical_differentiable hμ hi).hasDerivAt.comp 0 hu.hasDerivAt)
  have hn := signed_slope derivGap (sub_eq_zero.mpr h0) hw
  have hL : toward (speed j u) ≤ 𝓝 0 := by
    unfold toward
    split <;> exact nhdsWithin_le_nhds
  have hj' := hj.continuousAt.tendsto.mono_left hL
  rw [h0] at hj'
  exact path_equivalence hμ hi (fourthAt_positive hμ hi) hc hj'
    (hu.continuousAt.tendsto.mono_left hL) ha
    (abs_pos_toward _) (abs_pos.mpr hw) hn hsel

end Gutzwiller.Critical
