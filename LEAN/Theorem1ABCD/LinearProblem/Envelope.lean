import Theorem1ABCD.LinearProblem.Occupation
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set Topology
namespace Gutzwiller.Envelope
open State

variable {J μ : ℝ} {L f : ℝ → ℝ}

/-- The values at 0 may be chosen using any one of the linear minimizers.
Even at a tie the proof never needs continuity of this choice at 0. -/
structure Family (J μ : ℝ) (L f : ℝ → ℝ) : Prop where
  lower : ∀ u r, 0 ≤ r → L r ≤ linear J μ u r
  source : ∀ r, 0 ≤ r → ∃ u, linear J μ u r = L r ∧ u.field.re = f r

namespace Family

theorem upper (h : Family J μ L f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    L y - L x ≤ (y-x) * (J*(y+x)-2*J*f x) := by
  obtain ⟨u,hu,hf⟩ := h.source x hx
  have he := h.lower u y hy
  rw [← hu]
  simp only [linear,hf] at he ⊢
  linarith

theorem lower_estimate (h : Family J μ L f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (y-x) * (J*(y+x)-2*J*f y) ≤ L y - L x := by
  linarith only [h.upper hy hx]

theorem monotone (h : Family J μ L f) (hJ : 0 < J) : MonotoneOn f (Ici 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he | hlt
  · rw [he]
  by_contra! hgt
  linarith only [h.upper hx hy,h.lower_estimate hx hy,
    mul_pos (mul_pos hJ (sub_pos.mpr hlt)) (sub_pos.mpr hgt)]

theorem continuous (h : Family J μ L f) (hJ : 0 < J) : ContinuousOn L (Ici 0) := by
  intro x hx
  let B (a y : ℝ) := L x + (y-x) * (J*(y+x)-2*J*a)
  have ht (a : ℝ) : Tendsto (B a) (𝓝[Ici 0] x) (𝓝 (L x)) := by
    have hc : Continuous (B a) := by unfold B; fun_prop
    simpa [B] using (hc.continuousWithinAt (x := x) (s := Ici 0)).tendsto
  have he : ∀ᶠ y in 𝓝[Ici 0] x, y ∈ Ici (0:ℝ) ∧ y < x+1 :=
    by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show x < x+1 by linarith))] with y hy hy'
      exact ⟨hy,hy'⟩
  have hb : ∀ᶠ y in 𝓝[Ici 0] x,
      min (B (f 0) y) (B (f (x+1)) y) ≤ L y := by
    filter_upwards [he] with y hy
    have hz : (0:ℝ) ≤ x := hx
    have h1 := h.lower_estimate hx hy.1
    rcases le_total x y with hxy | hyx
    · apply min_le_of_right_le
      have hm := h.monotone hJ hy.1 (mem_Ici.mpr (by linarith : 0 ≤ x+1)) hy.2.le
      unfold B
      linarith only [h1,mul_nonneg (mul_nonneg hJ.le (sub_nonneg.mpr hxy)) (sub_nonneg.mpr hm)]
    apply min_le_of_left_le
    have hm := h.monotone hJ (mem_Ici.mpr (le_refl 0)) hy.1 hy.1
    unfold B
    linarith only [h1,mul_nonneg (mul_nonneg hJ.le (sub_nonneg.mpr hyx)) (sub_nonneg.mpr hm)]
  have ht' := (ht (f 0)).min (ht (f (x+1)))
  rw [min_self] at ht'
  apply ht'.squeeze' (ht (f x)) hb
  filter_upwards [he] with y hy
  unfold B
  linarith only [h.upper hx hy.1]

/-- Hellmann–Feynman by two Rayleigh comparisons, with no derivative
of the eigenvector and no differentiation of infinite series. -/
theorem derivative (h : Family J μ L f) {x : ℝ} (hx : 0 < x)
    (hc : ContinuousAt (fun y => f y / y) x) :
    HasDerivAt L (2*J*(x-f x)) x := by
  have cf : ContinuousAt f x := by
    refine (hc.mul continuousAt_id).congr ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact div_mul_cancel₀ _ (ne_of_gt hy)
  let A (y : ℝ) := J*(y+x)-2*J*f x
  let B (y : ℝ) := J*(y+x)-2*J*f y
  have ca : ContinuousAt A x := by unfold A; fun_prop
  have cb : ContinuousAt B x := by unfold B; fun_prop
  have he : A x = 2*J*(x-f x) := by unfold A; ring
  have he' : B x = 2*J*(x-f x) := he
  have c1 := (ca.min cb).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have c2 := (ca.max cb).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  rw [he,he',min_self] at c1
  rw [he,he',max_self] at c2
  have hh : ∀ᶠ y in 𝓝[≠] x, min (A y) (B y) ≤ slope L x y ∧
      slope L x y ≤ max (A y) (B y) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y hy hy'
    have hne : y ≠ x := hy
    have hU := h.upper hx.le (le_of_lt hy')
    have hD := h.lower_estimate hx.le (le_of_lt hy')
    rw [slope_def_field]
    rcases hne.lt_or_gt with hlt | hgt
    · refine ⟨min_le_of_left_le ?_,le_max_of_le_right ?_⟩
      · rw [le_div_iff_of_neg (sub_neg.mpr hlt),mul_comm]
        exact hU
      · rw [div_le_iff_of_neg (sub_neg.mpr hlt),mul_comm]
        exact hD
    refine ⟨min_le_of_right_le ?_,le_max_of_le_left ?_⟩
    · rw [le_div_iff₀ (sub_pos.mpr hgt),mul_comm]
      exact hD
    · rw [div_le_iff₀ (sub_pos.mpr hgt),mul_comm]
      exact hU
  rw [hasDerivAt_iff_tendsto_slope]
  exact c1.squeeze' c2 (hh.mono fun _ h' => h'.1) (hh.mono fun _ h' => h'.2)

end Family
end Gutzwiller.Envelope
