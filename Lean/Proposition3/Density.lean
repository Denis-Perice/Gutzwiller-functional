import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density limits for the clean Gutzwiller functional

Proposition 3(d). The trial comparison bounds the kinetic defect and
occupation spread for every fixed window width. First let μ → ∞, then
let the width grow. The resulting moments determine all three scalar
limits and force each fixed occupation to vanish. High.lean constructs
the trial and proves weak convergence. Low.lean treats Proposition 3(c).
-/

noncomputable section
open Filter Topology
namespace Gutzwiller.Density

/-- The parameter tends to zero from the positive side. -/
abbrev low : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)

/-- Squeezing a square controls the function itself, without any sign hypothesis. -/
theorem tendsto_zero_of_square_bound {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hbound : ∀ᶠ x in l, (f x)^2 ≤ g x) (hg : Tendsto g l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have hs : Tendsto (fun x => (f x)^2) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun x => sq_nonneg (f x))) hbound hg
  apply (tendsto_zero_iff_abs_tendsto_zero f).mpr
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.sqrt

/-- The trial upper bound after replacing ⌊μ+1⌋ by μ+1 and regrouping. -/
def trialBound (J : ℝ) (k : ℕ) (μ : ℝ) : ℝ :=
  2*J/(2*(k : ℝ)+1) +
    (J*(k : ℝ)+J/(2*(k : ℝ)+1)+((k : ℝ)+1/2)^2/2)/(μ+1/2)

theorem trialBound_paper (J μ : ℝ) (k : ℕ) (hμ : 0 < μ+1/2) :
    trialBound J k μ =
      J/(μ+1/2)*((k : ℝ)+2*(μ+1)/(2*(k : ℝ)+1)) +
        ((k : ℝ)+1/2)^2/(2*μ+1) := by
  have hk : (2*(k : ℝ)+1) ≠ 0 := by positivity
  have h2 : (2*μ+1) ≠ 0 := by linarith
  unfold trialBound
  field_simp [hk, ne_of_gt hμ, h2]
  ring

/-- Reciprocal decay at infinity, including any fixed shift. -/
theorem shifted_inverse_limit (c : ℝ) :
    Tendsto (fun μ : ℝ => 1/(μ+c)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun μ : ℝ => μ+c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [one_div] using hshift.inv_tendsto_atTop

/-- For each fixed trial width the only surviving upper-bound term is 2J/(2k+1). -/
theorem trialBound_limit (J : ℝ) (k : ℕ) :
    Tendsto (trialBound J k) atTop (𝓝 (2*J/(2*(k : ℝ)+1))) := by
  have h := (shifted_inverse_limit (1/2)).const_mul
    (J*(k : ℝ)+J/(2*(k : ℝ)+1)+((k : ℝ)+1/2)^2/2)
  unfold trialBound
  simpa [div_eq_mul_inv] using h.const_add (2*J/(2*(k : ℝ)+1))

/-- First let μ tend to infinity with k fixed, then let k grow. -/
theorem high_comparison_limit (J : ℝ) (z : ℝ → ℝ) (hJ : 0 < J)
    (hz : ∀ᶠ μ in atTop, 0 ≤ z μ)
    (htrial : ∀ k : ℕ, ∀ᶠ μ in atTop, z μ ≤ trialBound J k μ) :
    Tendsto z atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact hz.mono fun _ h => ha.trans_le h
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_gt (2*J/b)
    have hkb : 2*J/(2*(k : ℝ)+1) < b := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have hm := (div_lt_iff₀ hb).mp hk
      have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [mul_nonneg (le_of_lt hb) hn]
    have hB := (tendsto_order.1 (trialBound_limit J k)).2 b hkb
    filter_upwards [htrial k, hB] with μ ht hμ
    exact ht.trans_lt hμ

/-- Moment inequalities for the large-density comparison, with V = ⟨(N−μ−1/2)²⟩. -/
structure HighEstimates (μ ρ α V : ℝ) : Prop where
  alpha_nonneg : 0 ≤ α
  defect_nonneg : 0 ≤ ρ-α^2
  variance_nonneg : 0 ≤ V
  mean_square_bound : (ρ-μ-1/2)^2 ≤ V

/-- In Proposition 3(d) the trial bounds imply the two vanishing nonnegative terms,
then the density, order-parameter and condensate-fraction asymptotics. -/
theorem high_density_limits (J : ℝ) (rho alpha variance : ℝ → ℝ) (hJ : 0 < J)
    (h : ∀ᶠ μ in atTop, HighEstimates μ (rho μ) (alpha μ) (variance μ))
    (htrial : ∀ k : ℕ, ∀ᶠ μ in atTop,
      J*(rho μ-(alpha μ)^2)/(μ+1/2) + variance μ/(2*(μ+1/2)) ≤ trialBound J k μ) :
    Tendsto (fun μ => (rho μ-(alpha μ)^2)/(μ+1/2)) atTop (𝓝 0) ∧
    Tendsto (fun μ => variance μ/(2*(μ+1/2))) atTop (𝓝 0) ∧
    Tendsto (fun μ => rho μ/μ) atTop (𝓝 1) ∧
    Tendsto (fun μ => alpha μ/Real.sqrt μ) atTop (𝓝 1) ∧
    Tendsto (fun μ => (alpha μ)^2/rho μ) atTop (𝓝 1) := by
  have hpos : ∀ᶠ μ : ℝ in atTop, 0 < μ := eventually_gt_atTop 0
  let z := fun μ => J*(rho μ-(alpha μ)^2)/(μ+1/2) + variance μ/(2*(μ+1/2))
  have hdef : ∀ᶠ μ in atTop, 0 ≤ J*(rho μ-(alpha μ)^2)/(μ+1/2) := by
    filter_upwards [h, hpos] with μ hx hp
    exact div_nonneg (mul_nonneg hJ.le hx.defect_nonneg) (by positivity)
  have hvar : ∀ᶠ μ in atTop, 0 ≤ variance μ/(2*(μ+1/2)) := by
    filter_upwards [h, hpos] with μ hx hp
    exact div_nonneg hx.variance_nonneg (by positivity)
  have hz : Tendsto z atTop (𝓝 0) :=
    high_comparison_limit J z hJ ((hdef.and hvar).mono fun _ e => add_nonneg e.1 e.2) htrial
  have hdw : Tendsto (fun μ => J*(rho μ-(alpha μ)^2)/(μ+1/2)) atTop (𝓝 0) :=
    squeeze_zero' hdef (hvar.mono fun _ h' => le_add_of_nonneg_right h') hz
  have hd : Tendsto (fun μ => (rho μ-(alpha μ)^2)/(μ+1/2)) atTop (𝓝 0) := by
    have ht := hdw.div_const J
    rw [zero_div] at ht
    apply ht.congr' (Eventually.of_forall ?_)
    intro μ
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hJ.ne']
  have hV : Tendsto (fun μ => variance μ/(2*(μ+1/2))) atTop (𝓝 0) := by
    simpa [z] using hz.sub hdw
  -- For μ ≥ 2 the square of the relative density error is bounded by the
  -- same normalized spread, since (μ + 1/2)^2 ≥ 2(μ + 1/2).
  have hrshift : Tendsto (fun μ => rho μ/(μ+1/2)) atTop (𝓝 1) := by
    have he : Tendsto (fun μ => rho μ/(μ+1/2)-1) atTop (𝓝 0) := by
      apply tendsto_zero_of_square_bound _ hV
      filter_upwards [h, eventually_ge_atTop (2:ℝ)] with μ hx hp
      have ht : 0 < μ+1/2 := by linarith
      have hid : (rho μ/(μ+1/2)-1)^2*(μ+1/2)^2 = (rho μ-μ-1/2)^2 := by
        field_simp
        ring
      apply (le_div_iff₀ (by positivity : 0 < 2*(μ+1/2))).mpr
      exact (mul_le_mul_of_nonneg_left (show 2*(μ+1/2) ≤ (μ+1/2)^2 by nlinarith)
        (sq_nonneg _)).trans (hid.le.trans hx.mean_square_bound)
    simpa using he.add_const 1
  -- Replace μ+1/2 by μ in the denominators of both equivalent quantities.
  have hshift : Tendsto (fun μ : ℝ => (μ+1/2)/μ) atTop (𝓝 1) := by
    have ht := ((tendsto_const_nhds (x := (1:ℝ)/2)).div_atTop
      (show Tendsto (fun μ : ℝ => μ) atTop atTop from tendsto_id)).const_add 1
    rw [add_zero] at ht
    exact ht.congr' (hpos.mono fun μ hp => by simp only [add_div, div_self hp.ne'])
  have scale (f : ℝ → ℝ) (hf : Tendsto (fun μ => f μ/(μ+1/2)) atTop (𝓝 1)) :
      Tendsto (fun μ => f μ/μ) atTop (𝓝 1) := by
    have ht := hf.mul hshift
    rw [one_mul] at ht
    exact ht.congr' (hpos.mono fun μ hp =>
      div_mul_div_cancel₀ (by positivity : μ + 1/2 ≠ 0))
  have hr := scale rho hrshift
  have ha2 := scale (fun μ => (alpha μ)^2) (by
    simpa only [← sub_div, sub_sub_cancel, sub_zero] using hrshift.sub hd)
  have ha : Tendsto (fun μ => alpha μ/Real.sqrt μ) atTop (𝓝 1) := by
    have ht := ha2.sqrt
    rw [Real.sqrt_one] at ht
    apply ht.congr'
    filter_upwards [h] with μ hx
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx.alpha_nonneg]
  have hf : Tendsto (fun μ => (alpha μ)^2/rho μ) atTop (𝓝 1) := by
    have ht := ha2.div hr one_ne_zero
    rw [div_one] at ht
    exact ht.congr' (hpos.mono fun μ hp => div_div_div_cancel_right₀ hp.ne' _ _)
  exact ⟨hd, hV, hr, ha, hf⟩

/-- Removing the floor in the manuscript's trial inequality only increases its right side. -/
theorem floor_free_trial_bound (J μ r : ℝ) (k : ℕ) (hJ : 0 ≤ J)
    (hμ : 0 < μ+1/2) (hr : r ≤ μ+1) :
    J/(μ+1/2)*((k : ℝ)+2*r/(2*(k : ℝ)+1)) + ((k : ℝ)+1/2)^2/(2*μ+1)
      ≤ trialBound J k μ := by
  rw [trialBound_paper J μ k hμ]
  have hden : 0 < 2*(k : ℝ)+1 := by positivity
  have hquot := (div_le_div_iff_of_pos_right hden).mpr (show 2*r ≤ 2*(μ+1) by linarith)
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hquot (k : ℝ))
    (div_nonneg hJ (le_of_lt hμ))
  linarith

/-- The moment comparison forces every fixed occupation amplitude to vanish.
High.weak_of_coordinates uses this estimate to obtain weak convergence. -/
theorem fixed_occupation_limit (variance amplitude : ℝ → ℝ) (n : ℕ)
    (hV : Tendsto (fun μ => variance μ/(2*(μ+1/2))) atTop (𝓝 0))
    (hbound : ∀ᶠ μ in atTop, (μ+1/2-(n : ℝ))^2*(amplitude μ)^2 ≤ variance μ) :
    Tendsto amplitude atTop (𝓝 0) := by
  apply tendsto_zero_of_square_bound _ hV
  filter_upwards [hbound, eventually_ge_atTop (2*(n:ℝ)+2)] with μ hb hp
  have hn := Nat.cast_nonneg (α := ℝ) n
  apply (le_div_iff₀ (by linarith : 0 < 2*(μ+1/2))).mpr
  rw [mul_comm]
  have h : 2*(μ+1/2) ≤ (μ+1/2-(n:ℝ))^2 := by
    nlinarith only [hp, sq_nonneg (μ+1/2-(n:ℝ)-2)]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hb

end Gutzwiller.Density
