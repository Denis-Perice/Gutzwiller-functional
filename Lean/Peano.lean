import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Identification of a fourth-order Peano coefficient

The centered fourth difference kills every polynomial of degree at most three.
Taylor's theorem on a neighborhood and uniqueness of the punctured limit
therefore identify the coefficient with the fourth iterated derivative.
-/

open Filter Topology

namespace Gutzwiller.Peano

theorem fourth {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 4 f 0)
    (h : Tendsto (fun r : ℝ => (f r - f 0) / r^4) (𝓝[≠] 0) (𝓝 (a / 24))) :
    iteratedDeriv 4 f 0 = a := by
  obtain ⟨s,hs,hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  let I := Metric.ball (0:ℝ) ε
  have hz : (0:ℝ) ∈ I := Metric.mem_ball_self hε
  have hI : I ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ hε
  have ht := Real.taylor_tendsto (n := 4) (convex_ball (0:ℝ) ε) hz (hfs.mono he)
  rw [nhdsWithin_eq_nhds.mpr hI] at ht
  let P := taylorWithinEval f 4 I 0
  let q := fun r : ℝ => (P r - f 0) / r^4
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 (a / 24)) := by
    have H := h.sub (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    rw [sub_zero] at H
    apply H.congr
    intro x
    simp only [q, P, I, sub_zero, ← sub_div, sub_sub_sub_cancel_left]
  have scale (c : ℝ) (hc : c ≠ 0) :
      Tendsto (fun r : ℝ => q (c*r)) (𝓝[≠] 0) (𝓝 (a / 24)) := by
    apply hq.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h0.const_mul c
    · filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact mul_ne_zero hc hx
  have H := (((scale 2 (by norm_num)).add (scale (-2) (by norm_num))).const_mul 16).sub
    ((hq.add (scale (-1) (by norm_num))).const_mul 4)
  rw [show 16*(a/24+a/24) - 4*(a/24+a/24) = a by ring] at H
  apply tendsto_nhds_unique _ H
  apply (tendsto_const_nhds (x := iteratedDeriv 4 f 0)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  have hd : iteratedDerivWithin 4 f I 0 = iteratedDeriv 4 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn hf hz
  simp only [q, P, taylorWithinEval_succ, taylor_within_zero_eval, hd, smul_eq_mul, sub_zero]
  norm_num [Nat.factorial]
  field_simp
  ring

end Gutzwiller.Peano
