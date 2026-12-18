import Theorem1ABCD.LinearProblem.Attainment
import Theorem1ABCD.LinearProblem.Euler
import Theorem1ABCD.LinearProblem.Envelope

/-! The two-level trial at an exact atomic tie. -/

open Filter Topology
namespace Gutzwiller
open State Phase Attainment Envelope

variable {J μ r : ℝ} {f : ℝ → ℝ}

theorem number_field (n : ℕ) : (number n).field = 0 := by
  refine (number n).summableField.hasSum.unique ?_
  apply hasSum_zero.congr_fun
  intro k
  by_cases he : k = n
  · subst k
    simp [number]
  · simp [number, he]

theorem diagonal_min (J μ : ℝ) (u : State) :
    V J μ (n₀ J μ) ≤ State.diagonal J μ u := by
  have hs := u.unit.mul_left (V J μ (n₀ J μ))
  rw [mul_one] at hs
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_right (atomic_min J μ i)
    (sq_nonneg _)) hs (u.summableDiagonal J μ).hasSum

theorem tied_trial (hj : 0 < J) (hd : Degenerate J μ) (hr : 0 ≤ r) :
    L J μ r ≤ V J μ (n₀ J μ) + J*r^2 - J*r*√((n₀ J μ:ℝ)+1) := by
  let k := n₀ J μ
  let u := number k
  have hn : HasSum (fun i => ‖Euler.bump u (k+1) 1 i‖ ^ 2)
      (1 + Euler.increment u (k+1) 1) := by
    simpa only [one_mul] using Euler.weighted (u := u) (k+1) 1 (fun _ => 1)
      (S := 1) (by simpa only [one_mul] using u.unit)
  have hm := (Euler.weighted (u := u) (k+1) 1 (fun i => (i:ℝ)^2) u.moment.hasSum).summable
  have hs := Euler.weighted (u := u) (k+1) 1 (V J μ) (u.summableDiagonal J μ).hasSum
  have hb := Euler.rayleigh (fun v => Attainment.lower (μ := μ) hj.le v _ hr)
    hn hm hs (Euler.perturbed_field u (k+1) 1)
  have hg : V J μ (k+1) = V J μ k := by
    have he : μ-J = (k:ℝ) := degenerate_iff.mp hd
    linarith [particle_gap J μ k]
  have hi : Euler.increment u (k+1) 1 = 1 := by simp [Euler.increment,u,number]
  have hu : Euler.upper u (k+1) 1 = 0 := by
    simp [Euler.upper,u,number,show k+1+1 ≠ k by omega]
  have hl : Euler.lower u (k+1) 1 = (√((k:ℝ)+1) : ℂ) := by
    simp [Euler.lower,u,number]
  have he : (∑' i, V J μ i * ‖u.ψ i‖^2) = V J μ k := diagonal_number k J μ
  rw [he,hg,hi,hu,hl,show u.field = 0 from number_field k,zero_add,zero_add,
    Complex.ofReal_re] at hb
  change L J μ r ≤ V J μ k + J*r^2 - J*r*√((k:ℝ)+1)
  linarith

theorem tied_limit (hj : 0 < J) (hd : Degenerate J μ) (h : Family J μ (L J μ) f) :
    Tendsto (fun r => f r / r) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro a
  let c := √((n₀ J μ:ℝ)+1)/2
  have hc : 0 < c := by unfold c; positivity
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), a * r < c := by
    have ht : Tendsto (fun r : ℝ => a * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
        (s := Set.Ioi (0:ℝ)))).const_mul a)
    exact ht.eventually (gt_mem_nhds hc)
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hs
  have hp : (0:ℝ) < r := hr
  obtain ⟨v,hv,hf⟩ := h.source r hp.le
  have hu := hv.le.trans (tied_trial hj hd hp.le)
  rw [linear,hf] at hu
  apply (le_div_iff₀ hp).mpr
  apply hs.le.trans
  apply le_of_mul_le_mul_left _ (show 0 < J*r by positivity)
  unfold c
  linarith only [hu,diagonal_min J μ v]

end Gutzwiller
