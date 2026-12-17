import Theorem1E.Cubic

/-!
# The Jacobi branch on both sides of zero

Fix the coordinate at the simple atomic occupation to one. For negative
sources the number rotation by π changes the sign of the field and the
additional scalar sign keeps the central coordinate fixed.
-/

namespace Gutzwiller.SignedBranch
noncomputable section

open Filter Topology Quartic Phase Attainment Cubic Regularity Correlation

variable {n : ℕ} {J s r : ℝ}

private def parity (n : ℕ) (r : ℝ) (k : ℕ) :=
  if r < 0 then (-1 : ℝ) ^ (n + k) else 1

private theorem parity_sq (n : ℕ) (r : ℝ) (k : ℕ) : parity n r k ^ 2 = 1 := by
  unfold parity
  split
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  · norm_num

private theorem at_center (n : ℕ) (r : ℝ) : parity n r n = 1 := by
  unfold parity
  split
  · rw [← two_mul, pow_mul]
    norm_num
  · rfl

private def rotated (n : ℕ) (r : ℝ) (v : State) : H :=
  contract 0 (parity n r) (by
    intro k
    simp [parity, apply_ite abs]) (bare v)

private theorem rotated_apply (n : ℕ) (r : ℝ) (v : State) (k : ℕ) :
    rotated n r v k = parity n r k * amplitude v k := by
  rw [rotated, contract_apply, Nat.add_zero, bare_apply]

private theorem rotated_norm (n : ℕ) (r : ℝ) (v : State) : ‖rotated n r v‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  refine (Tensor.hasSum_dot _ _).unique ((amplitude_unit v).congr_fun ?_)
  intro k
  rw [rotated_apply, ← sq, mul_pow, parity_sq, one_mul]

/-- The signed branch in ℓ² with the nth amplitude fixed to one. -/
def vector (n : ℕ) (J s r : ℝ) : H :=
  if r = 0 then lp.single 2 n 1
  else ‖(branch J s |r|).ψ n‖⁻¹ • rotated n r (branch J s |r|)

theorem at_zero (n : ℕ) (J s : ℝ) : ⇑(vector n J s 0) = ket n := by
  funext k
  rw [vector, if_pos rfl, lp.single_apply, Pi.single_apply, ket]

private theorem apply_ne (hr : r ≠ 0) (k : ℕ) :
    vector n J s r k = parity n r k * centered n J s |r| k := by
  rw [vector, if_neg hr]
  change ‖(branch J s |r|).ψ n‖⁻¹ * rotated n r (branch J s |r|) k = _
  rw [rotated_apply, centered, amplitude, div_eq_mul_inv]
  ring

private theorem dist_sq (h : Local n J s) (hr : r ≠ 0) :
    ‖vector n J s r - vector n J s 0‖ ^ 2 = ‖(branch J s |r|).ψ n‖⁻¹ ^ 2 - 1 := by
  have hp := abs_pos.mpr hr
  have hc : 0 < ‖(branch J s |r|).ψ n‖ :=
    amplitude_positive h.1 hp (family h.1 s) (branch_minimum h.1 s |r| hp.le) n
  have he : vector n J s r n = 1 := by
    rw [apply_ne hr, at_center, one_mul, centered, div_self hc.ne']
  have hn : ‖vector n J s r‖ ^ 2 = ‖(branch J s |r|).ψ n‖⁻¹ ^ 2 := by
    rw [vector, if_neg hr, norm_smul, mul_pow, rotated_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hz : vector n J s 0 = lp.single 2 n 1 := by simp [vector]
  rw [norm_sub_sq_real, hn, hz, lp.inner_single_right, he, lp.norm_single (by norm_num)]
  norm_num
  ring

theorem continuous_zero (h : Cubic.Local n J s) : ContinuousAt (vector n J s) 0 := by
  have hd : ¬ Degenerate J s := by
    rintro ⟨k,hk⟩
    exact h.simple k hk
  have hb : Zero.Branch J s (response J s) (branch J s) :=
    fun t ht => ⟨branch_minimum h.1 s t ht.le, rfl⟩
  have ho := (Zero.limits h.1 hd (family h.1 s) hb).2
  rw [h.2.2.2] at ho
  have ha : Tendsto (fun r : ℝ => |r|) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [abs_zero, id_eq] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℝ)ᶜ)
          (tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ)))).abs
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact abs_pos.mpr ht
  have hc : Tendsto (fun r => ‖(branch J s |r|).ψ n‖) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_apply, Zero.outside, sub_sub_cancel, sub_zero, Real.sqrt_one,
      Real.sqrt_sq (norm_nonneg _)] using ((ho.comp ha).const_sub 1).sqrt
  have hq : Tendsto (fun r => ‖vector n J s r - vector n J s 0‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hh := ((hc.inv₀ one_ne_zero).pow 2).sub_const 1
    rw [inv_one, one_pow, sub_self] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (dist_sq h ht).symm
  rw [continuousAt_iff_punctured_nhds, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hq.sqrt

private theorem field_sign (hr : r ≠ 0) (k : ℕ) :
    r * field (vector n J s r) k =
      parity n r k * (|r| * field (centered n J s |r|) k) := by
  unfold field
  rw [apply_ne hr, apply_ne hr]
  by_cases hn : r < 0
  · simp only [parity, if_pos hn, abs_of_neg hn]
    cases k with
    | zero => simp [pow_succ]; ring
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.add_succ, pow_succ]
      ring
  · simp only [parity, if_neg hn, abs_of_nonneg (not_lt.mp hn), one_mul]

theorem equation (h : Cubic.Local n J s) (r : ℝ) :
    Cubic.solves n (Cubic.invGap n J s) r (vector n J s r) ∧
    Attainment.L J s r = Phase.V J s n + J*r^2 - J*r*Quartic.field (vector n J s r) n := by
  by_cases hr : r = 0
  · subst r
    simp [at_zero, solves, energy_zero h.1.le, h.2.2.2]
  have hp := abs_pos.mpr hr
  obtain ⟨hx,he⟩ := Cubic.jacobi h hp
  have hf (k : ℕ) := field_sign (n := n) (J := J) (s := s) hr k
  have hc := hf n
  rw [at_center, one_mul] at hc
  constructor
  · intro k
    have hk : parity n r k * ket n k = ket n k := by
      by_cases hkn : k = n
      · rw [hkn, at_center, one_mul]
      · simp [ket, hkn]
    have hv := hx k
    unfold F at hv ⊢
    rw [apply_ne hr k]
    linear_combination parity n r k * hv + hk - invGap n J s k * hf k +
      invGap n J s k * parity n r k * centered n J s |r| k * hc
  · have hJ := h.1
    have hs : Zero.shift J s |r| = J * |r| * field (centered n J s |r|) n := by
      rw [Cubic.step hx n, field_diagonal, zero_add]
      exact (div_eq_iff (by positivity : J * |r|^2 ≠ 0)).mp he |>.trans (by ring)
    rw [Zero.shift, h.2.2.2, energy_abs, sq_abs] at hs
    linear_combination -hs + J * hc

end
end Gutzwiller.SignedBranch
