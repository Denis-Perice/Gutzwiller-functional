import Theorem1ABCD.Representative

namespace Gutzwiller
open State Phase Attainment

/-- At every source where the paper defines the linear ground state,
the modulus of the chosen branch is its unique nonnegative representative.
Its full complex annihilation expectation is the real response used in
the iteration. At a tie and zero source only the right limit is prescribed. -/
theorem linear_response {J μ r : ℝ} (hj : 0 < J)
    (hr : 0 < r ∨ r = 0 ∧ ¬ Degenerate J μ) :
    let u := (branch J μ r).modulus
    Nonnegative u ∧ linear J μ u r = L J μ r ∧
    (∀ v, Nonnegative v → linear J μ v r = L J μ r → v = u) ∧
    u.field = (Convexity.m J μ r : ℂ) := by
  have hb := branch_minimum hj μ r (hr.elim (·.le) (fun h => h.1.ge))
  have hm : linear J μ (branch J μ r).modulus r = L J μ r := by
    rcases hr with hp | ⟨rfl, _⟩
    · exact Regularity.modulus_minimizer hj hp (family hj μ) hb
    · simpa [linear, diagonal, modulus] using hb
  refine ⟨modulus_nonneg _, hm, ?_⟩
  rcases hr with hp | ⟨rfl, hd⟩
  · constructor
    · intro v hn hv
      apply nonnegative_eq hn (modulus_nonneg _)
      exact congrFun (Regularity.amplitude_unique hj hp (family hj μ) hv hm)
    · rw [Convexity.m_positive_source J μ hp]
      refine Complex.ext (Regularity.modulus_field hj hp (family hj μ) hb) ?_
      rw [field, Complex.im_tsum (branch J μ r).modulus.summableField]
      simp [modulus]
  · have H (v : State) (hn : Nonnegative v) (hv : linear J μ v 0 = L J μ 0) :
        v = number (n₀ J μ) := by
      have h := hv.le.trans (Attainment.lower hj.le (number (n₀ J μ)) _ le_rfl)
      have hs := atomic_support (u := v) hd (by simpa [linear, diagonal_number] using h)
      have he (n : ℕ) : v.ψ n = v.ψ (n₀ J μ) * (number (n₀ J μ)).ψ n := by
        by_cases e : n = n₀ J μ
        · simp [e, number]
        · simp [e, number, hs n e]
      exact number_rep hn _ (phase_norm he) he
    rw [H _ (modulus_nonneg _) hm, number_field, Convexity.m_zero_simple hd, Complex.ofReal_zero]
    exact ⟨H, rfl⟩

end Gutzwiller
