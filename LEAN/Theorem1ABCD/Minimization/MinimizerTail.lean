import Theorem1ABCD.Minimization.Ground
import Theorem1ABCD.LinearProblem.Tail
import Theorem1ABCD.LinearProblem.Attainment

/-!
The energy and moments of a complex minimizer can be computed with the
moduli of its occupation coefficients. This reduction works even when
the order parameter is zero. Only the Jacobi estimate uses positivity.
-/

open Filter Topology
namespace Gutzwiller
open State Phase Coercivity LinearData
noncomputable section

namespace LinearData

abbrev second (u : State) := Attainment.q u

theorem scalar_energy (J μ : ℝ) (u : State) :
    Tail.energy J μ u.radius (density u) (second u) = energy J μ u := by
  rw [energy, Attainment.diagonal_eq, Tail.energy]
  change second u/2 - (μ-J+1/2)*density u - J*u.radius^2 =
    second u/2 + (J-μ-1/2)*density u - J*u.radius^2
  ring

end LinearData

theorem modulus_moments {J μ : ℝ} (hJ : 0 < J) {u : State}
    (hu : Minimizes J μ u) :
    Tail.Moments (fun n => ‖u.ψ n‖) u.radius (density u) (second u) := by
  refine ⟨fun _ => norm_nonneg _,u.unit,u.firstMoment.hasSum,u.moment.hasSum,?_⟩
  have he : u.modulus.field.re = u.radius := by
    refine le_antisymm ?_ u.radius_le
    have hc := hu u.modulus
    have hm : diagonal J μ u.modulus = diagonal J μ u := by
      simp only [diagonal,modulus,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    rw [energy,energy,hm] at hc
    have hl := Complex.re_le_norm u.modulus.field
    apply hl.trans
    have ha := le_of_mul_le_mul_left (show J*u.modulus.radius^2 ≤ J*u.radius^2
      by linarith only [hc]) hJ
    exact le_of_sq_le_sq ha (norm_nonneg _)
  have hsum := Complex.hasSum_re u.modulus.summableField.hasSum
  rw [← he]
  apply hsum.congr_fun
  intro n
  simp only [modulus,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

namespace LinearData
variable {J μ p : ℝ} {L f : ℝ → ℝ} {u : State}

theorem positive_rows (h : LinearData J μ L f) (hJ : 0 < J) (hu : Minimizes J μ u)
    (hp : Selected f p) (hpos : 0 < p) :
    Tail.Jacobi (fun n => ‖u.ψ n‖) J μ u.radius
      (Tail.energy J μ u.radius (density u) (second u)) := by
  obtain ⟨ha,hb⟩ := ((h.scalar hJ hp).2.2 _).mp hu
  rw [(h.reduction hJ).square _ _ hp.nonneg,ha,sub_self] at hb
  have he : energy J μ u = L p := by simpa using hb
  rw [scalar_energy,he,ha]
  intro i
  have hi := congrArg Complex.re (h.component _ _ hpos (h.modulus_ground hJ hp hu) (i+1))
  simp only [modulus,Nat.add_sub_cancel,← Complex.ofReal_mul,Complex.sub_re,
    Complex.ofReal_re,V,Nat.cast_succ] at hi
  rw [show (i:ℝ)+2 = ↑i+1+1 by ring]
  linarith only [hi]

/-- The probability at or above n is controlled for every complex minimizer.
The orbital phase need not be fixed. -/
theorem factorial_bound (h : LinearData J μ L f) (hJ : 0 < J)
    (hs : 0 < μ ∧ Jc μ < J) (hu : Minimizes J μ u)
    (trial : ∃ v, energy J μ v = -(μ^2)/2) (n : ℕ) :
    (∑' r : ℕ, ‖u.ψ (r+n)‖^2) ≤
      (⌈4*μ + 2 + 4*J*Real.sqrt (1 + 4*μ)⌉₊ : ℝ)^(3*n) / (n.factorial : ℝ)^3 := by
  obtain ⟨p,hp,-⟩ := (h.response hJ).select
  have hpos := (h.selected_phase hJ hp).mpr hs
  obtain ⟨v,hv⟩ := trial
  apply Tail.occupation_decay (modulus_moments hJ hu) hJ.le hs.1.le _
    (h.positive_rows hJ hu hp hpos)
  rw [scalar_energy]
  exact (hu v).trans_eq hv

end LinearData
end
end Gutzwiller
