import Theorem1ABCD.LinearProblem.Phase
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Topology Set ComplexConjugate

namespace Gutzwiller
open Phase
noncomputable section

/-!
## From the one-site linear problem to the nonlinear ground states

Use occupation coordinates on the normalized form domain. All sums below
converge on this domain. The assumptions used in the scalar reduction are
listed in `LinearData` in `Ground.lean`. No uniqueness hypothesis is imposed on
either of the minimization problems.
-/

structure State where
  ψ : ℕ → ℂ
  unit : HasSum (fun n => ‖ψ n‖ ^ 2) 1
  moment : Summable (fun n : ℕ => (n : ℝ)^2 * ‖ψ n‖ ^ 2)

namespace State

def field (u : State) : ℂ :=
  ∑' n : ℕ, conj (u.ψ n) * (Real.sqrt (n+1) : ℂ) * u.ψ (n+1)

def radius (u : State) := ‖field u‖

def diagonal (J μ : ℝ) (u : State) : ℝ :=
  ∑' n : ℕ, V J μ n * ‖u.ψ n‖ ^ 2

def energy (J μ : ℝ) (u : State) := diagonal J μ u - J * u.radius ^ 2

def linear (J μ : ℝ) (u : State) (r : ℝ) :=
  diagonal J μ u + J*r^2 - 2*J*r*u.field.re

def aligned (J μ : ℝ) (u : State) (r : ℝ) :=
  diagonal J μ u + J*r^2 - 2*J*r*u.radius

theorem firstMoment (u : State) : Summable (fun n : ℕ => (n : ℝ) * ‖u.ψ n‖ ^ 2) := by
  apply u.moment.of_nonneg_of_le (fun n => by positivity)
  intro n
  gcongr
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n

theorem summableDiagonal (J μ : ℝ) (u : State) :
    Summable (fun n => V J μ n * ‖u.ψ n‖ ^ 2) := by
  refine ((u.firstMoment.mul_left (J-μ-1/2)).add (u.moment.mul_left (1/2))).congr ?_
  intro n
  simp only [V]
  ring

theorem summableField (u : State) :
    Summable (fun n : ℕ => conj (u.ψ n) * (Real.sqrt (n+1) : ℂ) * u.ψ (n+1)) := by
  apply Summable.of_norm_bounded
    (u.unit.summable.add ((summable_nat_add_iff 1).mpr u.firstMoment))
  intro n
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Nat.cast_add,Nat.cast_one]
  have h := sq_nonneg (‖u.ψ n‖ - √(↑n+1) * ‖u.ψ (n+1)‖)
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at h
  nlinarith [sq_nonneg ‖u.ψ n‖, mul_nonneg (show (0:ℝ) ≤ ↑n+1 by positivity)
    (sq_nonneg ‖u.ψ (n+1)‖)]

/-- A number rotation by the unit complex number z. -/
def rotate (u : State) (z : ℂ) (hz : ‖z‖ = 1) : State where
  ψ n := z^n * u.ψ n
  unit := by simpa only [norm_mul,norm_pow,hz,one_pow,one_mul] using u.unit
  moment := by simpa only [norm_mul,norm_pow,hz,one_pow,one_mul] using u.moment

theorem rotated_field (u : State) {z : ℂ} (hz : ‖z‖ = 1) :
    (u.rotate z hz).field = z * u.field := by
  unfold field
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hn : conj (z ^ n) * z ^ n = 1 := by
    rw [Complex.conj_mul', norm_pow, hz, one_pow]
    simp
  simp only [rotate, map_mul, pow_succ]
  linear_combination (z * conj (u.ψ n) * (Real.sqrt (n+1) : ℂ) * u.ψ (n+1)) * hn

theorem align (u : State) (J μ : ℝ) :
    ∃ (z : ℂ) (hz : ‖z‖ = 1), ∀ r, linear J μ (u.rotate z hz) r = aligned J μ u r := by
  obtain ⟨z,hz,hf⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ z * u.field = (u.radius : ℂ) := by
    by_cases h : u.field = 0
    · exact ⟨1,norm_one,by simp [radius,h]⟩
    refine ⟨(u.radius : ℂ) / u.field, ?_, div_mul_cancel₀ _ h⟩
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,radius,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr h)
  refine ⟨z,hz,fun r => ?_⟩
  rw [linear, rotated_field u hz, hf, Complex.ofReal_re, aligned]
  simp only [diagonal, rotate, norm_mul, norm_pow, hz, one_pow, one_mul]

end State

namespace State

def number (k : ℕ) : State where
  ψ n := if n = k then 1 else 0
  unit := by
    have h : (fun n => ‖(if n = k then (1:ℂ) else 0)‖^2) =
        (fun n => if n = k then (1:ℝ) else 0) := by
      funext n
      by_cases he : n = k <;> simp [he]
    rw [h]
    exact hasSum_ite_eq k 1
  moment := by
    have h : (fun n : ℕ => (n:ℝ)^2 * ‖(if n = k then (1:ℂ) else 0)‖^2) =
        (fun n => if n = k then (k:ℝ)^2 else 0) := by
      funext n
      by_cases he : n = k <;> simp [he]
    rw [h]
    exact (hasSum_ite_eq k ((k:ℝ)^2)).summable

variable {J μ p e : ℝ} {u v : State}

theorem diagonal_number (k : ℕ) (J μ : ℝ) : diagonal J μ (number k) = V J μ k := by
  have h : (fun n => V J μ n * ‖(number k).ψ n‖ ^ 2) =
      fun n => if n = k then V J μ k else 0 := by
    funext n
    by_cases he : n = k <;> simp [number,he]
  rw [diagonal,h]
  exact (hasSum_ite_eq k (V J μ k)).tsum_eq

theorem atomic_support (hd : ¬ Degenerate J μ)
    (hle : diagonal J μ u ≤ V J μ (n₀ J μ)) :
    ∀ n, n ≠ n₀ J μ → u.ψ n = 0 := by
  let k := n₀ J μ
  have hs : HasSum (fun n => V J μ n * ‖u.ψ n‖^2 - V J μ k * ‖u.ψ n‖^2)
      (diagonal J μ u - V J μ k) := by
    simpa only [diagonal,mul_one] using
      (summableDiagonal J μ u).hasSum.sub (u.unit.mul_left (V J μ k))
  intro n hn
  have hb := hs.summable.le_tsum n (fun i _ =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (atomic_min J μ i) (sq_nonneg _)))
  rw [hs.tsum_eq,← sub_mul] at hb
  by_contra he
  have hpos := mul_pos
    (sub_pos.mpr (atomic_strict hn (fun h => hd h.1))) (pow_pos (norm_pos_iff.mpr he) 2)
  exact (not_lt_of_ge (hb.trans (sub_nonpos.mpr hle))) hpos

/-- Component form of the linear eigenvalue equation at a positive source.
The term with index n−1 vanishes when n = 0. -/
def Jacobi (J μ p e : ℝ) (u : State) : Prop :=
  ∀ n : ℕ, ((J * p * √(n + 1) : ℝ) : ℂ) * u.ψ (n + 1) =
    ((V J μ n + J * p^2 - e : ℝ) : ℂ) * u.ψ n -
    ((J * p * √(n:ℝ) : ℝ) : ℂ) * u.ψ (n - 1)

theorem propagate (hj : 0 < J) (hp : 0 < p) (hu : Jacobi J μ p e u)
    (hv : Jacobi J μ p e v) {z : ℂ} (h : u.ψ 0 = z * v.ψ 0) :
    ∀ n, u.ψ n = z * v.ψ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h
    | succ k =>
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
        (show J * p * √(k+1) ≠ 0 by positivity))
      rw [hu k, mul_left_comm _ z (v.ψ (k+1)), hv k, ih k (by omega),
        ih (k-1) (by omega)]
      ring

theorem first_ne_zero (hj : 0 < J) (hp : 0 < p) (hu : Jacobi J μ p e u) :
    u.ψ 0 ≠ 0 := by
  intro he
  have h := propagate hj hp hu hu (z := 0) (by simp [he])
  have hu' := u.unit.tsum_eq
  simp [show ∀ n, u.ψ n = 0 from fun n => by simpa using h n] at hu'

theorem phase_norm {z : ℂ} (h : ∀ n, u.ψ n = z * v.ψ n) : ‖z‖ = 1 := by
  have he : 1 = ‖z‖ ^ 2 * 1 := by
    apply HasSum.unique u.unit
    simpa only [h, norm_mul,mul_pow] using v.unit.mul_left (‖z‖ ^ 2)
  nlinarith [norm_nonneg z]

theorem simple (hj : 0 < J) (hp : 0 < p) (hu : Jacobi J μ p e u)
    (hv : Jacobi J μ p e v) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ n, u.ψ n = z * v.ψ n := by
  have h := propagate hj hp hu hv (div_mul_cancel₀ (u.ψ 0) (first_ne_zero hj hp hv)).symm
  exact ⟨_, phase_norm h,h⟩

end State
end
end Gutzwiller
