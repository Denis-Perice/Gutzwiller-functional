import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Occupation tails for the Gutzwiller minimizer

This file formalizes the occupation estimate in Theorem 1(c) of
`TEX/Content/1_Intro.tex`.  The theorem `occupation_decay` starts with
normalized nonnegative amplitudes, their moment and order-parameter series,
the coherent-state variational comparison and the Jacobi equation at
positive occupations. It proves the moment inequalities, the explicit
cutoff, the projection bound and the factorial estimate for every n.

For the projection step we sum the coordinate equations on a finite interval
and pass to infinity. A difference of neighbouring boundary terms keeps the
upper endpoint under control without dividing by the cutoff state's norm.
-/

namespace Gutzwiller.Tail

open Filter

/-- Occupation probability at or above n. -/
noncomputable def tail (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' r : ℕ, ψ (r+n) ^ 2

/-- The ceiling in eq:occupation-decay. -/
noncomputable def cutoff (J μ : ℝ) : ℕ :=
  ⌈4*μ + 2 + 4*J*Real.sqrt (1 + 4*μ)⌉₊

/-- The energy for first moment ρ, second moment q and real order parameter α. -/
noncomputable def energy (J μ α ρ q : ℝ) : ℝ :=
  q/2 - (μ - J + 1/2)*ρ - J*α^2

/-- Occupation data and the three convergent series for ρ, q and α. -/
structure Moments (ψ : ℕ → ℝ) (α ρ q : ℝ) : Prop where
  positive : ∀ i, 0 ≤ ψ i
  prob : HasSum (fun i : ℕ => ψ i ^ 2) 1
  first : HasSum (fun i : ℕ => (i : ℝ) * ψ i ^ 2) ρ
  second : HasSum (fun i : ℕ => (i : ℝ)^2 * ψ i ^ 2) q
  response : HasSum (fun i : ℕ => Real.sqrt ((i : ℝ)+1) * ψ i * ψ (i+1)) α

/-- The eigenvalue equation of the shifted linear Hamiltonian at occupation i+1. -/
def Jacobi (ψ : ℕ → ℝ) (J μ α E : ℝ) : Prop :=
  ∀ i : ℕ,
    (((i : ℝ)+1)^2/2 - (μ-J+1/2)*((i : ℝ)+1) + J*α^2 - E) * ψ (i+1) =
      J*α * (Real.sqrt ((i : ℝ)+1) * ψ i + Real.sqrt ((i : ℝ)+2) * ψ (i+2))

variable {ψ : ℕ → ℝ} {J μ α ρ q E : ℝ}

theorem tail_nonneg (ψ : ℕ → ℝ) (n : ℕ) : 0 ≤ tail ψ n :=
  tsum_nonneg fun _ => sq_nonneg _

theorem tail_step (h : Moments ψ α ρ q) (n : ℕ) :
    tail ψ n = ψ n^2 + tail ψ (n+1) := by
  have hs := (summable_nat_add_iff (f := fun i : ℕ => ψ i ^ 2) n).mpr h.prob.summable
  simpa only [tail, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 n] using
    hs.tsum_eq_zero_add

/-- The order parameter and the number variance are controlled by the
first two moments. The two estimates follow by summing explicit squares. -/
theorem moment_bounds (h : Moments ψ α ρ q) :
    0 ≤ α ∧ α^2 ≤ ρ ∧ ρ^2 ≤ q := by
  have ha := h.response.nonneg (fun i =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h.positive i)) (h.positive (i+1)))
  have shifted : HasSum (fun i : ℕ => ((i:ℝ)+1) * ψ (i+1)^2) ρ := by
    have hh := (hasSum_nat_add_iff (f := fun i : ℕ => (i:ℝ)*ψ i^2)
      (g := ρ) 1).mpr (by simpa using h.first)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have h₁ := ((shifted.sub (h.response.mul_left (2*α))).add
    (h.prob.mul_left (α^2))).nonneg (by
      intro i
      have hh := sq_nonneg (Real.sqrt ((i:ℝ)+1)*ψ (i+1) - α*ψ i)
      rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at hh
      linarith only [hh])
  have h₂ := ((h.second.sub (h.first.mul_left (2*ρ))).add
    (h.prob.mul_left (ρ^2))).nonneg (by
      intro i
      linarith only [sq_nonneg ((i:ℝ)*ψ i - ρ*ψ i)])
  exact ⟨ha, by linarith only [h₁], by linarith only [h₂]⟩

/-- The coherent trial bound gives the density and order-parameter bounds
used to choose the cutoff in eq:ground-tail-cutoff-bounds. -/
theorem coherent_comparison (h : Moments ψ α ρ q) (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (trial : energy J μ α ρ q ≤ -(μ^2)/2) :
    (ρ-μ)^2 ≤ ρ ∧ 2*α-1 ≤ Real.sqrt (1+4*μ) ∧ α ≤ Real.sqrt (1+4*μ) := by
  obtain ⟨ha, hρ, hq⟩ := moment_bounds h
  have hm : 0 ≤ ρ := (sq_nonneg α).trans hρ
  have tailρ : (ρ-μ)^2 ≤ ρ := by
    unfold energy at trial
    linarith only [trial, hq, mul_le_mul_of_nonneg_left hρ hJ]
  have hs : ρ-μ ≤ Real.sqrt ρ := by
    by_cases hpos : 0 ≤ ρ-μ
    · exact (Real.le_sqrt hpos hm).mpr tailρ
    · exact (le_of_not_ge hpos).trans (Real.sqrt_nonneg _)
  have discr : (2 * Real.sqrt ρ - 1)^2 ≤ 1 + 4*μ := by
    linarith only [hs, Real.sq_sqrt hm]
  have hrt : 2 * Real.sqrt ρ - 1 ≤ Real.sqrt (1+4*μ) := by
    by_cases hpos : 0 ≤ 2 * Real.sqrt ρ - 1
    · exact (Real.le_sqrt hpos (by positivity)).mpr discr
    · exact (le_of_not_ge hpos).trans (Real.sqrt_nonneg _)
  have hα : α ≤ Real.sqrt ρ := (Real.le_sqrt ha hm).mpr hρ
  have hr : 1 ≤ Real.sqrt (1+4*μ) := Real.one_le_sqrt.mpr (by linarith)
  exact ⟨tailρ, by linarith, by linarith⟩

theorem cutoff_bounds (h : Moments ψ α ρ q) (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (trial : energy J μ α ρ q ≤ -(μ^2)/2) :
    4*(μ-J+1/2+2*J*α) ≤ (cutoff J μ : ℝ) ∧
    16*J^2*α^2 ≤ (cutoff J μ : ℝ)^3 := by
  obtain ⟨_,hs,hr⟩ := coherent_comparison h hJ hμ trial
  have ha := (moment_bounds h).1
  have hc : 4*μ+2+4*J*Real.sqrt (1+4*μ) ≤ (cutoff J μ : ℝ) := Nat.le_ceil _
  have hc1 : 1 ≤ (cutoff J μ : ℝ) := by
    linarith [mul_nonneg hJ (Real.sqrt_nonneg (1+4*μ))]
  constructor
  · linarith only [hc, mul_le_mul_of_nonneg_left hs hJ]
  · have hh : 4*J*α ≤ (cutoff J μ : ℝ) := by
      linarith only [hc, hμ, mul_le_mul_of_nonneg_left hr hJ]
    have hs2 := pow_le_pow_left₀ (by positivity) hh 2
    have hs3 := mul_le_mul_of_nonneg_left hc1 (sq_nonneg (cutoff J μ : ℝ))
    linarith only [hs2, hs3]

/-- The diagonal energy controls the mass above n after paying the cost
of the two adjacent hopping terms. Here i+1 is a retained occupation. -/
private theorem diagonal_bound {n i : ℕ} (hni : n ≤ i)
    (bound : 4*(μ-J+1/2+2*J*α) ≤ (n:ℝ)) (hprod : 0 ≤ J*α) (hE : E ≤ J*α^2) :
    ((n:ℝ)+1)^2/4 ≤
      ((i:ℝ)+1)^2/2 - (μ-J+1/2)*((i:ℝ)+1) + J*α^2 - E - J*α*((i:ℝ)+2) := by
  have hn : (n:ℝ) ≤ (i:ℝ) := Nat.cast_le.mpr hni
  have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  have ht := mul_le_mul_of_nonneg_right (bound.trans hn) (show 0 ≤ (i:ℝ)+1 by positivity)
  have hs := pow_le_pow_left₀ (by positivity) (add_le_add_left hn 1) 2
  linarith only [hs, ht, hE, hi, mul_nonneg hprod hi]

/-- At the edge from i to i+1 subtract the number contribution used
to dominate the hopping term by a square. -/
private noncomputable def boundary (ψ : ℕ → ℝ) (J α : ℝ) (i : ℕ) : ℝ :=
  J*α * (Real.sqrt ((i:ℝ)+1)*ψ i*ψ (i+1) - ((i:ℝ)+1)*ψ (i+1)^2)

/-- The Jacobi equation and Young's inequality at one edge produce
a difference that telescopes over the occupations. -/
private theorem edge_difference {n i : ℕ} (hni : n ≤ i)
    (bound : 4*(μ-J+1/2+2*J*α) ≤ (n:ℝ)) (hprod : 0 ≤ J*α) (hE : E ≤ J*α^2)
    (eq : Jacobi ψ J μ α E) :
    ((n:ℝ)+1)^2/4 * ψ (i+1)^2 ≤ boundary ψ J α i - boundary ψ J α (i+1) := by
  have diag := mul_le_mul_of_nonneg_right (diagonal_bound hni bound hprod hE)
    (sq_nonneg (ψ (i+1)))
  have jac := congrArg (fun x : ℝ => x * ψ (i+1)) (eq i)
  have aux := sq_nonneg (ψ (i+1) - Real.sqrt ((i:ℝ)+2)*ψ (i+2))
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at aux
  have cost := mul_nonneg hprod aux
  unfold boundary
  rw [Nat.cast_succ, show (i:ℝ)+1+1 = (i:ℝ)+2 by ring]
  linarith only [diag, jac, cost]

/-- The cutoff projection estimate. The limit at infinity costs only
the first occupation moment. Neither strict positivity nor division by
a projected norm is needed. -/
theorem projection_bound {n : ℕ} (h : Moments ψ α ρ q)
    (bound : 4*(μ-J+1/2+2*J*α) ≤ (n:ℝ)) (hprod : 0 ≤ J*α) (hE : E ≤ J*α^2)
    (eq : Jacobi ψ J μ α E) :
    ((n:ℝ)+1)^2/4 * tail ψ (n+1) ≤
      J*α*Real.sqrt ((n:ℝ)+1)*ψ n*ψ (n+1) := by
  let c := ((n:ℝ)+1)^2/4
  let b := J*α*Real.sqrt ((n:ℝ)+1)*ψ n*ψ (n+1)
  have finiteBound (r : ℕ) :
      c * (∑ j ∈ Finset.range r, ψ (j+(n+1))^2)
        ≤ b + J*α * ((↑(r+(n+1)) : ℝ)*ψ (r+(n+1))^2) := by
    let B := fun j : ℕ => boundary ψ J α (j+n)
    calc
      _ ≤ ∑ j ∈ Finset.range r, (B j - B (j+1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        have step := edge_difference (i := j+n) (n := n) (by omega) bound hprod hE eq
        simpa only [B, c, Nat.add_assoc, Nat.add_comm 1 n] using step
      _ = B 0 - B r := Finset.sum_range_sub' B r
      _ ≤ _ := by
        have h₀ : B 0 ≤ b := by
          simp only [B, boundary, b, Nat.zero_add]
          have hc := mul_nonneg hprod (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
            (sq_nonneg (ψ (n+1))))
          linarith only [hc]
        have hr : -(J*α * ((↑(r+(n+1)) : ℝ)*ψ (r+(n+1))^2)) ≤ B r := by
          unfold B boundary
          rw [← Nat.add_assoc r n 1, Nat.cast_succ]
          have hc := mul_nonneg hprod (mul_nonneg (mul_nonneg
            (Real.sqrt_nonneg ((↑(r+n):ℝ)+1)) (h.positive (r+n))) (h.positive (r+n+1)))
          linarith only [hc]
        linarith only [h₀, hr]
  have hs := (summable_nat_add_iff (f := fun i : ℕ => ψ i ^ 2) (n+1)).mpr h.prob.summable
  have hleft := hs.hasSum.tendsto_sum_nat.const_mul c
  have shift := h.first.summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat (n+1))
  have hright := (tendsto_const_nhds (x := b)).add (shift.const_mul (J*α))
  have result := le_of_tendsto_of_tendsto' hleft hright finiteBound
  simpa only [tail, c, b, mul_zero, add_zero] using result

/-- Squaring the projection bound gives the power three of the occupation.
This also covers a vanishing tail without cancellation by zero. -/
private theorem square_projection {t p p' u v H : ℝ} (ht : 0 < t)
    (hu : u^2 ≤ p) (hv : v^2 ≤ p')
    (bound : t^2/4 * p' ≤ H*Real.sqrt t*u*v) :
    t^3*p' ≤ 16*H^2*p := by
  have hp := (sq_nonneg u).trans hu
  have hp' := (sq_nonneg v).trans hv
  rcases hp'.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]
    positivity
  have hs := pow_le_pow_left₀ (by positivity) bound 2
  have huv := mul_le_mul hu hv (sq_nonneg v) hp
  apply le_of_mul_le_mul_right _ (show 0 < t*p'/16 by positivity)
  calc
    _ = (t^2/4*p')^2 := by ring
    _ ≤ (H*Real.sqrt t*u*v)^2 := hs
    _ = H^2*t*(u^2*v^2) := by
      simp only [mul_pow, Real.sq_sqrt ht.le]
      ring
    _ ≤ H^2*t*(p*p') := mul_le_mul_of_nonneg_left huv (by positivity)
    _ = _ := by ring

/-- The one-step estimate eq:ground-tail-recurrence in product form. -/
theorem tail_recurrence (h : Moments ψ α ρ q) (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (trial : energy J μ α ρ q ≤ -(μ^2)/2)
    (eq : Jacobi ψ J μ α (energy J μ α ρ q)) (n : ℕ) :
    ((n:ℝ)+1)^3 * tail ψ (n+1) ≤ (cutoff J μ : ℝ)^3 * tail ψ n := by
  have hp := tail_nonneg ψ n
  by_cases small : n+1 ≤ cutoff J μ
  · have hs : (n:ℝ)+1 ≤ (cutoff J μ : ℝ) := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr small
    have mono : tail ψ (n+1) ≤ tail ψ n := by
      linarith only [tail_step h n, sq_nonneg (ψ n)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hs 3) mono
      (tail_nonneg _ _) (by positivity)
  · obtain ⟨hl, hc⟩ := cutoff_bounds h hJ hμ trial
    have large : (cutoff J μ : ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (by omega)
    have hprod := mul_nonneg hJ (moment_bounds h).1
    have hE : energy J μ α ρ q ≤ J*α^2 :=
      trial.trans (by linarith only [sq_nonneg μ, mul_nonneg hJ (sq_nonneg α)])
    have hb := projection_bound h (hl.trans large) hprod hE eq
    have atom (i : ℕ) : ψ i^2 ≤ tail ψ i := by
      linarith only [tail_step h i, tail_nonneg ψ (i+1)]
    calc
      _ ≤ 16*(J*α)^2 * tail ψ n :=
        square_projection (by positivity) (atom n) (atom (n+1)) hb
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) hp

/-- Induction from the normalized tail at zero. -/
theorem iterate {P : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (h₀ : P 0 = 1)
    (step : ∀ n : ℕ, ((n:ℝ)+1)^3 * P (n+1) ≤ C^3 * P n) (n : ℕ) :
    P n ≤ C^(3*n) / (n.factorial : ℝ)^3 := by
  have prod (i : ℕ) : P i * (i.factorial : ℝ)^3 ≤ C^(3*i) := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
      calc
        _ = (((i:ℝ)+1)^3 * P (i+1)) * (i.factorial:ℝ)^3 := by ring
        _ ≤ (C^3 * P i) * (i.factorial:ℝ)^3 :=
          mul_le_mul_of_nonneg_right (step i) (by positivity)
        _ = C^3 * (P i * (i.factorial:ℝ)^3) := by ring
        _ ≤ C^3 * C^(3*i) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [← pow_add, show 3 + 3*i = 3*(i+1) by omega]
  exact (le_div_iff₀ (by positivity)).mpr (prod n)

/-- The occupation-tail bound in Theorem 1(c), eq:occupation-decay.
The analytic inputs are satisfied by the nonnegative superfluid minimizer.
The estimate needs only nonnegative hopping and chemical potential once
the variational comparison and Jacobi equation are available. -/
theorem occupation_decay (h : Moments ψ α ρ q) (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (trial : energy J μ α ρ q ≤ -(μ^2)/2)
    (eq : Jacobi ψ J μ α (energy J μ α ρ q)) (n : ℕ) :
    (∑' r : ℕ, ψ (r+n)^2) ≤
      (⌈4*μ + 2 + 4*J*Real.sqrt (1 + 4*μ)⌉₊ : ℝ)^(3*n) / (n.factorial : ℝ)^3 := by
  have h₀ : tail ψ 0 = 1 := by simpa [tail] using h.prob.tsum_eq
  exact iterate (Nat.cast_nonneg _) h₀ (tail_recurrence h hJ hμ trial eq) n

end Gutzwiller.Tail
