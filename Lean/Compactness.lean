import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness in occupation coordinates

This file proves the k = 1 compactness conclusions used in the phase limits of
Section 3 (lem:compactness, prop:superfluid-ground-limits). The inputs are a
sequence of normalized complex states and a uniform bound on the second
occupation moment. We use infinite series on ℕ throughout.

Theorem 'compactness' gives a common subsequence converging in the squared
ℓ² distance, in the squared distance after applying the annihilation operator,
in the mean occupation and in the complex annihilation amplitude. The limit
has the same bounds. The second moment is lower semicontinuous; it need not
converge. No spectral equation or factorial bound is required.
-/

open Filter Finset Topology
open scoped ComplexConjugate

namespace Gutzwiller.Compactness
noncomputable section

/-- All the sums are over the entire occupation basis. -/
def mass (u : ℕ → ℂ) (n : ℕ) : ℝ := ‖u n‖ ^ 2
def first (u : ℕ → ℂ) (n : ℕ) : ℝ := n * mass u n
def second (u : ℕ → ℂ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * mass u n
def bond (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt ((n : ℝ) + 1) : ℂ) * conj (u n) * u (n+1)
def rho (u : ℕ → ℂ) : ℝ := ∑' n, first u n
def alpha (u : ℕ → ℂ) : ℂ := ∑' n, bond u n

structure State (C : ℝ) (u : ℕ → ℂ) : Prop where
  normalized : HasSum (mass u) 1
  finite : Summable (second u)
  bound : ∑' n, second u n ≤ C

section Series
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Every finite partial sum of the weighted norms is at most B. -/
def Control (B : ℝ) (f : ℕ → E) : Prop :=
  ∀ s : Finset ℕ, ∑ i ∈ s, ((i : ℝ) + 1) * ‖f i‖ ≤ B

variable {B : ℝ} {f : ℕ → E}

theorem Control.summable (h : Control B f) : Summable f := by
  apply Summable.of_norm_bounded (g := fun n => ‖f n‖) _ (fun _ => le_rfl)
  apply summable_of_sum_le (fun i => norm_nonneg _) (c := B)
  intro s
  refine le_trans (sum_le_sum ?_) (h s)
  intro i _
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

omit [CompleteSpace E] in
theorem Control.limit {x : ℕ → ℕ → E}
    (h : ∀ j, Control B (x j)) (ht : ∀ i, Tendsto (fun j => x j i) atTop (𝓝 (f i))) :
    Control B f := by
  intro s
  exact le_of_tendsto' (tendsto_finset_sum s (fun i _ => (ht i).norm.const_mul ((i : ℝ) + 1)))
    (fun j => h j s)

/-- The uniform tail estimate used before passing to the coordinate limit. -/
theorem Control.tail (h : Control B f) (N : ℕ) :
    ((N : ℝ) + 1) * ‖(∑' i, f i) - ∑ i ∈ range N, f i‖ ≤ B := by
  refine le_of_tendsto
    (((h.summable.hasSum.tendsto_sum_nat.sub tendsto_const_nhds).norm).const_mul _) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [sum_range_sub_sum_range hm]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum ?_) (h _)
  intro i hi
  have hn : N ≤ i := (Finset.mem_filter.mp hi).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hn 1) (norm_nonneg _)

/-- Uniformly controlled series commute with coordinatewise limits. -/
theorem tendsto_series {x : ℕ → ℕ → E}
    (h : ∀ j, Control B (x j)) (ht : ∀ i, Tendsto (fun j => x j i) atTop (𝓝 (f i))) :
    Tendsto (fun j => ∑' i, x j i) atTop (𝓝 (∑' i, f i)) := by
  have hf := Control.limit h ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * B / ε)
  have cut : ∀ g : ℕ → E, Control B g →
      dist (∑' i, g i) (∑ i ∈ range N, g i) < ε / 3 := by
    intro g hg
    rw [dist_eq_norm]
    have hn := (div_lt_iff₀ hε).mp hN
    by_contra! hbig
    have := mul_le_mul_of_nonneg_left hbig (show 0 ≤ (N : ℝ) + 1 by positivity)
    linarith [hg.tail N]
  have hfin : Tendsto (fun j => ∑ i ∈ range N, x j i) atTop (𝓝 (∑ i ∈ range N, f i)) :=
    tendsto_finset_sum _ (fun i _ => ht i)
  filter_upwards [Metric.tendsto_nhds.mp hfin (ε / 3) (by positivity)] with j hj
  have h1 := cut _ (h j)
  have h2 := cut _ hf
  rw [dist_comm] at h2
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _) (by linarith)

end Series

variable {C : ℝ} {u : ℕ → ℂ} {x : ℕ → ℕ → ℂ}

theorem State.weight (h : State C u) (s : Finset ℕ) :
    ∑ i ∈ s, (mass u i + second u i) ≤ 1 + C := by
  rw [sum_add_distrib]
  apply add_le_add
  · rw [← h.normalized.tsum_eq]
    exact h.normalized.summable.sum_le_tsum s fun i _ => sq_nonneg _
  · exact (h.finite.sum_le_tsum s fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans h.bound

theorem State.coord (h : State C u) (i : ℕ) : ‖u i‖ ≤ 1 := by
  have ht := h.normalized.summable.le_tsum i (fun j _ => sq_nonneg _)
  rw [h.normalized.tsum_eq] at ht
  unfold mass at ht
  nlinarith

/-- Multiplication by a coefficient of at most linear growth. -/
theorem State.diagonal (h : State C u) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ (i : ℝ) + 1) :
    Control (2 * (1 + C)) (fun i => w i * mass u i) := by
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.weight s) (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hm : 0 ≤ mass u i := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw i) hm)]
  have hw2 : ((i : ℝ) + 1) * w i ≤ 2 * (1 + (i : ℝ)^2) := by
    have := mul_le_mul_of_nonneg_left (hw' i) (by positivity : 0 ≤ (i : ℝ) + 1)
    nlinarith [sq_nonneg ((i : ℝ) - 1)]
  unfold second
  linarith only [mul_le_mul_of_nonneg_right hw2 hm]

theorem State.mass_control (h : State C u) : Control (2 * (1 + C)) (mass u) := by
  simpa only [one_mul] using h.diagonal (w := fun _ => 1) (fun _ => zero_le_one)
    (fun _ => by simp)

theorem State.first_control (h : State C u) : Control (2 * (1 + C)) (first u) :=
  h.diagonal (w := fun i => i) (fun _ => by positivity) (fun _ => by simp)

theorem State.difference {v : ℕ → ℂ} (h : State C u) (hv : State C v)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ (i : ℝ) + 1) :
    Control (8 * (1 + C)) (fun i => w i * mass (u - v) i) := by
  intro s
  have hh := add_le_add (h.diagonal hw hw' s) (hv.diagonal hw hw' s)
  apply le_trans _ (show 2 * _ ≤ 8 * (1 + C) from
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)).trans (by linarith))
  rw [← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hb : mass (u - v) i ≤ 2 * (mass u i + mass v i) := by
    unfold mass
    rw [Pi.sub_apply]
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i) (v i)) 2
    nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
  have hp (z : ℕ → ℂ) : ‖w i * mass z i‖ = w i * mass z i :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg (hw i) (sq_nonneg _)))
  rw [hp, hp, hp]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (hw i))
    (by positivity : 0 ≤ (i : ℝ) + 1)]

theorem State.bond_control (h : State C u) :
    Control (3 * (1 + C)) (bond u) := by
  intro s
  let w (n : ℕ) := mass u n + second u n
  have point (n : ℕ) : ((n : ℝ) + 1) * ‖bond u n‖ ≤ 2 * w n + w (n + 1) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsqrt : Real.sqrt ((n : ℝ) + 1) ≤ n + 1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith [sq_nonneg (n : ℝ)]⟩
    have hp : ‖u n‖ * ‖u (n + 1)‖ ≤ ‖u n‖ ^ 2 + ‖u (n + 1)‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖u n‖ - ‖u (n+1)‖), sq_nonneg ‖u n‖, sq_nonneg ‖u (n+1)‖]
    have hn₂ : ((n : ℝ) + 1) ^ 2 ≤ 2 * (1 + (n : ℝ)^2) := by
      nlinarith only [sq_nonneg ((n : ℝ) - 1)]
    calc
      _ = (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) * (‖u n‖ * ‖u (n+1)‖) := by
        simp only [bond, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ ≤ ((n : ℝ) + 1)^2 * (‖u n‖^2 + ‖u (n+1)‖^2) := by
        apply mul_le_mul _ hp (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
        rw [sq]
        exact mul_le_mul_of_nonneg_left hsqrt (by linarith)
      _ ≤ _ := by
        simp only [w, mass, second, Nat.cast_add_one]
        nlinarith only [mul_le_mul_of_nonneg_right hn₂ (sq_nonneg ‖u n‖), sq_nonneg ‖u (n+1)‖]
  have hshift : ∑ i ∈ s, w (i + 1) ≤ 1 + C := by
    have hi := h.weight (s.image Nat.succ)
    change ∑ i ∈ s.image Nat.succ, w i ≤ 1 + C at hi
    rw [Finset.sum_image Nat.succ_injective.injOn] at hi
    exact hi
  calc
    _ ≤ ∑ i ∈ s, (2 * w i + w (i+1)) := Finset.sum_le_sum (fun i _ => point i)
    _ = 2 * (∑ i ∈ s, w i) + ∑ i ∈ s, w (i+1) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have hw : ∑ i ∈ s, w i ≤ 1 + C := h.weight s
      linarith

/-- A subsequence converging in every complex coordinate. -/
theorem extract (x : ℕ → ℕ → ℂ) (hx : ∀ j n, ‖x j n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → ℂ), StrictMono φ ∧
      ∀ n, Tendsto (fun j => x (φ j) n) atTop (𝓝 (u n)) := by
  let D := Metric.closedBall (0 : ℂ) 1
  have hc : IsCompact {v : ℕ → ℂ | ∀ n, v n ∈ D} :=
    isCompact_pi_infinite (s := fun _ : ℕ => D) (fun _ => isCompact_closedBall _ _)
  have hmem : ∀ j, x j ∈ {v : ℕ → ℂ | ∀ n, v n ∈ D} := by
    intro j n
    simpa only [D, Metric.mem_closedBall, dist_zero_right] using hx j n
  obtain ⟨u, _, φ, hφ, hu⟩ := hc.tendsto_subseq hmem
  exact ⟨φ, u, hφ, tendsto_pi_nhds.mp hu⟩

theorem finite_second_limit (h : ∀ i, Tendsto (fun j => x j i) atTop (𝓝 (u i)))
    (s : Finset ℕ) :
    Tendsto (fun j => ∑ i ∈ s, second (x j) i) atTop (𝓝 (∑ i ∈ s, second u i)) :=
  tendsto_finset_sum s (fun i _ => ((h i).norm.pow 2).const_mul ((i : ℝ)^2))

/-- The uniform tail bound prevents loss of mass at infinity. -/
theorem state_limit (b : ∀ j, State C (x j))
    (h : ∀ i, Tendsto (fun j => x j i) atTop (𝓝 (u i))) : State C u := by
  have ht : ∀ i, Tendsto (fun j => mass (x j) i) atTop (𝓝 (mass u i)) :=
    fun i => (h i).norm.pow 2
  have hb := fun j => (b j).mass_control
  have hs : ∀ s : Finset ℕ, ∑ i ∈ s, second u i ≤ C := by
    intro s
    apply le_of_tendsto' (finite_second_limit h s)
    intro j
    exact ((b j).finite.sum_le_tsum s
      (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (b j).bound
  have hsum : Summable (second u) := summable_of_sum_le
    (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hs
  refine ⟨?_, hsum, hsum.tsum_le_of_sum_le hs⟩
  have ht' := tendsto_series hb ht
  have eq : ∑' i, mass u i = 1 := by
    apply tendsto_nhds_unique ht'
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => (b j).normalized.tsum_eq.symm)
  rw [← eq]
  exact (Control.limit hb ht).summable.hasSum

/-- Lower semicontinuity expressed by every strict lower bound at the limit. -/
theorem second_lower (b : ∀ j, State C (x j))
    (h : ∀ i, Tendsto (fun j => x j i) atTop (𝓝 (u i))) {a : ℝ}
    (ha : a < ∑' i, second u i) :
    ∀ᶠ j in atTop, a < ∑' i, second (x j) i := by
  obtain ⟨N, hN⟩ := ((state_limit b h).finite.hasSum.tendsto_sum_nat.eventually
    (Ioi_mem_nhds ha)).exists
  filter_upwards [(finite_second_limit h (range N)).eventually (Ioi_mem_nhds hN)] with j hj
  exact lt_of_lt_of_le hj ((b j).finite.sum_le_tsum _
    (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem difference_limit (b : ∀ j, State C (x j))
    (h : ∀ i, Tendsto (fun j => x j i) atTop (𝓝 (u i)))
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ (i : ℝ) + 1) :
    Tendsto (fun j => ∑' i, w i * mass (x j - u) i) atTop (𝓝 0) := by
  have hl : ∀ i, Tendsto (fun j => w i * mass (x j - u) i) atTop (𝓝 (0 : ℝ)) := by
    intro i
    simpa only [mass, Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero] using (((h i).sub (tendsto_const_nhds (x := u i))).norm.pow 2).const_mul (w i)
  simpa only [tsum_zero] using tendsto_series
    (fun j => (b j).difference (state_limit b h) hw hw') hl

/-- In particular, the distances below are sums of convergent series. -/
theorem State.distances {v : ℕ → ℂ} (h : State C u) (hv : State C v) :
    Summable (mass (u - v)) ∧ Summable (first (u - v)) := by
  constructor
  · simpa only [one_mul] using
      (h.difference hv (w := fun _ => 1) (fun _ => zero_le_one) (fun _ => by simp)).summable
  · exact (h.difference hv (w := fun i => i) (fun _ => by positivity) (fun _ => by simp)).summable

/-- All four limits use the same subsequence, as in eq:ground-moment-observables. -/
theorem compactness (b : ∀ j, State C (x j)) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → ℂ), StrictMono φ ∧ State C u ∧
      (∀ i, Tendsto (fun j => x (φ j) i) atTop (𝓝 (u i))) ∧
      Tendsto (fun j => ∑' i, mass (x (φ j) - u) i) atTop (𝓝 0) ∧
      Tendsto (fun j => ∑' i, first (x (φ j) - u) i) atTop (𝓝 0) ∧
      Tendsto (fun j => rho (x (φ j))) atTop (𝓝 (rho u)) ∧
      Tendsto (fun j => alpha (x (φ j))) atTop (𝓝 (alpha u)) ∧
      ∀ a : ℝ, a < ∑' i, second u i → ∀ᶠ j in atTop, a < ∑' i, second (x (φ j)) i := by
  obtain ⟨φ, u, hφ, h⟩ := extract x (fun j i => (b j).coord i)
  have bs : ∀ j, State C (x (φ j)) := fun j => b (φ j)
  refine ⟨φ, u, hφ, state_limit bs h, h, ?_, ?_, ?_, ?_, fun _ ha => second_lower bs h ha⟩
  · simpa only [one_mul] using difference_limit bs h (w := fun _ => 1)
      (fun _ => zero_le_one) (fun _ => by simp)
  · exact difference_limit bs h (w := fun i => i) (fun _ => by positivity) (fun _ => by simp)
  · exact tendsto_series (f := first u) (fun j => (bs j).first_control)
      (fun i => ((h i).norm.pow 2).const_mul (i : ℝ))
  · exact tendsto_series (f := bond u) (fun j => (bs j).bond_control) (fun i =>
      ((h i).star.const_mul (Real.sqrt ((i : ℝ) + 1) : ℂ)).mul (h (i+1)))

end
end Gutzwiller.Compactness
