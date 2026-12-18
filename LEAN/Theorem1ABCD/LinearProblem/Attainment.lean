import Theorem1ABCD.LinearProblem.Coercivity
import Theorem1ABCD.LinearProblem.Compactness

/-!
# Attainment on the infinite occupation space

We use the complex states and the functionals of Occupation.lean. A continuous
function of the first moment and the complex field may be added to half the
second moment. Compactness.lean then gives lower semicontinuity along the
subsequence. Coercivity.lean supplies the uniform bound needed to construct
minimizers for both the linear problem and the nonlinear Gutzwiller energy.
The linear result supplies the lower and attain fields of LinearData.
-/

open Filter Topology
namespace Gutzwiller.Attainment
noncomputable section

def q (u : State) : ℝ := ∑' i, Compactness.second u.ψ i

theorem q_nonneg (u : State) : 0 ≤ q u :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem field_eq (u : State) : Compactness.alpha u.ψ = u.field := by
  apply tsum_congr
  intro i
  simp only [Compactness.bond]
  rw [mul_comm _ (starRingEnd ℂ (u.ψ i))]

theorem diagonal_eq (J μ : ℝ) (u : State) :
    State.diagonal J μ u = q u / 2 + (J - μ - 1/2) * Compactness.rho u.ψ := by
  have he : HasSum (fun n => Phase.V J μ n * ‖u.ψ n‖ ^ 2)
      (1/2 * q u + (J - μ - 1/2) * Compactness.rho u.ψ) := by
    refine ((u.moment.hasSum.mul_left (1/2 : ℝ)).add
      (u.firstMoment.hasSum.mul_left (J - μ - 1/2))).congr_fun ?_
    intro i
    simp only [Phase.V]
    ring
  exact he.tsum_eq.trans (by ring)

variable {F : State → ℝ} {C e : ℝ} {x : ℕ → State}

/-- The form of lower semicontinuity needed by the direct method. -/
theorem attain_of_sequence (R : ℝ × ℂ → ℝ) (cont : Continuous R)
    (form : ∀ u, F u = q u / 2 + R (Compactness.rho u.ψ, u.field))
    (b : ∀ j, q (x j) ≤ C)
    (lim : Tendsto (fun j => F (x j)) atTop (𝓝 e))
    (lo : ∀ u, e ≤ F u) : ∃ u, F u = e := by
  have hx : ∀ j, Compactness.State C (x j).ψ := fun j =>
    ⟨(x j).unit, (x j).moment, b j⟩
  obtain ⟨φ, v, hφ, hv, _, _, _, hρ, hα, lower⟩ := Compactness.compactness hx
  let u : State := ⟨v, hv.normalized, hv.finite⟩
  have hf : Tendsto (fun j => (x (φ j)).field) atTop (𝓝 u.field) := by
    change Tendsto (fun j => Compactness.alpha (x (φ j)).ψ) atTop
      (𝓝 (Compactness.alpha u.ψ)) at hα
    simpa only [field_eq] using hα
  have ht := cont.continuousAt.tendsto.comp (hρ.prodMk_nhds hf)
  let r := R (Compactness.rho u.ψ, u.field)
  have hq : Tendsto (fun j => q (x (φ j))) atTop (𝓝 (2 * (e - r))) := by
    refine (((lim.comp hφ.tendsto_atTop).sub ht).const_mul 2).congr' ?_
    apply Eventually.of_forall
    intro j
    simp only [Function.comp_apply, form]
    ring
  refine ⟨u, le_antisymm ?_ (lo u)⟩
  have le : q u ≤ 2 * (e - r) := by
    by_contra! h
    obtain ⟨a, h1, h2⟩ := exists_between h
    obtain ⟨j, h3, h4⟩ := ((lower a h2).and (hq.eventually (Iio_mem_nhds h1))).exists
    exact (not_lt_of_ge (le_of_lt h3)) h4
  rw [form]
  change q u / 2 + r ≤ e
  linarith

theorem minimum (R : ℝ × ℂ → ℝ) (cont : Continuous R)
    (form : ∀ u, F u = q u / 2 + R (Compactness.rho u.ψ, u.field))
    (coercive : ∃ B, ∀ u, q u ≤ 4 * (F u + B)) :
    (∀ u, sInf (Set.range F) ≤ F u) ∧ ∃ u, F u = sInf (Set.range F) := by
  obtain ⟨B, hb⟩ := coercive
  have hne : (Set.range F).Nonempty :=
    ⟨F (State.number 0), State.number 0, rfl⟩
  have hlower : BddBelow (Set.range F) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨u, rfl⟩
    linarith [q_nonneg u, hb u]
  have low : ∀ u, sInf (Set.range F) ≤ F u := fun u => csInf_le hlower ⟨u, rfl⟩
  obtain ⟨y, hanti, hlim, hy⟩ := exists_seq_tendsto_sInf hne hlower
  change ∀ j, ∃ u, F u = y j at hy
  choose x hx using hy
  have bound : ∀ j, q (x j) ≤ 4 * (y 0 + B) := by
    intro j
    have hj : y j ≤ y 0 := hanti (Nat.zero_le j)
    linarith [hb (x j), hx j]
  exact ⟨low, attain_of_sequence R cont form bound (by simpa only [hx] using hlim) low⟩

def L (J μ r : ℝ) : ℝ := sInf (Set.range (fun u : State => State.linear J μ u r))

theorem linear_minimum {J μ r : ℝ}
    (coercive : ∃ B, ∀ u : State, q u ≤ 4 * (State.linear J μ u r + B)) :
    (∀ u, L J μ r ≤ State.linear J μ u r) ∧ ∃ u, State.linear J μ u r = L J μ r := by
  apply minimum (F := fun u => State.linear J μ u r)
    (fun z => (J-μ-1/2)*z.1 + J*r^2 - 2*J*r*z.2.re) _ _ coercive
  · exact ((continuous_const.mul continuous_fst).add continuous_const).sub
      (continuous_const.mul (Complex.continuous_re.comp continuous_snd))
  · intro u
    simp only [State.linear, diagonal_eq]
    ring

theorem nonlinear_minimum {J μ : ℝ}
    (coercive : ∃ B, ∀ u : State, q u ≤ 4 * (State.energy J μ u + B)) :
    ∃ u : State, ∀ v, State.energy J μ u ≤ State.energy J μ v := by
  have h := minimum (F := State.energy J μ)
    (fun z => (J-μ-1/2)*z.1 - J*‖z.2‖^2)
    ((continuous_const.mul continuous_fst).sub
      (continuous_const.mul (continuous_snd.norm.pow 2)))
    (by intro u; rw [State.energy, State.radius, diagonal_eq]; ring) coercive
  obtain ⟨u, hu⟩ := h.2
  exact ⟨u, fun v => hu.le.trans (h.1 v)⟩

variable {J μ : ℝ}

/-- The infimum of the full linear energy is a lower bound. -/
theorem lower (hJ : 0 ≤ J) (u : State) (r : ℝ) (hr : 0 ≤ r) :
    L J μ r ≤ State.linear J μ u r :=
  (linear_minimum (J := J) (μ := μ) (r := r) (Coercivity.second_moment_bound hJ hr)).1 u

/-- Attainment for all nonnegative sources, including the atomic endpoint. -/
theorem attain (hJ : 0 ≤ J) (r : ℝ) (hr : 0 ≤ r) :
    ∃ u : State, State.linear J μ u r = L J μ r :=
  (linear_minimum (J := J) (μ := μ) (r := r) (Coercivity.second_moment_bound hJ hr)).2

/-- Rotate to the phase of the field and choose its modulus as source.
This preserves the second moment and gives the nonlinear energy exactly. -/
theorem ground_state (hJ : 0 ≤ J) (μ : ℝ) :
    ∃ u : State, ∀ v, State.energy J μ u ≤ State.energy J μ v := by
  apply nonlinear_minimum
  refine ⟨(μ + 1/2)^2, fun u => ?_⟩
  obtain ⟨z, hz, he⟩ := u.align J μ
  have hr : 0 ≤ u.radius := norm_nonneg _
  have bound := Coercivity.moment_estimate hJ hr μ (u.rotate z hz)
  rw [he, show State.aligned J μ u u.radius = State.energy J μ u from
    by unfold State.aligned State.energy; ring] at bound
  simpa only [State.rotate, norm_mul, norm_pow, hz, one_pow, one_mul] using bound

end
end Gutzwiller.Attainment
