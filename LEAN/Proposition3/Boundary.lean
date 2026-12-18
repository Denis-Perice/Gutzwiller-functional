import Theorem1ABCD.Minimization.Reduction

/-!
# Joint limits at a positive Mott boundary

Proposition 3(b), positive hopping, and the vanishing order parameter used
in the transverse crossing of Theorem 1(e). Only the limiting parameters
require the phase classification. Nearby states are arbitrary complex
minimizers of the full occupation-space energy.
-/

open Filter Topology
namespace Gutzwiller.Boundary
open State Phase Coercivity LinearData Attainment
noncomputable section

variable {J μ : ℝ}

/-- The part of the energy continuous under the compactness limits. -/
private def remainder (J μ : ℝ) (u : State) : ℝ :=
  (J - μ - 1/2) * density u - J * u.radius ^ 2

private theorem split_energy (J μ : ℝ) (u : State) :
    energy J μ u = q u / 2 + remainder J μ u := by
  rw [energy, diagonal_eq, remainder, add_sub_assoc]
  rfl

/-- Comparison with the vacuum bounds the second moment uniformly for
bounded chemical potential, independently of the nonnegative hopping. -/
theorem moment_bound (hJ : 0 ≤ J) {u : State} (hu : Minimizes J μ u) :
    q u ≤ 4 * (μ + 1/2)^2 := by
  have he : energy J μ u ≤ 0 := by
    refine (hu (number 0)).trans ?_
    rw [energy, diagonal_number]
    simpa [V] using neg_nonpos.mpr (mul_nonneg hJ (sq_nonneg (number 0).radius))
  obtain ⟨z, hz, h⟩ := u.align J μ
  have hb := moment_estimate hJ (show 0 ≤ u.radius from norm_nonneg _) μ (u.rotate z hz)
  rw [h, show aligned J μ u u.radius = energy J μ u by unfold aligned energy; ring] at hb
  have hq : q u ≤ 4 * (energy J μ u + (μ+1/2)^2) := by
    simpa only [rotate, norm_mul, norm_pow, hz, one_pow, one_mul] using hb
  linarith

section Sequence

variable {j m : ℕ → ℝ} {x : ℕ → State} {v : State}

/-- Against each fixed trial state, minimality gives a convergent upper
bound on the second moment. Taking the limit state itself as trial then
makes this upper bound sharp. -/
private theorem limit_minimizes
    (hj : Tendsto j atTop (𝓝 J)) (hm : Tendsto m atTop (𝓝 μ))
    (hx : ∀ i, Minimizes (j i) (m i) (x i))
    (hr : Tendsto (fun i => density (x i)) atTop (𝓝 (density v)))
    (ha : Tendsto (fun i => (x i).radius) atTop (𝓝 v.radius))
    (lower : ∀ a, a < q v → ∀ᶠ i in atTop, a < q (x i)) :
    Minimizes J μ v ∧ Tendsto (fun i => q (x i)) atTop (𝓝 (q v)) := by
  let bound (w : State) (i : ℕ) :=
    q w + 2 * (remainder (j i) (m i) w - remainder (j i) (m i) (x i))
  have upper (w : State) (i : ℕ) : q (x i) ≤ bound w i := by
    have h := hx i w
    rw [split_energy, split_energy] at h
    unfold bound
    linarith
  have hc := (hj.sub hm).sub_const (1/2 : ℝ)
  have ht (w : State) : Tendsto (bound w) atTop
      (𝓝 (q w + 2 * (remainder J μ w - remainder J μ v))) :=
    ((((hc.mul_const (density w)).sub (hj.mul_const (w.radius^2))).sub
      ((hc.mul hr).sub (hj.mul (ha.pow 2)))).const_mul 2).const_add (q w)
  constructor
  · intro w
    rw [split_energy, split_energy]
    by_contra! h
    obtain ⟨a, h₁, h₂⟩ := exists_between
      (show q w + 2 * (remainder J μ w - remainder J μ v) < q v by linarith)
    obtain ⟨i, hi, hi'⟩ := ((lower a h₂).and ((ht w).eventually_lt_const h₁)).exists
    exact hi'.not_ge (hi.le.trans (upper w i))
  · refine tendsto_order.mpr ⟨lower, ?_⟩
    intro b hb
    have hv : Tendsto (bound v) atTop (𝓝 (q v)) := by simpa using ht v
    filter_upwards [hv.eventually_lt_const hb] with i hi
    exact (upper v i).trans_lt hi

/-- Compactness for varying parameters. The limiting state minimizes at
the limiting parameters, even without any classification or uniqueness. -/
theorem extract_minimizer
    (hJ : 0 < J) (hj : Tendsto j atTop (𝓝 J)) (hm : Tendsto m atTop (𝓝 μ))
    (hx : ∀ᶠ i in atTop, Minimizes (j i) (m i) (x i)) :
    ∃ (φ : ℕ → ℕ) (u : State), StrictMono φ ∧ Minimizes J μ u ∧
      (∀ k, Tendsto (fun i => (x (φ i)).ψ k) atTop (𝓝 (u.ψ k))) ∧
      Tendsto (fun i => (x (φ i)).radius) atTop (𝓝 u.radius) ∧
      Tendsto (fun i => density (x (φ i))) atTop (𝓝 (density u)) ∧
      Tendsto (fun i => q (x (φ i))) atTop (𝓝 (q u)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hj.eventually_const_le hJ).and hx)
  obtain ⟨C, hC⟩ := (((hm.add_const (1/2 : ℝ)).pow 2).const_mul 4).bddAbove_range
  have b (i : ℕ) : Compactness.State C (x (i+N)).ψ := by
    obtain ⟨hp, hu⟩ := hN (i+N) (Nat.le_add_left N i)
    exact ⟨(x (i+N)).unit, (x (i+N)).moment,
      (moment_bound hp hu).trans (hC ⟨i+N, rfl⟩)⟩
  obtain ⟨σ, w, hσ, hw, hwk, _, _, hr, ha, lower⟩ := Compactness.compactness b
  let φ (i : ℕ) := σ i + N
  let u : State := ⟨w, hw.normalized, hw.finite⟩
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hσ h) N
  have hf : Tendsto (fun i => (x (φ i)).field) atTop (𝓝 u.field) := by
    change Tendsto (fun i => Compactness.alpha (x (φ i)).ψ) atTop
      (𝓝 (Compactness.alpha u.ψ)) at ha
    simpa only [field_eq] using ha
  have hu (i : ℕ) : Minimizes (j (φ i)) (m (φ i)) (x (φ i)) :=
    (hN _ (Nat.le_add_left N (σ i))).2
  obtain ⟨hmin, hq⟩ := limit_minimizes (v := u) (x := fun i => x (φ i))
    (hj.comp hφ.tendsto_atTop) (hm.comp hφ.tendsto_atTop) hu hr hf.norm lower
  exact ⟨φ, u, hφ, hmin, hwk, hf.norm, hr, hq⟩

end Sequence

/-- Values of the two occupation moments and the principal amplitude in
a number state with arbitrary global phase. -/
private theorem atomic_values {u : State} {k : ℕ} {a : ℂ}
    (ha : ‖a‖ = 1) (hu : ∀ n, u.ψ n = a * (number k).ψ n) :
    density u = k ∧ q u = (k : ℝ)^2 ∧ ‖u.ψ k‖ = 1 := by
  have hw (w : ℕ → ℝ) : ∑' n, w n * ‖u.ψ n‖ ^ 2 = w k := by
    refine ((hasSum_ite_eq k (w k)).congr_fun ?_).tsum_eq
    intro n
    by_cases h : n = k <;> simp [hu, number, h, ha]
  exact ⟨hw (fun n => n), hw (fun n => (n : ℝ)^2), by simp [hu, number, ha]⟩

variable {ι : Type*} {l : Filter ι} {j m : ι → ℝ} {x : ι → State}

/-- All four quantities have the same limits along every extracted
subsequence, even if the global phase of the complex state oscillates. -/
theorem atomic_observables [l.IsCountablyGenerated]
    (hJ : 0 < J) (hphase : ¬ (0 < μ ∧ Jc μ < J)) (H : Conclusions J μ)
    (hj : Tendsto j l (𝓝 J)) (hm : Tendsto m l (𝓝 μ))
    (hx : ∀ᶠ i in l, Minimizes (j i) (m i) (x i)) :
    let k := n₀ J μ
    Tendsto (fun i => (x i).radius) l (𝓝 0) ∧
    Tendsto (fun i => density (x i)) l (𝓝 (k : ℝ)) ∧
    Tendsto (fun i => q (x i)) l (𝓝 ((k : ℝ)^2)) ∧
    Tendsto (fun i => ‖(x i).ψ k‖) l (𝓝 1) := by
  let k := n₀ J μ
  have ht : Tendsto (fun i => ((x i).radius, density (x i), q (x i), ‖(x i).ψ k‖))
      l (𝓝 (0, (k : ℝ), (k : ℝ)^2, 1)) := by
    apply tendsto_of_subseq_tendsto
    intro s hs
    obtain ⟨φ, u, _, hu, hc, ha, hr, hq⟩ :=
      extract_minimizer (x := x ∘ s) hJ (hj.comp hs) (hm.comp hs) (hs.eventually hx)
    have hz : u.radius = 0 := le_antisymm
      (le_of_not_gt fun h => hphase ((H.superfluid u hu).mp h)) (norm_nonneg _)
    obtain ⟨a, h1, he⟩ := H.atomic u hu hz
    obtain ⟨hρ, h₂, hk⟩ := atomic_values h1 he
    have hc' := (hc k).norm
    rw [hz] at ha
    rw [hρ] at hr
    rw [h₂] at hq
    rw [show ‖u.ψ k‖ = 1 from hk] at hc'
    exact ⟨φ, ha.prodMk_nhds (hr.prodMk_nhds (hq.prodMk_nhds hc'))⟩
  exact ⟨ht.fst_nhds, ht.snd_nhds.fst_nhds, ht.snd_nhds.snd_nhds.fst_nhds,
    ht.snd_nhds.snd_nhds.snd_nhds⟩

/-- Order parameter input for critical asymptotics. Both hopping and
chemical potential can vary, and no differentiability is needed. -/
theorem radius_tendsto_zero [l.IsCountablyGenerated]
    (hJ : 0 < J) (hc : J = Jc μ) (H : Conclusions J μ)
    (hj : Tendsto j l (𝓝 J)) (hm : Tendsto m l (𝓝 μ))
    (hx : ∀ᶠ i in l, Minimizes (j i) (m i) (x i)) :
    Tendsto (fun i => (x i).radius) l (𝓝 0) :=
  (atomic_observables hJ (fun h => hc.le.not_gt h.2) H hj hm hx).1

/-- Choose a single phase at the target occupation. If this coordinate
vanishes, any phase is admissible. -/
private theorem align_coordinate (y : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z * y = ↑‖y‖ := by
  by_cases h : y = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  refine ⟨(‖y‖ : ℂ) / y, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr h)

/-- The modulus and phase-aligned complex distances to a number state
agree term by term. No condition on the phases at other sites is needed. -/
private theorem aligned_distance (u : State) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) (he : z * u.ψ k = ↑‖u.ψ k‖) (n : ℕ) :
    ‖z * u.ψ n - (number k).ψ n‖ ^ 2 = (‖u.ψ n‖ - ‖(number k).ψ n‖)^2 := by
  by_cases h : n = k
  · subst n
    rw [he, show (number k).ψ k = 1 by simp [number], norm_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp [number, h, hz]

/-- The correction to the squared norm is supported at a single site.
We use this identity for weights 1 and n². -/
private theorem distance_sum (u : State) (k : ℕ) {w : ℕ → ℝ} {b : ℝ}
    (hw : HasSum (fun n => w n * ‖u.ψ n‖^2) b) :
    ∑' n, w n * (‖u.ψ n‖ - ‖(number k).ψ n‖)^2 = b + w k * (1 - 2*‖u.ψ k‖) := by
  refine ((hw.add (hasSum_ite_eq k (w k * (1 - 2*‖u.ψ k‖)))).congr_fun ?_).tsum_eq
  intro n
  by_cases h : n = k
  · subst n
    simp [number]
    ring
  · simp [number, h]

/-- Squared ℓ² convergence of the nonnegative amplitudes and of the
complex states up to one global phase, also after applying N. -/
structure NumberLimit (x : ι → State) (l : Filter ι) (k : ℕ) : Prop where
  modulus : Tendsto (fun i => ∑' n, (‖(x i).ψ n‖ - ‖(number k).ψ n‖)^2) l (𝓝 0)
  aligned : ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧
    Tendsto (fun i => ∑' n, ‖z i * (x i).ψ n - (number k).ψ n‖^2) l (𝓝 0) ∧
    Tendsto (fun i => ∑' n : ℕ, (n : ℝ)^2 * ‖z i * (x i).ψ n - (number k).ψ n‖^2)
      l (𝓝 0)

theorem number_limit {k : ℕ} (hk : Tendsto (fun i => ‖(x i).ψ k‖) l (𝓝 1))
    (hq : Tendsto (fun i => q (x i)) l (𝓝 ((k : ℝ)^2))) : NumberLimit x l k := by
  have hc : Tendsto (fun i => 1 - 2*‖(x i).ψ k‖) l (𝓝 (-1)) := by
    simpa [show (1:ℝ) - 2 = -1 by norm_num] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (hk.const_mul 2)
  have h₀ : Tendsto (fun i => ∑' n, (‖(x i).ψ n‖ - ‖(number k).ψ n‖)^2) l (𝓝 0) := by
    have h (i : ι) : ∑' n, (‖(x i).ψ n‖ - ‖(number k).ψ n‖)^2 =
        1 + (1 - 2*‖(x i).ψ k‖) := by
      simpa only [one_mul] using distance_sum (x i) k (w := fun _ => 1) (b := 1)
        (by simpa only [one_mul] using (x i).unit)
    simp_rw [h]
    simpa using hc.const_add 1
  have h₂ : Tendsto (fun i => ∑' n : ℕ, (n : ℝ)^2 *
      (‖(x i).ψ n‖ - ‖(number k).ψ n‖)^2) l (𝓝 0) := by
    have h (i : ι) := distance_sum (x i) k (w := fun n => (n : ℝ)^2) (b := q (x i))
      (x i).moment.hasSum
    simp_rw [h]
    have ht := hq.add (hc.const_mul ((k : ℝ)^2))
    rw [show (k : ℝ)^2 + (k : ℝ)^2 * (-1) = 0 by ring] at ht
    exact ht
  choose z hz he using fun i => align_coordinate ((x i).ψ k)
  refine ⟨h₀, z, hz, ?_, ?_⟩
  · simp_rw [fun i => aligned_distance (x i) k (hz i) (he i)]
    exact h₀
  · simp_rw [fun i => aligned_distance (x i) k (hz i) (he i)]
    exact h₂

/-- Proposition 3(b) at positive hopping. This includes a joint approach
from either side of the lobe and also permits an endpoint in its interior. -/
theorem mott_limits [l.IsCountablyGenerated]
    (hJ : 0 < J) (hμ : 0 < μ) (hc : J ≤ Jc μ) (H : Conclusions J μ)
    (hj : Tendsto j l (𝓝 J)) (hm : Tendsto m l (𝓝 μ))
    (hx : ∀ᶠ i in l, Minimizes (j i) (m i) (x i)) :
    NumberLimit x l ⌈μ⌉₊ ∧
    Tendsto (fun i => (x i).radius) l (𝓝 0) ∧
    Tendsto (fun i => density (x i)) l (𝓝 (⌈μ⌉₊ : ℝ)) ∧
    Tendsto (fun i => (x i).radius^2 / density (x i)) l (𝓝 0) := by
  obtain ⟨ha, hr, hq, hk⟩ := atomic_observables hJ (fun h => hc.not_gt h.2) H hj hm hx
  have hn := (mott_occupation hJ hμ hc).2.1
  rw [← hn] at hr hq hk
  have hp : (0 : ℝ) < ⌈μ⌉₊ := hμ.trans_le (Nat.le_ceil μ)
  exact ⟨number_limit hk hq, ha, hr, by simpa using (ha.pow 2).div hr hp.ne'⟩

end
end Gutzwiller.Boundary
