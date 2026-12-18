import Theorem1ABCD.Minimization.MinimizerTail
import Proposition3.Density
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Proposition 3(d) for minimizers in occupation coordinates

`comparison` constructs the normalized window from the proof in
`Content/3_Diagram.tex` and proves `eq:large-density-comparison`.
`scalar_limits` supplies both hypotheses of `Density.high_density_limits`.
`high_density` also proves weak convergence against every square-summable
complex sequence. Only positive fixed hopping and eventual minimality of
the original energy are used. `minimizing_family` uses the attainment theorem.
-/

noncomputable section
namespace Gutzwiller.High
open Asymptotics Filter Topology ComplexConjugate Coercivity LinearData State Finset

variable {J μ : ℝ} {u : State}

/-- The second moment about μ+1/2. -/
def spread (μ : ℝ) (u : State) : ℝ :=
  second u - 2*(μ+1/2)*density u + (μ+1/2)^2

theorem spread_sum (μ : ℝ) (u : State) :
    HasSum (fun n : ℕ => (μ+1/2-(n:ℝ))^2 * ‖u.ψ n‖^2) (spread μ u) := by
  have h := (u.moment.hasSum.sub (u.firstMoment.hasSum.mul_left (2*(μ+1/2)))).add
    (u.unit.mul_left ((μ+1/2)^2))
  rw [mul_one] at h
  apply h.congr_fun
  intro n
  ring

theorem shifted_energy (J μ : ℝ) (u : State) :
    energy J μ u + (μ+1/2)^2/2 =
      J*(density u-u.radius^2) + spread μ u/2 := by
  rw [← scalar_energy, Tail.energy, spread]
  ring

theorem estimates (μ : ℝ) (u : State) :
    Density.HighEstimates μ (density u) u.radius (spread μ u) := by
  refine ⟨norm_nonneg _, kinetic_nonneg u, (spread_sum μ u).nonneg (fun _ => by positivity), ?_⟩
  have h := (spread_sum (density u-1/2) u).nonneg (fun _ => by positivity)
  unfold spread at h ⊢
  linarith only [h]

theorem coordinate_bound (μ : ℝ) (u : State) (n : ℕ) :
    (μ+1/2-(n:ℝ))^2 * ‖u.ψ n‖^2 ≤ spread μ u := by
  have h := spread_sum μ u
  exact (h.summable.le_tsum n (fun _ _ => by positivity)).trans_eq h.tsum_eq

/-- A flat occupation window with left endpoint b and 2k+1 sites. -/
def amp (b k n : ℕ) : ℝ :=
  if n ∈ Ico b (b+2*k+1) then Real.sqrt (1/(2*(k:ℝ)+1)) else 0

private theorem amp_nonneg (b k n : ℕ) : 0 ≤ amp b k n := by
  unfold amp
  split <;> positivity

private theorem amp_sq {b k n : ℕ} (h : n ∈ Ico b (b+2*k+1)) :
    amp b k n ^ 2 = 1/(2*(k:ℝ)+1) := by
  rw [amp, if_pos h, Real.sq_sqrt (by positivity)]

private theorem finite_sum (b k : ℕ) (f : ℕ → ℝ) :
    HasSum (fun n => f n * (amp b k n)^2)
      ((∑ n ∈ Ico b (b+2*k+1), f n) * (1/(2*(k:ℝ)+1))) := by
  have hs : HasSum (fun n => f n * (amp b k n)^2)
      (∑ n ∈ Ico b (b+2*k+1), f n * (amp b k n)^2) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp [amp, hn]
  rw [Finset.sum_mul]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [amp_sq hn]

private theorem normalization (b k : ℕ) :
    HasSum (fun n => (amp b k n)^2) 1 := by
  have h := finite_sum b k (fun _ => 1)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_one,
    show b + 2*k + 1 - b = 2*k+1 by omega, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at h
  rwa [mul_one_div, div_self (by positivity)] at h

def window (b k : ℕ) : State where
  ψ n := ↑(amp b k n)
  unit := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using normalization b k
  moment := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (finite_sum b k (fun n => (n:ℝ)^2)).summable

private theorem consecutive (b l : ℕ) :
    ∑ n ∈ Ico b (b+l), (n:ℝ) = (l:ℝ)*((b:ℝ)+((l:ℝ)-1)/2) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih, Nat.cast_add, Nat.cast_succ]
    ring

theorem window_density (b k : ℕ) : density (window b k) = (b:ℝ)+k := by
  have h := (finite_sum b k (fun n => (n:ℝ))).tsum_eq
  simp only [density, window, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h, Nat.add_assoc b, consecutive]
  push_cast
  field_simp
  ring

theorem window_field (b k : ℕ) :
    2*(k:ℝ)/(2*(k:ℝ)+1) * Real.sqrt b ≤ (window b k).radius := by
  let f := fun n : ℕ => Real.sqrt ((n:ℝ)+1) * amp b k n * amp b k (n+1)
  have hs : HasSum f (window b k).field.re := by
    apply (Complex.hasSum_re (window b k).summableField.hasSum).congr_fun
    intro n
    simp only [f, window, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have cmp : ∑ _n ∈ Ico b (b+2*k), Real.sqrt (b:ℝ) * (1/(2*(k:ℝ)+1)) ≤
      ∑ n ∈ Ico b (b+2*k), f n := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
    have hl' : (b:ℝ) ≤ n := by exact_mod_cast hl
    have ha : n ∈ Ico b (b+2*k+1) := Finset.mem_Ico.mpr ⟨hl, by omega⟩
    have hb : n+1 ∈ Ico b (b+2*k+1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    unfold f
    rw [amp, if_pos ha, amp, if_pos hb, mul_assoc, Real.mul_self_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
  have le := cmp.trans ((hs.summable.sum_le_tsum _ (by
    intro n _
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (amp_nonneg _ _ _))
      (amp_nonneg _ _ _))).trans_eq hs.tsum_eq)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left] at le
  push_cast at le
  apply le_trans _ (le.trans (Complex.re_le_norm _))
  exact le_of_eq (by ring)

theorem window_defect (b k : ℕ) :
    density (window b k) - (window b k).radius^2 ≤
      (k:ℝ) + 2*((b:ℝ)+k)/(2*(k:ℝ)+1) := by
  let d := 2*(k:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  have hsq := pow_le_pow_left₀ (by positivity) (window_field b k) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have he : 1 - (2*(k:ℝ)/d)^2 = 2/d - (1/d)^2 := by
    unfold d
    field_simp
    ring
  have hle : (1 - (2*(k:ℝ)/d)^2)*b ≤ 2*((b:ℝ)+k)/d := by
    rw [he]
    have h := mul_nonneg (sq_nonneg (1/d)) (Nat.cast_nonneg (α := ℝ) b)
    have h' : 0 ≤ 2*(k:ℝ)/d := by positivity
    rw [show 2*((b:ℝ)+k)/d = 2/d*b + 2*k/d by ring]
    linarith only [h,h']
  rw [window_density]
  unfold d at hle
  linarith only [hle,hsq]

theorem window_spread (b k : ℕ) (hl : μ ≤ (b:ℝ)+k) (hu : (b:ℝ)+k ≤ μ+1) :
    spread μ (window b k) ≤ ((k:ℝ)+1/2)^2 := by
  have hsum := (window b k).unit.mul_left (((k:ℝ)+1/2)^2)
  rw [mul_one] at hsum
  refine hasSum_le ?_ (spread_sum μ (window b k)) hsum
  intro n
  by_cases hn : n ∈ Ico b (b+2*k+1)
  · obtain ⟨hl',hu'⟩ := Finset.mem_Ico.mp hn
    have ha : (b:ℝ) ≤ n := by exact_mod_cast hl'
    have hb : (n:ℝ) ≤ (b:ℝ)+2*k := by exact_mod_cast Nat.lt_succ_iff.mp hu'
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ)+1/2 by positivity)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [window, amp, if_neg hn, Complex.ofReal_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]

/-- The trial estimate in eq:large-density-comparison, with the floor
retained. This includes the one-site trial k = 0. -/
theorem comparison (hJ : 0 ≤ J) (hμ : 0 ≤ μ) (hu : Minimizes J μ u)
    (k : ℕ) (hk : k ≤ ⌊μ+1⌋₊) :
    J*(density u-u.radius^2)/(μ+1/2) + spread μ u/(2*(μ+1/2)) ≤
      J/(μ+1/2)*((k:ℝ)+2*(⌊μ+1⌋₊:ℝ)/(2*(k:ℝ)+1)) +
        ((k:ℝ)+1/2)^2/(2*μ+1) := by
  let b := ⌊μ+1⌋₊ - k
  have hc : (b:ℝ)+k = (⌊μ+1⌋₊:ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hl : μ ≤ (b:ℝ)+k := by linarith [Nat.lt_floor_add_one (μ+1)]
  have hr : (b:ℝ)+k ≤ μ+1 := hc.le.trans (Nat.floor_le (by positivity))
  have hd := window_defect b k
  rw [hc] at hd
  have hb : J*(density u-u.radius^2) + spread μ u/2 ≤
      J*((k:ℝ)+2*(⌊μ+1⌋₊:ℝ)/(2*(k:ℝ)+1)) + ((k:ℝ)+1/2)^2/2 := by
    linarith only [hu (window b k), shifted_energy J μ u, shifted_energy J μ (window b k),
      mul_le_mul_of_nonneg_left hd hJ, window_spread b k hl hr]
  have h := div_le_div_of_nonneg_right hb (show 0 ≤ μ+1/2 by positivity)
  rw [show 2*μ+1 = 2*(μ+1/2) by ring]
  convert h using 1 <;> field_simp

/-- All estimates needed by the two successive limits, from eventual
minimality alone. -/
theorem scalar_limits {v : ℝ → State} (hJ : 0 < J)
    (h : ∀ᶠ μ in atTop, Minimizes J μ (v μ)) :
    Tendsto (fun μ => (density (v μ)-(v μ).radius^2)/(μ+1/2)) atTop (𝓝 0) ∧
    Tendsto (fun μ => spread μ (v μ)/(2*(μ+1/2))) atTop (𝓝 0) ∧
    Tendsto (fun μ => density (v μ)/μ) atTop (𝓝 1) ∧
    Tendsto (fun μ => (v μ).radius/Real.sqrt μ) atTop (𝓝 1) ∧
    Tendsto (fun μ => (v μ).radius^2/density (v μ)) atTop (𝓝 1) := by
  refine Density.high_density_limits J (fun μ => density (v μ)) (fun μ => (v μ).radius)
    (fun μ => spread μ (v μ)) hJ (Eventually.of_forall fun μ => estimates μ (v μ)) ?_
  intro k
  filter_upwards [h, eventually_ge_atTop (k:ℝ)] with μ hv hμ
  have hp := (Nat.cast_nonneg (α := ℝ) k).trans hμ
  have hk : k ≤ ⌊μ+1⌋₊ := Nat.le_floor (by linarith)
  exact (comparison hJ.le hp hv k hk).trans
    (Density.floor_free_trial_bound J μ _ k hJ.le (by positivity) (Nat.floor_le (by positivity)))

theorem coordinates {v : ℝ → State} (hJ : 0 < J)
    (h : ∀ᶠ μ in atTop, Minimizes J μ (v μ)) (n : ℕ) :
    Tendsto (fun μ => ‖(v μ).ψ n‖) atTop (𝓝 0) :=
  Density.fixed_occupation_limit (fun μ => spread μ (v μ)) (fun μ => ‖(v μ).ψ n‖)
    n (scalar_limits hJ h).2.1 (Eventually.of_forall fun μ => coordinate_bound μ (v μ) n)

/-- Every weak test below is an absolutely convergent inner product. -/
theorem pairing_summable (u : State) {w : ℕ → ℂ}
    (hw : Summable (fun n => ‖w n‖^2)) :
    Summable (fun n => ‖conj (w n) * u.ψ n‖) := by
  refine (hw.add u.unit.summable).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rw [norm_mul, Complex.norm_conj]
  linarith only [sq_nonneg (‖w n‖-‖u.ψ n‖), sq_nonneg ‖w n‖, sq_nonneg ‖u.ψ n‖]

/-- Against any square-summable complex test sequence, the head vanishes
coordinatewise and the tail is uniformly small by Cauchy–Schwarz. -/
theorem weak_of_coordinates {v : ℝ → State}
    (hv : ∀ n, Tendsto (fun μ => ‖(v μ).ψ n‖) atTop (𝓝 0))
    {w : ℕ → ℂ} (hw : Summable (fun n => ‖w n‖^2)) :
    Tendsto (fun μ => ∑' n, conj (w n) * (v μ).ψ n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tendsto_sum_nat_add (fun n => ‖w n‖^2)).sqrt
  rw [Real.sqrt_zero] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  have hhead : Tendsto (fun μ => ∑ n ∈ Finset.range N, ‖w n‖ * ‖(v μ).ψ n‖)
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range N) (fun n _ => (hv n).const_mul ‖w n‖)
  filter_upwards [hhead.eventually (gt_mem_nhds (half_pos hε))] with μ hμ
  have hs := pairing_summable (v μ) hw
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm hs) ?_
  rw [← hs.sum_add_tsum_nat_add N]
  simp only [norm_mul, Complex.norm_conj]
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) ((add_lt_add hμ hN).trans_eq (add_halves ε))
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun k => ?_)
  refine (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range k)
    (fun n => ‖w (n + N)‖) (fun n => ‖(v μ).ψ (n + N)‖)).trans ?_
  have h1 := (v μ).unit.summable.sum_add_tsum_nat_add N
  rw [(v μ).unit.tsum_eq] at h1
  have hb : (∑' n, ‖(v μ).ψ (n + N)‖ ^ 2) ≤ 1 := by
    exact h1 ▸ le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_).trans ?_
  · apply Real.sqrt_le_one.mpr
    exact (((summable_nat_add_iff N).mpr (v μ).unit.summable).sum_le_tsum _
      (fun _ _ => sq_nonneg _)).trans hb
  · exact Real.sqrt_le_sqrt (((summable_nat_add_iff N).mpr hw).sum_le_tsum _
      (fun _ _ => sq_nonneg _))

/-- The four conclusions of Proposition 3(d), for any choice of complex
ground states at sufficiently large chemical potentials. -/
theorem high_density {v : ℝ → State} (hJ : 0 < J)
    (h : ∀ᶠ μ in atTop, Minimizes J μ (v μ)) :
    (fun μ => (v μ).radius) ~[atTop] Real.sqrt ∧
    (fun μ => density (v μ)) ~[atTop] (fun μ => μ) ∧
    (∀ w : ℕ → ℂ, Summable (fun n => ‖w n‖^2) →
      Tendsto (fun μ => ∑' n, conj (w n) * (v μ).ψ n) atTop (𝓝 0)) ∧
    Tendsto (fun μ => (v μ).radius^2/density (v μ)) atTop (𝓝 1) := by
  obtain ⟨_,_,hr,ha,hf⟩ := scalar_limits hJ h
  refine ⟨(isEquivalent_iff_tendsto_one ?_).mpr ha, (isEquivalent_iff_tendsto_one ?_).mpr hr,
    fun _ hw => weak_of_coordinates (coordinates hJ h) hw, hf⟩
  · exact (eventually_gt_atTop 0).mono fun _ hμ => (Real.sqrt_pos.mpr hμ).ne'
  · exact (eventually_gt_atTop 0).mono fun _ hμ => hμ.ne'

/-- Such families exist for every fixed positive hopping. -/
theorem minimizing_family (hJ : 0 < J) :
    ∃ v : ℝ → State, ∀ μ, Minimizes J μ (v μ) :=
  Classical.axiomOfChoice (fun μ => Attainment.ground_state hJ.le μ)

end Gutzwiller.High
