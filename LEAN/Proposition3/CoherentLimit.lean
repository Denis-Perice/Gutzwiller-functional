import Proposition3.Boundary
import Theorem1ABCD.GroundState

/-!
# Large-hopping coherent-state limit

Proposition 3(a) at fixed positive chemical potential, for minimizers
of the full complex variational problem. The comparison with a coherent
trial state controls both moments and the kinetic defect. Its coordinate
squares identify all compactness limits. Neither uniqueness nor the
fixed-point characterization is assumed.
-/

open Filter Topology
namespace Gutzwiller.CoherentLimit
noncomputable section
open Coercivity LinearData Attainment State Real

variable {μ J : ℝ} {u : State}

/-- Density minus squared order parameter. -/
def defect (v : State) : ℝ := density v - v.radius ^ 2

/-- Each coordinate of the annihilation residual is controlled by
the full kinetic defect, without a choice of complex phase. -/
theorem residual (hJ : 0 < J) (hu : Minimizes J μ u) (n : ℕ) :
    (√((n:ℝ)+1) * ‖u.ψ (n+1)‖ - u.radius * ‖u.ψ n‖)^2 ≤ defect u := by
  have hm := modulus_moments hJ hu
  have hs : HasSum (fun k : ℕ =>
      (√((k:ℝ)+1) * ‖u.ψ (k+1)‖ - u.radius * ‖u.ψ k‖)^2) (defect u) := by
    have H := ((shifted_density u).sub (hm.response.mul_left (2*u.radius))).add
      (hm.prob.mul_left (u.radius^2))
    rw [show density u - 2 * u.radius * u.radius + u.radius^2 * 1 = defect u
      by unfold defect; ring] at H
    apply H.congr_fun
    intro k
    rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  exact (hs.summable.le_tsum n (fun i _ => sq_nonneg _)).trans_eq hs.tsum_eq

/-- The trial has exact energy -μ²/2. Completing the square gives an
explicit O(1/J) bound for the defect uniformly in the minimizer. -/
theorem comparison (hJ : 0 < J) (hμ : 0 ≤ μ) (hu : Minimizes J μ u) :
    q u + 2 * J * defect u ≤ (2*μ+1) * density u - μ^2 ∧
    defect u ≤ ((4*μ+1)/8) / J := by
  obtain ⟨v,hv⟩ := Coherent.trial J μ hμ
  have h := hu v
  rw [hv, ← scalar_energy, Tail.energy] at h
  have hq : density u ^ 2 ≤ q u := (Tail.moment_bounds (modulus_moments hJ hu)).2.2
  change q u / 2 - (μ - J + 1/2) * density u - J * u.radius^2 ≤ -(μ^2)/2 at h
  unfold defect
  refine ⟨by linarith only [h], (le_div_iff₀ hJ).mpr ?_⟩
  linarith only [h, hq, sq_nonneg (density u - (μ + 1/2))]

/-- Equality in the annihilation recurrence identifies the normalized
Poisson weights. The recursion also covers zero density. -/
theorem poisson (h : ∀ n : ℕ,
    √((n:ℝ)+1) * ‖u.ψ (n+1)‖ = u.radius * ‖u.ψ n‖)
    (hd : density u = u.radius^2) :
    (∀ n, ‖u.ψ n‖ ^ 2 = Coherent.prob (density u) n) ∧
    q u = density u ^ 2 + density u := by
  have hr (n : ℕ) : ((n:ℝ)+1) * ‖u.ψ (n+1)‖^2 = density u * ‖u.ψ n‖^2 := by
    have H := congrArg (fun x : ℝ => x^2) (h n)
    simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1), hd] using H
  have raw (n : ℕ) : ‖u.ψ n‖ ^ 2 = ‖u.ψ 0‖ ^ 2 * Coherent.raw (density u) n := by
    induction n with
    | zero => simp [Coherent.raw]
    | succ k ih =>
      apply mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
      rw [hr, ih, Coherent.raw, Coherent.raw, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, pow_succ]
      have hp : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
      field_simp
      ring
  have norm : ‖u.ψ 0‖^2 * Coherent.Z (density u) = 1 := by
    apply ((Coherent.raw_summable (density u)).hasSum.mul_left (‖u.ψ 0‖^2)).unique
    exact u.unit.congr_fun (fun n => (raw n).symm)
  have he (n : ℕ) : ‖u.ψ n‖ ^ 2 = Coherent.prob (density u) n := by
    rw [raw, Coherent.prob]
    apply (eq_div_iff (Coherent.Z_pos (density_nonneg u)).ne').mpr
    rw [mul_right_comm, norm, one_mul]
  refine ⟨he, u.moment.hasSum.unique ?_⟩
  exact (Coherent.second (density_nonneg u)).congr_fun fun n => by rw [he]

/-- Squared ℓ² distance to the normalized coherent amplitudes. -/
def distSq (μ : ℝ) (v : State) : ℝ :=
  ∑' n, (‖v.ψ n‖ - √(Coherent.prob μ n)) ^ 2

theorem distSq_bound {v : State}
    (h : ∀ n, ‖u.ψ n‖ ^ 2 = Coherent.prob μ n)
    (hs : Summable (Compactness.mass (v.ψ - u.ψ))) :
    Summable (fun n => (‖v.ψ n‖ - √(Coherent.prob μ n)) ^ 2) ∧
    distSq μ v ≤ ∑' n, Compactness.mass (v.ψ - u.ψ) n := by
  have b (n : ℕ) : (‖v.ψ n‖ - √(Coherent.prob μ n))^2 ≤
      Compactness.mass (v.ψ - u.ψ) n := by
    rw [← h, Real.sqrt_sq (norm_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have hsum := hs.of_nonneg_of_le (fun n => sq_nonneg _) b
  exact ⟨hsum, hsum.tsum_le_tsum b hs⟩

/-- The distance is a convergent series for every state, independently
of minimality. It is the distance from the coherent trial after taking
occupation amplitudes. -/
theorem distSq_series (hμ : 0 ≤ μ) (v : State) :
    HasSum (fun n => (‖v.ψ n‖ - ‖(Coherent.state μ hμ).ψ n‖)^2) (distSq μ v) := by
  have b : Summable (fun n => (‖v.ψ n‖ - √(Coherent.prob μ n))^2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_
      (v.unit.summable.add (Coherent.prob_sum hμ).summable)
    intro n
    rw [sub_sq, Real.sq_sqrt (Coherent.prob_nonneg hμ n)]
    exact add_le_add (sub_le_self _ (by positivity)) le_rfl
  apply b.hasSum.congr_fun
  intro n
  simp [Coherent.state, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

section Sequence
variable {j : ℕ → ℝ} {x : ℕ → State}

/-- The defect bound forces the limiting annihilation equation.
The trial inequality then selects μ from the possible Poisson means. -/
private theorem identify (hμ : 0 ≤ μ)
    (hj : Tendsto j atTop atTop) (hp : ∀ i, 0 < j i)
    (hx : ∀ i, Minimizes (j i) μ (x i))
    (hk : ∀ n, Tendsto (fun i => (x i).ψ n) atTop (𝓝 (u.ψ n)))
    (ha : Tendsto (fun i => (x i).radius) atTop (𝓝 u.radius))
    (hr : Tendsto (fun i => density (x i)) atTop (𝓝 (density u)))
    (hl : ∀ a, a < q u → ∀ᶠ i in atTop, a < q (x i)) :
    (∀ n, ‖u.ψ n‖ ^ 2 = Coherent.prob μ n) ∧
    density u = μ ∧ u.radius = √μ ∧ q u = μ^2 + μ := by
  have hh (i : ℕ) := comparison (hp i) hμ (hx i)
  have hz : Tendsto (fun i => defect (x i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => kinetic_nonneg (x i)) (fun i => (hh i).2)
    exact tendsto_const_nhds.div_atTop hj
  have he : density u = u.radius^2 := by
    exact sub_eq_zero.mp (tendsto_nhds_unique (hr.sub (ha.pow 2)) hz)
  have hrec (n : ℕ) : √((n:ℝ)+1) * ‖u.ψ (n+1)‖ = u.radius * ‖u.ψ n‖ := by
    have H := ((((hk (n+1)).norm.const_mul √((n:ℝ)+1)).sub
      (ha.mul (hk n).norm)).pow 2)
    have hle := le_of_tendsto_of_tendsto' H hz (fun i => residual (hp i) (hx i) n)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  obtain ⟨hw, hq⟩ := poisson hrec he
  have hlim : q u ≤ (2*μ+1)*density u - μ^2 := by
    by_contra! h
    obtain ⟨a, h1, h2⟩ := exists_between h
    obtain ⟨i, hi, hi'⟩ := ((hl a h2).and
      (((hr.const_mul (2*μ+1)).sub_const (μ^2)).eventually_lt_const h1)).exists
    have hnon := mul_nonneg (show 0 ≤ 2*j i by linarith [hp i]) (kinetic_nonneg (x i))
    change 0 ≤ 2*j i * defect (x i) at hnon
    linarith only [hi, hi', (hh i).1, hnon]
  have hρ : density u = μ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith only [hlim, hq]) (sq_nonneg _)))
  rw [hρ] at hw hq he
  have he' : u.radius = √μ := by rw [he, Real.sqrt_sq (show 0 ≤ u.radius from norm_nonneg _)]
  exact ⟨hw, hρ, he', hq⟩

/-- Along a compactness subsequence the upper bound also gives
convergence of the second moment. -/
private theorem extract (hμ : 0 ≤ μ) (hj : Tendsto j atTop atTop)
    (hx : ∀ᶠ i in atTop, Minimizes (j i) μ (x i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => (distSq μ (x (φ i)), density (x (φ i)),
        (x (φ i)).radius, q (x (φ i)))) atTop (𝓝 (0, μ, √μ, μ^2+μ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hj.eventually (eventually_gt_atTop 0)).and hx)
  have b (i : ℕ) : Compactness.State (4*(μ+1/2)^2) (x (i+N)).ψ := by
    obtain ⟨hp,hu⟩ := hN (i+N) (Nat.le_add_left N i)
    exact ⟨(x (i+N)).unit, (x (i+N)).moment, Boundary.moment_bound hp.le hu⟩
  obtain ⟨σ, w, hσ, hw, hk, hs, _, hr, ha, hl⟩ := Compactness.compactness b
  let φ (i : ℕ) := σ i + N
  let v : State := ⟨w, hw.normalized, hw.finite⟩
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hσ h) N
  have hp (i : ℕ) : 0 < j (φ i) := (hN _ (Nat.le_add_left N (σ i))).1
  have hu (i : ℕ) : Minimizes (j (φ i)) μ (x (φ i)) :=
    (hN _ (Nat.le_add_left N (σ i))).2
  have hf : Tendsto (fun i => (x (φ i)).field) atTop (𝓝 v.field) := by
    change Tendsto (fun i => Compactness.alpha (x (φ i)).ψ) atTop
      (𝓝 (Compactness.alpha v.ψ)) at ha
    simpa only [field_eq] using ha
  have hm : Tendsto (fun i => (x (φ i)).radius) atTop (𝓝 v.radius) := hf.norm
  change Tendsto (fun i => density (x (φ i))) atTop (𝓝 (density v)) at hr
  obtain ⟨hv, hρ, he, hq⟩ := identify (u := v) (x := fun i => x (φ i))
    hμ (hj.comp hφ.tendsto_atTop) hp hu hk hm hr hl
  rw [hρ] at hr
  rw [he] at hm
  have hd : Tendsto (fun i => distSq μ (x (φ i))) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => tsum_nonneg fun n => sq_nonneg _) ?_ hs
    intro i
    exact (distSq_bound (v := x (φ i)) hv ((b (σ i)).distances hw).1).2
  have hq' : Tendsto (fun i => q (x (φ i))) atTop (𝓝 (μ^2 + μ)) := by
    refine tendsto_order.mpr ⟨fun a ha => hl a (ha.trans_eq hq.symm), ?_⟩
    intro a ha'
    have h := (hr.const_mul (2*μ+1)).sub_const (μ^2)
    rw [show (2*μ+1)*μ - μ^2 = μ^2 + μ by ring] at h
    filter_upwards [h.eventually_lt_const ha'] with i hi
    have hupp := (comparison (hp i) hμ (hu i)).1
    have h0 : 0 ≤ 2*j (φ i)*defect (x (φ i)) :=
      mul_nonneg (by linarith [hp i]) (kinetic_nonneg _)
    linarith only [hupp, hi, h0]
  exact ⟨φ, hφ, hd.prodMk_nhds (hr.prodMk_nhds (hm.prodMk_nhds hq'))⟩

end Sequence

variable {ι : Type*} {l : Filter ι} {j : ι → ℝ} {x : ι → State}

/-- All limits refer to the same arbitrary family of complex minimizers.
The first field is convergence of the nonnegative representative in ℓ². -/
structure Limits (μ : ℝ) (j : ι → ℝ) (x : ι → State) (l : Filter ι) : Prop where
  modulus : Tendsto (fun i => distSq μ (x i)) l (𝓝 0)
  occupation : Tendsto (fun i => density (x i)) l (𝓝 μ)
  response : Tendsto (fun i => (x i).radius) l (𝓝 √μ)
  fraction : Tendsto (fun i => (x i).radius^2 / density (x i)) l (𝓝 1)
  second : Tendsto (fun i => q (x i)) l (𝓝 (μ^2 + μ))
  kinetic : Tendsto (fun i => j i * defect (x i)) l (𝓝 0)
  minimum : Tendsto (fun i => energy (j i) μ (x i)) l (𝓝 (-(μ^2)/2))

/-- Proposition 3(a), also for eventually selected minimizers and paths
indexed by any countably generated filter. -/
theorem coherent_limit [l.IsCountablyGenerated] (hμ : 0 < μ)
    (hj : Tendsto j l atTop) (hx : ∀ᶠ i in l, Minimizes (j i) μ (x i)) :
    Limits μ j x l := by
  have h : Tendsto (fun i => (distSq μ (x i), density (x i), (x i).radius, q (x i)))
      l (𝓝 (0, μ, √μ, μ^2+μ)) := by
    apply tendsto_of_subseq_tendsto
    intro s hs
    obtain ⟨φ, _, ht⟩ := extract (x := x ∘ s) hμ.le (hj.comp hs) (hs.eventually hx)
    exact ⟨φ, ht⟩
  have hr := h.snd_nhds.fst_nhds
  have ha := h.snd_nhds.snd_nhds.fst_nhds
  have hq := h.snd_nhds.snd_nhds.snd_nhds
  have ht : Tendsto (fun i => j i * defect (x i)) l (𝓝 0) := by
    have hu := ((((hr.const_mul (2*μ+1)).sub_const (μ^2)).sub hq).div_const 2)
    rw [show ((2*μ+1)*μ - μ^2 - (μ^2+μ))/2 = 0 by ring] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hj.eventually (eventually_ge_atTop 0)] with i hi
      exact mul_nonneg hi (kinetic_nonneg _)
    · filter_upwards [hj.eventually (eventually_gt_atTop 0), hx] with i hi hi'
      linarith only [(comparison hi hμ.le hi').1]
  refine ⟨h.fst_nhds, hr, ha, ?_, hq, ht, ?_⟩
  · simpa only [Real.sq_sqrt hμ.le, div_self hμ.ne'] using (ha.pow 2).div hr hμ.ne'
  · have H := ((hq.div_const 2).sub (hr.const_mul (μ+1/2))).add ht
    rw [show (μ^2+μ)/2 - (μ+1/2)*μ + 0 = -(μ^2)/2 by ring] at H
    refine H.congr' (Eventually.of_forall fun i => ?_)
    change q (x i)/2 - (μ+1/2)*density (x i) + j i * defect (x i) = energy (j i) μ (x i)
    rw [← scalar_energy]
    change q (x i)/2 - (μ+1/2)*density (x i) + j i * defect (x i) =
      Tail.energy (j i) μ (x i).radius (density (x i)) (q (x i))
    unfold defect Tail.energy
    ring

/-- After a single global phase and a number rotation, the original
complex vectors converge in ℓ² to Coherent.state μ hμ.le. -/
theorem aligned_limit [l.IsCountablyGenerated] (hμ : 0 < μ)
    (hj : Tendsto j l atTop) (hx : ∀ᶠ i in l, Minimizes (j i) μ (x i)) :
    ∃ a b : ι → ℂ, (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
      Tendsto (fun i => ∑' n,
        ‖a i * (b i)^n * (x i).ψ n - (Coherent.state μ hμ.le).ψ n‖^2) l (𝓝 0) := by
  have H := coherent_limit hμ hj hx
  let P (i : ι) := 0 < j i ∧ Minimizes (j i) μ (x i)
  have hp : ∀ᶠ i in l, P i := (hj.eventually (eventually_gt_atTop 0)).and hx
  have choose_phases (i : ι) : ∃ a b : ℂ, (‖a‖ = 1 ∧ ‖b‖ = 1) ∧
      (P i → ∀ n : ℕ, (x i).modulus.ψ n = a * b^n * (x i).ψ n) := by
    by_cases h : P i
    · obtain ⟨a,b,ha,hb,h'⟩ := (all_minimizers h.1 h.2 _).mp (modulus_minimizes h.1.le h.2)
      exact ⟨a,b,⟨ha,hb⟩,fun _ => h'⟩
    · exact ⟨1,1,⟨norm_one,norm_one⟩,fun hh => (h hh).elim⟩
  choose a b hab he using choose_phases
  refine ⟨a,b,hab,H.modulus.congr' ?_⟩
  filter_upwards [hp] with i hi
  apply tsum_congr
  intro n
  rw [← he i hi n]
  simp only [modulus, Coherent.state, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

end
end Gutzwiller.CoherentLimit
