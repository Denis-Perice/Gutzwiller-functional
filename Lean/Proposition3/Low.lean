import Theorem1ABCD.GroundState
import Proposition3.Boundary
import Proposition3.Density

/-!
# Low-density limit for complex minimizers

Proposition 3(c). As in the paper, compactness and Theorem 1(c) identify
the limit at μ = 0. The coherent trial then controls the condensate fraction.
-/

open Filter Topology
namespace Gutzwiller.Low
open State Coercivity LinearData Attainment Boundary

variable {J μ : ℝ} {u : State}

/-- Coherent comparison for the actual untruncated energy. -/
theorem comparison (hμ : 0 ≤ μ) (hu : Minimizes J μ u) :
    J * (density u - u.radius ^ 2) + (q u - density u) / 2 ≤
      μ * density u - μ^2/2 := by
  obtain ⟨v, hv⟩ := Coherent.trial J μ hμ
  have he := (hu v).trans_eq hv
  rw [← scalar_energy, Tail.energy] at he
  change J * (density u - u.radius ^ 2) + (second u - density u) / 2 ≤ _
  linarith

/-- Positive density justifies the division in the condensate fraction. -/
theorem fraction_bound (hJ : 0 < J) (hμ : 0 < μ) (hu : Minimizes J μ u) :
    μ/2 ≤ density u ∧ 0 < density u ∧
    0 ≤ 1 - u.radius^2 / density u ∧ 1 - u.radius^2 / density u ≤ μ/J := by
  have hq : 0 ≤ q u - density u := by
    apply sub_nonneg.mpr (u.firstMoment.tsum_le_tsum ?_ u.moment)
    intro n
    gcongr
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have he := comparison hμ.le hu
  have hkin := kinetic_nonneg u
  have hl : μ/2 ≤ density u := by
    apply le_of_mul_le_mul_left _ hμ
    linarith only [he, hq, mul_nonneg hJ.le hkin]
  have hp : 0 < density u := (half_pos hμ).trans_le hl
  refine ⟨hl, hp, ?_⟩
  rw [← div_self hp.ne', ← sub_div]
  refine ⟨div_nonneg hkin hp.le, (div_le_div_iff₀ hp hJ).mpr ?_⟩
  linarith only [he, hq, sq_nonneg μ]

variable {ι : Type*} {l : Filter ι} {j m : ι → ℝ} {x : ι → State}

/-- Approach to the vacuum from either side. No sign requirement on the
nearby chemical potentials is needed for the state or its moments. -/
theorem vacuum_limit [l.IsCountablyGenerated]
    (hJ : 0 < J) (hj : Tendsto j l (𝓝 J)) (hm : Tendsto m l (𝓝 0))
    (hx : ∀ᶠ i in l, Minimizes (j i) (m i) (x i)) :
    NumberLimit x l 0 ∧ Tendsto (fun i => (x i).radius) l (𝓝 0) ∧
    Tendsto (fun i => density (x i)) l (𝓝 0) ∧ Tendsto (fun i => q (x i)) l (𝓝 0) := by
  obtain ⟨ha, hr, hq, hk⟩ := atomic_observables hJ (μ := 0)
    (fun h => (lt_irrefl _) h.1) (conclusions hJ) hj hm hx
  rw [(Phase.vacuum hJ (le_refl (0 : ℝ))).1] at hr hq hk
  norm_num at hr hq
  exact ⟨number_limit hk (by simpa using hq), ha, hr, hq⟩

/-- Joint version of Proposition 3(c). Approaching through positive
chemical potentials is essential for the condensate fraction. -/
theorem joint_limit [l.IsCountablyGenerated]
    (hJ : 0 < J) (hj : Tendsto j l (𝓝 J)) (hm : Tendsto m l (𝓝[>] 0))
    (hx : ∀ᶠ i in l, Minimizes (j i) (m i) (x i)) :
    NumberLimit x l 0 ∧ Tendsto (fun i => (x i).radius) l (𝓝 0) ∧
    Tendsto (fun i => density (x i)) l (𝓝 0) ∧
    Tendsto (fun i => (x i).radius ^ 2 / density (x i)) l (𝓝 1) := by
  obtain ⟨hm₀, hp⟩ := tendsto_nhdsWithin_iff.mp hm
  obtain ⟨hs, ha, hr, _⟩ := vacuum_limit hJ hj hm₀ hx
  have hb : ∀ᶠ i in l, 0 ≤ 1 - (x i).radius ^ 2 / density (x i) ∧
      1 - (x i).radius ^ 2 / density (x i) ≤ m i / j i := by
    filter_upwards [hx, hj.eventually_const_lt hJ, hp] with i hi hji hmi
    exact (fraction_bound hji hmi hi).2.2
  have hg : Tendsto (fun i => 1 - (x i).radius ^ 2 / density (x i)) l (𝓝 0) :=
    squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
      (by simpa using hm₀.div hj hJ.ne')
  exact ⟨hs, ha, hr, by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hg⟩

/-- Proposition 3(c) at fixed positive hopping, for any choice of
minimizers near zero. Such minimizers exist by Attainment.ground_state. -/
theorem low_density_limits {u : ℝ → State} (hJ : 0 < J)
    (hu : ∀ᶠ μ in Density.low, Minimizes J μ (u μ)) :
    NumberLimit u Density.low 0 ∧ Tendsto (fun μ => (u μ).radius) Density.low (𝓝 0) ∧
    Tendsto (fun μ => density (u μ)) Density.low (𝓝 0) ∧
    Tendsto (fun μ => (u μ).radius ^ 2 / density (u μ)) Density.low (𝓝 1) :=
  joint_limit hJ tendsto_const_nhds tendsto_id hu

/-- A nonnegative minimizing family realizing all four limits. This
existence statement takes only positive hopping as a hypothesis. -/
theorem attained (hJ : 0 < J) :
    ∃ u : ℝ → State, (∀ μ, Nonnegative (u μ) ∧ Minimizes J μ (u μ)) ∧
      Tendsto (fun μ => ∑' n, ‖(u μ).ψ n - (number 0).ψ n‖^2) Density.low (𝓝 0) ∧
      Tendsto (fun μ => (u μ).radius) Density.low (𝓝 0) ∧
      Tendsto (fun μ => density (u μ)) Density.low (𝓝 0) ∧
      Tendsto (fun μ => (u μ).radius ^ 2 / density (u μ)) Density.low (𝓝 1) := by
  let u := φ₀ J
  have hu (μ : ℝ) : Nonnegative (u μ) ∧ Minimizes J μ (u μ) := φ₀_spec hJ
  obtain ⟨hs, ha, hr, hf⟩ := low_density_limits hJ
    (Eventually.of_forall fun μ => (hu μ).2)
  refine ⟨u, hu, hs.modulus.congr' (Eventually.of_forall ?_), ha, hr, hf⟩
  intro μ
  have h₀ : Nonnegative (number 0) := by
    intro n
    by_cases h : n = 0 <;> simp [number, h]
  apply tsum_congr
  intro n
  conv => rhs; rw [(hu μ).1 n, h₀ n, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Gutzwiller.Low
