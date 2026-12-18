import Theorem1ABCD.Minimization.MinimizerTail
import Proposition3.Rays

/-! No assumption on response functions or uniqueness is needed here. -/

open Filter Topology
namespace Gutzwiller
open State Coercivity LinearData
noncomputable section

theorem real_trial {v : ℕ → ℝ} {a r w : ℝ}
    (hv : Tail.Moments v a r w) (J μ : ℝ) :
    ∃ z : State, energy J μ z = Tail.energy J μ a r w := by
  let z : State := {
    ψ := fun n => ↑(v n)
    unit := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hv.prob
    moment := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hv.second.summable }
  have hz (n : ℕ) : ‖z.ψ n‖ ^ 2 = v n ^ 2 := by
    simp [z,Real.norm_eq_abs]
  have h1 : density z = r := by simpa only [density,hz] using hv.first.tsum_eq
  have h2 : second z = w := by
    simpa only [second, Attainment.q, Compactness.second, Compactness.mass, hz] using hv.second.tsum_eq
  have ht : z.field = (a:ℂ) := by
    rw [field,← hv.response.tsum_eq, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [z,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  refine ⟨z,?_⟩
  rw [← scalar_energy,h1,h2,Tail.energy,Tail.energy,radius,ht,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

theorem real_minimizer {J μ : ℝ} (hJ : 0 < J) {u : State} (hu : Minimizes J μ u) :
    Rays.Minimizer J μ (fun n => ‖u.ψ n‖) u.radius (density u) (second u) := by
  refine ⟨modulus_moments hJ hu, fun v a r w hv => ?_⟩
  obtain ⟨z,hz⟩ := real_trial hv J μ
  rw [scalar_energy, ← hz]
  exact hu z

/-- All four ray limits for actual minimizers in the occupation basis,
after choosing the nonnegative representative. -/
theorem atomic_ray {n : ℕ} {s : ℝ} {j : ℕ → ℝ} {u : ℕ → State}
    (hs : Rays.Admissible n s) (hj : Tendsto j atTop (𝓝 0)) (hpos : ∀ i, 0 < j i)
    (hu : ∀ i, Minimizes (j i) (n+s*j i) (u i)) :
    let p := Rays.weight n s
    Tendsto (fun i => ∑' k, (‖(u i).ψ k‖ - Rays.pair n p k)^2) atTop (𝓝 0) ∧
    Tendsto (fun i => (u i).radius) atTop (𝓝 (Rays.order n p)) ∧
    Tendsto (fun i => density (u i)) atTop (𝓝 ((n:ℝ)+p)) ∧
    Tendsto (fun i => (u i).radius^2 / density (u i)) atTop
      (𝓝 (((n:ℝ)+1)*p*(1-p)/((n:ℝ)+p))) :=
  Rays.ray_limits hs hj hpos (fun i => real_minimizer (hpos i) (hu i))

/-- Proposition 3(b) along μ = n + sJ as J ↓ 0. The first entry
is the squared ℓ² distance to the two-state limit, in the nonnegative gauge. -/
theorem atomic_ray_limit {n : ℕ} {s : ℝ} {u : ℝ → State}
    (hs : Rays.Admissible n s) (hu : ∀ J > 0, Minimizes J (n+s*J) (u J)) :
    let p := Rays.weight n s
    Tendsto (fun J => (∑' k, (‖(u J).ψ k‖ - Rays.pair n p k)^2,
      (u J).radius, density (u J), (u J).radius^2 / density (u J))) (𝓝[>] 0)
      (𝓝 (0, Rays.order n p, (n:ℝ)+p, ((n:ℝ)+1)*p*(1-p)/((n:ℝ)+p))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro j hj
  obtain ⟨hj₀, hp⟩ := tendsto_nhdsWithin_iff.mp hj
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  -- Discard the finite prefix where the sequence need not be positive.
  apply (tendsto_add_atTop_iff_nat N).mp
  have hpos (i : ℕ) : 0 < j (i+N) := hN _ (Nat.le_add_left N i)
  obtain ⟨hd, ha, hr, hf⟩ := atomic_ray (u := fun i => u (j (i+N))) hs
    ((tendsto_add_atTop_iff_nat N).mpr hj₀) hpos (fun i => hu _ (hpos i))
  exact hd.prodMk_nhds (ha.prodMk_nhds (hr.prodMk_nhds hf))

end
end Gutzwiller
