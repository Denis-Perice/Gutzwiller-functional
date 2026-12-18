import Proposition3.CoherentLimit
import Proposition3.StrongLimits
import Proposition3.AtomicRay
import Proposition3.Low
import Proposition3.High

/-!
# Proposition 3. Ground-state limits

`φ₀ J μ` is the unique nonnegative minimizer from Theorem 1(a).
`vector` embeds its occupation coefficients in complex ℓ². Parts (a)–(c)
use the norm topology. Part (d) tests against every vector in that space.
For J, μ > 0, positivity of the density follows from `Low.fraction_bound`.
-/

open Filter Topology Asymptotics
open scoped InnerProductSpace
namespace Gutzwiller.Proposition3
open State Phase Spectral

variable {J μ : ℝ}

/-- (a) The coherent state has amplitude √μ, see `Coherent.state_apply`. -/
theorem part_a (hμ : 0 < μ) :
    Tendsto (fun J => (vector (φ₀ J μ), α₀ J μ, ρ₀ J μ, α₀ J μ ^ 2 / ρ₀ J μ))
      atTop (𝓝 (vector (Coherent.state μ hμ.le), Real.sqrt μ, μ, 1)) := by
  have hp := eventually_gt_atTop (0 : ℝ)
  have h := CoherentLimit.coherent_limit (l := atTop) (j := fun J : ℝ => J) (x := fun J => φ₀ J μ)
    hμ tendsto_id (hp.mono fun _ hj => (φ₀_spec hj).2)
  have hv : Tendsto (fun J => vector (φ₀ J μ)) atTop (𝓝 (vector (Coherent.state μ hμ.le))) :=
    strong_of_amplitudes (x := fun J => φ₀ J μ) (a := fun n => Real.sqrt (Coherent.prob μ n))
      (hp.mono fun _ hj => (φ₀_spec hj).1) (fun _ => rfl) h.modulus
  exact hv.prodMk_nhds (h.response.prodMk_nhds (h.occupation.prodMk_nhds h.fraction))

/-- (b) Approach to the Mott boundary at fixed nonintegral μ > 0. -/
theorem part_b (hμ : 0 < μ) (hi : Critical.NotInteger μ) :
    Tendsto (fun J => (vector (φ₀ J μ), α₀ J μ, ρ₀ J μ, α₀ J μ ^ 2 / ρ₀ J μ))
      (𝓝[>] (Jc μ)) (𝓝 (vector (number ⌈μ⌉₊), 0, (⌈μ⌉₊ : ℝ), 0)) := by
  have hc := (Critical.boundary_geometry hμ hi).1
  have hj : Tendsto (fun J : ℝ => J) (𝓝[>] (Jc μ)) (𝓝 (Jc μ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := hj.eventually_const_lt hc
  obtain ⟨hs, ha, hr, hf⟩ := mott_limit (m := fun _ : ℝ => μ) (x := fun J => φ₀ J μ)
    hc hμ le_rfl hj tendsto_const_nhds (hp.mono fun _ h => (φ₀_spec h).2)
  have hv := strong_number (x := fun J => φ₀ J μ) (hp.mono fun _ h => (φ₀_spec h).1) hs
  exact hv.prodMk_nhds (ha.prodMk_nhds (hr.prodMk_nhds hf))

/-- (b) Atomic rays μ = n + sJ. The interval is (0, 2] for n = 0 and
[−n, n+2] for n ≥ 1. In both cases `Rays.weight_bounds` gives n+p > 0. -/
theorem part_b_ray (n : ℕ) (s : ℝ) (hs : Rays.Admissible n s) :
    let p := ((n : ℝ) + s) / (2 * ((n : ℝ) + 1))
    Tendsto (fun J => (vector (φ₀ J (n+s*J)), α₀ J (n+s*J), ρ₀ J (n+s*J),
      α₀ J (n+s*J) ^ 2 / ρ₀ J (n+s*J))) (𝓝[>] 0)
      (𝓝 ((Real.sqrt (1-p) : ℂ) • vector (number n) +
          (Real.sqrt p : ℂ) • vector (number (n+1)),
        Real.sqrt (((n : ℝ)+1)*p*(1-p)), (n : ℝ)+p, ((n : ℝ)+1)*p*(1-p)/((n : ℝ)+p))) := by
  intro p
  let x := fun J : ℝ => φ₀ J (n+s*J)
  have h := atomic_ray_limit (u := x) hs (fun _ hj => (φ₀_spec hj).2)
  have hx : ∀ᶠ J in 𝓝[>] (0 : ℝ), Nonnegative (x J) := by
    filter_upwards [self_mem_nhdsWithin] with J hJ
    exact (φ₀_spec (J := J) (μ := n+s*J) hJ).1
  refine Tendsto.prodMk_nhds ?_ h.snd_nhds
  refine strong_of_amplitudes (a := Rays.pair n p) hx ?_ h.fst_nhds
  intro k
  change (Real.sqrt (1-p) : ℂ) * (number n).ψ k +
      (Real.sqrt p : ℂ) * (number (n+1)).ψ k = (Rays.pair n p k : ℂ)
  by_cases hk : k = n <;> by_cases hl : k = n+1 <;> simp [number, Rays.pair, hk, hl]

/-- (c) Low density at fixed positive hopping. -/
theorem part_c (hJ : 0 < J) :
    Tendsto (fun μ => (vector (φ₀ J μ), α₀ J μ, ρ₀ J μ, α₀ J μ ^ 2 / ρ₀ J μ))
      (𝓝[>] 0) (𝓝 (vector (number 0), 0, 0, 1)) := by
  obtain ⟨hs, ha, hr, hf⟩ := Low.low_density_limits (u := φ₀ J) hJ
    (Eventually.of_forall fun _ => (φ₀_spec hJ).2)
  have hv := strong_number (x := φ₀ J) (Eventually.of_forall fun _ => (φ₀_spec hJ).1) hs
  exact hv.prodMk_nhds (ha.prodMk_nhds (hr.prodMk_nhds hf))

/-- (d) High density at fixed positive hopping, with weak convergence to zero. -/
theorem part_d (hJ : 0 < J) :
    (fun μ => α₀ J μ) ~[atTop] Real.sqrt ∧
    (fun μ => ρ₀ J μ) ~[atTop] (fun μ => μ) ∧
    (∀ w : H, Tendsto (fun μ => ⟪w, vector (φ₀ J μ)⟫_ℂ) atTop (𝓝 0)) ∧
    Tendsto (fun μ => α₀ J μ ^ 2 / ρ₀ J μ) atTop (𝓝 1) := by
  obtain ⟨ha, hr, hw, hf⟩ := High.high_density (v := φ₀ J) hJ
    (Eventually.of_forall fun _ => (φ₀_spec hJ).2)
  refine ⟨ha, hr, fun w => ?_, hf⟩
  apply (hw (fun n => w n) (squares w).summable).congr'
  apply Eventually.of_forall
  intro μ
  apply HasSum.tsum_eq
  apply (lp.hasSum_inner (𝕜 := ℂ) w (vector (φ₀ J μ))).congr_fun
  intro n
  simp only [RCLike.inner_apply]
  exact mul_comm _ _

end Gutzwiller.Proposition3
