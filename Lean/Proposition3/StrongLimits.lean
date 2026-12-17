import Proposition3.Boundary
import Theorem1ABCD.GroundState
import Theorem1ABCD.LinearProblem.Spectral

/-! Convergence of the minimizers in the complex occupation space. -/

namespace Gutzwiller
open Filter Topology
open Phase State LinearData Coercivity
variable {μ : ℝ}

/-- Proposition 3(b) at positive hopping, including joint convergence. -/
theorem mott_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {j m : ι → ℝ} {x : ι → State} {J : ℝ}
    (hJ : 0 < J) (hμ : 0 < μ) (hc : J ≤ Jc μ)
    (hj : Tendsto j l (𝓝 J)) (hm : Tendsto m l (𝓝 μ))
    (hx : ∀ᶠ i in l, Minimizes (j i) (m i) (x i)) :
    Boundary.NumberLimit x l ⌈μ⌉₊ ∧
    Tendsto (fun i => (x i).radius) l (𝓝 0) ∧
    Tendsto (fun i => density (x i)) l (𝓝 (⌈μ⌉₊ : ℝ)) ∧
    Tendsto (fun i => (x i).radius^2 / density (x i)) l (𝓝 0) :=
  Boundary.mott_limits hJ hμ hc (conclusions hJ) hj hm hx

open Spectral

/-- Convert the estimates on real occupation amplitudes into convergence
of the nonnegative representatives in the norm of complex ℓ². -/
theorem strong_of_amplitudes {l : Filter ℝ} {x : ℝ → State} {y : H} {a : ℕ → ℝ}
    (hx : ∀ᶠ i in l, Nonnegative (x i)) (hy : ∀ n, y n = (a n : ℂ))
    (h : Tendsto (fun i => ∑' n, (‖(x i).ψ n‖ - a n)^2) l (𝓝 0)) :
    Tendsto (fun i => vector (x i)) l (𝓝 y) := by
  have hs : Tendsto (fun i => ‖vector (x i) - y‖^2) l (𝓝 0) := by
    apply h.congr'
    filter_upwards [hx] with i hi
    rw [← (squares (vector (x i) - y)).tsum_eq]
    apply tsum_congr
    intro n
    change (‖(x i).ψ n‖ - a n)^2 = ‖(x i).ψ n - y n‖^2
    conv => rhs; rw [hi n, hy n, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem strong_number {l : Filter ℝ} {x : ℝ → State} {k : ℕ}
    (hx : ∀ᶠ i in l, Nonnegative (x i)) (h : Boundary.NumberLimit x l k) :
    Tendsto (fun i => vector (x i)) l (𝓝 (vector (number k))) := by
  refine strong_of_amplitudes (a := fun n => ‖(number k).ψ n‖) hx ?_ h.modulus
  intro n
  change (number k).ψ n = (‖(number k).ψ n‖ : ℂ)
  by_cases hn : n = k <;> simp [number, hn]

end Gutzwiller
