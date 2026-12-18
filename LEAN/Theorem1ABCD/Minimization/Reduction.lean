import Theorem1ABCD.Minimization.Model
import Theorem1ABCD.LinearProblem.Coherent
import Theorem1ABCD.Minimization.MinimizerTail

/-!
# The nonlinear ground-state theorem

Theorem 1(a)–(d) follows from strict decay of the positive-source
susceptibility. GroundState.lean proves this input in `strict_decay` and gives
the canonical representative, scalar convexity and the fixed-point
identity at zero. The result below applies to all complex minimizers.
-/
open Set Filter Topology
namespace Gutzwiller
open Phase State LinearData

/-- Conclusions in the variables of the paper. All occupations and trial
states are untruncated. The two phase factors have independent arguments. -/
structure Conclusions (J μ : ℝ) : Prop where
  exists_minimum : ∃ u, Minimizes J μ u
  unique_orbit : ∀ u v, Minimizes J μ u → Minimizes J μ v → SameOrbit u v
  superfluid : ∀ u, Minimizes J μ u → (0 < u.radius ↔ 0 < μ ∧ Jc μ < J)
  self_consistent : ∀ u, Minimizes J μ u → 0 < u.radius → response J μ u.radius = u.radius
  atomic : ∀ u, Minimizes J μ u → u.radius = 0 →
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ n, u.ψ n = a * (number (n₀ J μ)).ψ n
  iterations : ∀ u, Minimizes J μ u → ∀ x : ℕ → ℝ, 0 < x 0 →
    (∀ i, x (i+1) = response J μ (x i)) →
    (Monotone x ∨ Antitone x) ∧ Tendsto x atTop (𝓝 u.radius)
  positive : ∀ u, Minimizes J μ u → 0 < u.radius → ∀ n, 0 < ‖u.ψ n‖
  tail : ∀ u, Minimizes J μ u → 0 < u.radius → ∀ n : ℕ,
    (∑' r : ℕ, ‖u.ψ (r+n)‖^2) ≤
      (⌈4*μ + 2 + 4*J*Real.sqrt (1 + 4*μ)⌉₊ : ℝ)^(3*n) / (n.factorial : ℝ)^3

theorem of_decay {J μ : ℝ} (hJ : 0 < J) (h : Decay J μ) : Conclusions J μ := by
  have H := data hJ h
  obtain ⟨minimum, orbit, phase⟩ := H.ground_state hJ
  refine ⟨minimum, orbit, fun u hu => (phase u hu).1,
    fun u hu => (phase u hu).2.1, fun u hu => (phase u hu).2.2.1,
    fun u hu => (phase u hu).2.2.2, ?_, ?_⟩
  · intro u hu hs
    exact H.positive_occupations hJ ((phase u hu).1.mp hs) hu
  · intro u hu hs
    have hc := (phase u hu).1.mp hs
    exact H.factorial_bound hJ hc hu (Coherent.trial J μ hc.1.le)

end Gutzwiller
