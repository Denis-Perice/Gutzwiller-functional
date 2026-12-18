import Theorem1ABCD.Correlation.Differentiability
import Theorem1ABCD.Correlation.Conclusion
import Theorem1ABCD.Correlation.Rotation
import Theorem1ABCD.Correlation.Decomposition
import Theorem1ABCD.Minimization.Reduction
import Theorem1ABCD.Representative
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Filter Topology

namespace Gutzwiller

theorem smooth_branch {J μ : ℝ} (hj : 0 < J) : SmoothBranch J μ :=
  fun _ hr => Differentiability.bare_differentiable hj hr (family hj μ)
    (fun z hz => branch_minimum hj μ z hz.le)

open State Phase LinearData Attainment

/-- Strict decrease for the response obtained from the full complex variational problem. -/
theorem strict_decay {J μ : ℝ} (hj : 0 < J) : Decay J μ := by
  apply decay_from_operators hj (smooth_branch hj)
  · intro r hr
    exact ⟨Signed.rotation J μ r (L J μ r)⟩
  intro r hr
  have H := Decomposition.physical (J:=J) (μ:=μ) (α:=r) (L:=L J μ)
    (Signed.rotation J μ r (L J μ r))
  have hp := Regularity.amplitude_positive hj hr (family hj μ) (branch_minimum hj μ r hr.le)
  exact H.spectral (pullback hj hr) (hp 0).ne' (Regularity.amplitude_moment _)

/-- Existence and uniqueness in Theorem 1(a), before choosing a family. -/
theorem canonical {J μ : ℝ} (hj : 0 < J) :
    ∃! u, Nonnegative u ∧ Minimizes J μ u :=
  representative hj (strict_decay hj)

/-- The unique nonnegative minimizer for J > 0. The value for J ≤ 0 only
extends the function to all real parameters for use in one-sided limits. -/
noncomputable def φ₀ (J μ : ℝ) : State :=
  if hj : 0 < J then Classical.choose (canonical (μ := μ) hj).exists else number 0

theorem φ₀_spec {J μ : ℝ} (hj : 0 < J) :
    Nonnegative (φ₀ J μ) ∧ Minimizes J μ (φ₀ J μ) := by
  rw [φ₀, dif_pos hj]
  exact Classical.choose_spec (canonical (μ := μ) hj).exists

noncomputable def α₀ (J μ : ℝ) : ℝ := (φ₀ J μ).radius

noncomputable def ρ₀ (J μ : ℝ) : ℝ := Coercivity.density (φ₀ J μ)

theorem all_minimizers {J μ : ℝ} (hj : 0 < J) {u : State}
    (hu : Minimizes J μ u) (v : State) :
    Minimizes J μ v ↔ SameOrbit v u :=
  orbit_iff hj (strict_decay hj) hu v

/-- Theorem 1(a) in the two real phase angles of the paper. -/
theorem phase_orbit {J μ : ℝ} (hj : 0 < J) {u : State}
    (hu : Minimizes J μ u) (v : State) :
    Minimizes J μ v ↔ ∃ γ θ : ℝ, ∀ n : ℕ, v.ψ n =
      Complex.exp (Complex.I * γ) * Complex.exp (Complex.I * θ * n) * u.ψ n := by
  simp only [all_minimizers hj hu, SameOrbit, Complex.norm_eq_one_iff,
    mul_comm Complex.I, mul_comm _ (Nat.cast _ : ℂ), Complex.exp_nat_mul]
  constructor
  · rintro ⟨_, _, ⟨γ, rfl⟩, ⟨θ, rfl⟩, h⟩
    exact ⟨γ, θ, h⟩
  · rintro ⟨γ, θ, h⟩
    exact ⟨_, _, ⟨γ, rfl⟩, ⟨θ, rfl⟩, h⟩

/-- Estimates and classification valid for arbitrary complex minimizers. -/
theorem conclusions {J μ : ℝ} (hj : 0 < J) : Conclusions J μ :=
  of_decay hj (strict_decay hj)

theorem scalar_identities {J μ : ℝ} (hj : 0 < J) {u : State}
    (hn : Nonnegative u) (hm : Minimizes J μ u) :
    u.field = (u.radius : ℂ) ∧ energy J μ u = L J μ u.radius ∧
    u = (branch J μ u.radius).modulus ∧
    (∀ x, 0 ≤ x → x ≠ u.radius → L J μ u.radius < L J μ x) ∧
    response J μ u.radius = u.radius :=
  identification hj (strict_decay hj) hn hm

theorem insulating_states {J μ : ℝ} (hj : 0 < J)
    {u : State} (hn : Nonnegative u) (hm : Minimizes J μ u) :
    (μ ≤ 0 → u = number 0) ∧
    (0 < μ → J ≤ Jc μ → ¬ Degenerate J μ ∧ u = number (n₀ J μ) ∧ u.radius = 0) :=
  zero_phase hj (strict_decay hj) hn hm

/-- The superfluid part of Theorem 1(c) for the nonnegative representative. -/
theorem superfluid_state {J μ : ℝ} (hj : 0 < J) (hp : 0 < μ) (hc : Jc μ < J)
    {u : State} (hn : Nonnegative u) (hm : Minimizes J μ u) :
    (∀ n, 0 < (u.ψ n).re) ∧ 0 < u.radius ∧ ∀ n : ℕ,
    (∑' r : ℕ, ‖u.ψ (r+n)‖^2) ≤
      (⌈4*μ + 2 + 4*J*Real.sqrt (1 + 4*μ)⌉₊ : ℝ)^(3*n) / (n.factorial : ℝ)^3 := by
  have H := conclusions (μ := μ) hj
  have h := (H.superfluid u hm).mpr ⟨hp, hc⟩
  refine ⟨fun n => ?_, h, H.tail u hm h⟩
  rw [hn n, Complex.ofReal_re]
  exact H.positive u hm h n

theorem convexity {J μ : ℝ} (hj : 0 < J) :
    StrictConvexOn ℝ (Set.Ici (0:ℝ)) (fun t => L J μ (Real.sqrt t)) :=
  Convexity.strict_convex hj (strict_decay hj)

theorem self_consistency {J μ : ℝ} (hj : 0 < J) {u : State}
    (hu : Minimizes J μ u) : Convexity.m J μ u.radius = u.radius :=
  Convexity.self_consistent hj (strict_decay hj) hu

theorem monotone_iteration {J μ : ℝ} (hj : 0 < J) {u : State}
    (hu : Minimizes J μ u) (x : ℕ → ℝ) (hx : 0 < x 0)
    (hs : ∀ i, x (i+1) = Convexity.m J μ (x i)) :
    (Monotone x ∨ Antitone x) ∧ Tendsto x atTop (𝓝 u.radius) :=
  Convexity.iterations hj (strict_decay hj) hu x hx hs

end Gutzwiller
