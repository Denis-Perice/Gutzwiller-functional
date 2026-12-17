import Theorem1ABCD.LinearProblem.Spectral
import Theorem1ABCD.LinearResponse
import Theorem1E.SmoothEnergy

/-!
# Theorem 1. Ground state uniqueness and phase transition

The variables and hypotheses are those of `TEX/Content/1_Intro.tex`.
`State` is the normalized form domain D(N) in complex occupation coordinates.
The interaction strength is one. The scalar source ranges over [0, ∞).
`φ₀`, `α₀` and `ρ₀` are the same functions in both main results.
-/

open Filter Topology Asymptotics
namespace Gutzwiller.Theorem1
open State Phase LinearData Attainment

variable {J μ : ℝ}

/-- (a) Uniqueness of the nonnegative representative and both phase angles. -/
theorem part_a (hJ : 0 < J) (μ : ℝ) :
    (Nonnegative (φ₀ J μ) ∧ Minimizes J μ (φ₀ J μ)) ∧
    (∀ v, Nonnegative v → Minimizes J μ v → v = φ₀ J μ) ∧
    (∀ v : State, Minimizes J μ v ↔ ∃ γ θ : ℝ, ∀ n : ℕ, v.ψ n =
      Complex.exp (Complex.I * γ) * Complex.exp (Complex.I * θ * n) * (φ₀ J μ).ψ n) := by
  have h := φ₀_spec (μ := μ) hJ
  exact ⟨h, fun _ hn hm => (canonical (μ := μ) hJ).unique ⟨hn, hm⟩ h, phase_orbit hJ h.2⟩

/-- The linear energy in (b) is the bottom of the real spectrum of the
Jacobi operator on D(N²). See also `Spectral.domain_iff`. -/
theorem linear_energy (hJ : 0 < J) (μ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    L J μ r = sInf {e | ¬Spectral.Resolvent J μ r e} ∧
    (∀ v : State, linear J μ v r = L J μ r ↔
      Spectral.Graph J μ r (L J μ r) (Spectral.vector v) 0) :=
  ⟨Spectral.ground_eq hJ.le μ hr, Spectral.eigen_iff hJ.le hr⟩

/-- (b) Strict convexity in the squared source, unique minimum in the
source, identification of the linear ground state and self-consistency.
At a zero-source tie `Convexity.m` is defined by the right limit. -/
theorem part_b (hJ : 0 < J) (μ : ℝ) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun ρ => L J μ (Real.sqrt ρ)) ∧
    (φ₀ J μ).field = (α₀ J μ : ℂ) ∧ 0 ≤ α₀ J μ ∧
    (∀ r, 0 ≤ r → r ≠ α₀ J μ → L J μ (α₀ J μ) < L J μ r) ∧
    energy J μ (φ₀ J μ) = L J μ (α₀ J μ) ∧
    φ₀ J μ = (branch J μ (α₀ J μ)).modulus ∧
    (∀ v, Nonnegative v → (linear J μ v (α₀ J μ) = L J μ (α₀ J μ) ↔ v = φ₀ J μ)) ∧
    Convexity.m J μ (α₀ J μ) = α₀ J μ := by
  obtain ⟨hn, hm⟩ := φ₀_spec (μ := μ) hJ
  obtain ⟨hf, he, hb, hmin, _⟩ := scalar_identities hJ hn hm
  have hp : 0 ≤ α₀ J μ := norm_nonneg (φ₀ J μ).field
  have hs : 0 < α₀ J μ ∨ α₀ J μ = 0 ∧ ¬ Degenerate J μ := by
    rcases hp.eq_or_lt with hz | h
    · exact Or.inr ⟨hz.symm, Convexity.simple_at_zero hJ (strict_decay hJ) hm hz.symm⟩
    · exact Or.inl h
  obtain ⟨_, hl, hu, _⟩ := linear_response hJ hs
  refine ⟨convexity hJ, hf, hp, hmin, he, hb, ?_, self_consistency hJ hm⟩
  intro v hv
  constructor
  · exact fun h => (hu v hv h).trans hb.symm
  · intro h
    rw [h.trans hb]
    exact hl

/-- (c) The vacuum, the closed Mott lobes and the superfluid phase. -/
theorem part_c (hJ : 0 < J) (μ : ℝ) :
    (μ ≤ 0 → φ₀ J μ = number 0) ∧
    (0 < μ → J ≤ Jc μ → ¬ Degenerate J μ ∧ φ₀ J μ = number (n₀ J μ) ∧ α₀ J μ = 0) ∧
    (0 < μ → Jc μ < J →
      (∀ n, 0 < ((φ₀ J μ).ψ n).re) ∧ 0 < α₀ J μ ∧ ∀ n : ℕ,
      (∑' r : ℕ, ‖(φ₀ J μ).ψ (r+n)‖^2) ≤
        (⌈4*μ + 2 + 4*J*Real.sqrt (1 + 4*μ)⌉₊ : ℝ)^(3*n) / (n.factorial : ℝ)^3) := by
  obtain ⟨hn, hm⟩ := φ₀_spec (μ := μ) hJ
  obtain ⟨hv, hi⟩ := insulating_states hJ hn hm
  exact ⟨hv, hi, fun hp hc => superfluid_state hJ hp hc hn hm⟩

/-- (d) Monotone convergence from every strictly positive initial value. -/
theorem part_d (hJ : 0 < J) (μ x₀ : ℝ) (hx : 0 < x₀) :
    let x := fun n : ℕ => (Convexity.m J μ)^[n] x₀
    (Monotone x ∨ Antitone x) ∧ Tendsto x atTop (𝓝 (α₀ J μ)) :=
  monotone_iteration hJ (φ₀_spec (μ := μ) hJ).2
    (fun n => (Convexity.m J μ)^[n] x₀) hx (fun n => Function.iterate_succ_apply' _ n _)

/-- (e) Horizontal approach from the superfluid side. The derivative
is the ordinary fourth derivative of the signed-source energy at zero. -/
theorem part_e (hμ : 0 < μ) (hi : Critical.NotInteger μ) :
    0 < iteratedDeriv 4 (L (Jc μ) μ) 0 ∧
    (fun J => α₀ J μ) ~[𝓝[>] (Jc μ)] (fun J =>
      Real.sqrt (12 * (2 * (⌈μ⌉₊ : ℝ) - μ) /
        ((1 + μ - Jc μ) * iteratedDeriv 4 (L (Jc μ) μ) 0)) * Real.sqrt (J - Jc μ)) := by
  refine SmoothEnergy.critical_exponent (v := fun J => φ₀ J μ) hμ hi ?_
  filter_upwards [self_mem_nhdsWithin] with J hJ
  exact (φ₀_spec (μ := μ) ((Critical.boundary_geometry hμ hi).1.trans hJ)).2

/-- (e) A C¹ path transverse to a Mott lobe at positive hopping.
The sign of J'(0) − Jc'(μ(0)) μ'(0) selects the superfluid side. -/
theorem part_e_transverse {j u : ℝ → ℝ}
    (hj : ContDiffAt ℝ 1 j 0) (hu : ContDiffAt ℝ 1 u 0)
    (h0 : j 0 = Jc (u 0)) (hμ : 0 < u 0) (hi : Critical.NotInteger (u 0))
    (hw : Critical.speed j u ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ (fun t => α₀ (j t) (u t)) ~[Critical.toward (Critical.speed j u)]
      (fun t => C * Real.sqrt |t|) := by
  have hp : 0 < j 0 := h0.symm ▸ (Critical.boundary_geometry hμ hi).1
  have hL : Critical.toward (Critical.speed j u) ≤ 𝓝 0 := by
    unfold Critical.toward
    split <;> exact nhdsWithin_le_nhds
  have hm : ∀ᶠ t in Critical.toward (Critical.speed j u),
      Minimizes (j t) (u t) (φ₀ (j t) (u t)) := by
    filter_upwards [(hj.continuousAt.tendsto.mono_left hL).eventually_const_lt hp] with t ht
    exact (φ₀_spec (μ := u t) ht).2
  obtain ⟨he, ha⟩ := SmoothEnergy.transverse_exponent (v := fun t => φ₀ (j t) (u t))
    (hj.differentiableAt le_rfl) (hu.differentiableAt le_rfl) h0 hμ hi hw hm
  exact ⟨_, Real.sqrt_pos.mpr (mul_pos (Critical.coefficient_positive hμ hi he)
    (abs_pos.mpr hw)), ha⟩

end Gutzwiller.Theorem1
