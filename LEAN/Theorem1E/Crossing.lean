import Theorem1E.Cubic
import Theorem1ABCD.GroundState
import Proposition3.Boundary

namespace Gutzwiller
open Filter Topology Asymptotics
open Phase LinearData
variable {μ : ℝ}

private theorem selected_state {J μ : ℝ} {u : State}
    (hu : Minimizes J μ u) : Critical.Selected response J μ u.radius := by
  intro hm hs
  have H := conclusions (μ:=μ) ((Jc_nonneg hm).trans_lt hs)
  have hp := (H.superfluid u hu).mpr ⟨hm,hs⟩
  exact ⟨hp,H.self_consistent u hu hp⟩

/-- Theorem 1(e) at fixed chemical potential. -/
theorem horizontal {v : ℝ → State} (hμ : 0 < μ) (hi : Critical.NotInteger μ)
    (hv : ∀ᶠ J in 𝓝[>] (Jc μ), Minimizes J μ (v J)) :
    (fun J => (v J).radius) ~[𝓝[>] (Jc μ)] (fun J =>
      Real.sqrt (12 * (2 * (⌈μ⌉₊:ℝ) - μ) /
        ((1 + μ - Jc μ) * Critical.fourthAt μ)) * Real.sqrt (J - Jc μ)) := by
  have hj := (Critical.boundary_geometry hμ hi).1
  refine Critical.horizontal hμ hi (Cubic.law hμ hi) ?_ (hv.mono (fun _ hu => selected_state hu))
  exact Boundary.radius_tendsto_zero hj rfl (conclusions hj)
    (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hv

/-- Either orientation of a transverse crossing at positive hopping. -/
theorem crossing {j u : ℝ → ℝ} {v : ℝ → State}
    (hj : DifferentiableAt ℝ j 0) (hu : DifferentiableAt ℝ u 0)
    (h0 : j 0 = Jc (u 0)) (hμ : 0 < u 0) (hi : Critical.NotInteger (u 0))
    (hw : Critical.speed j u ≠ 0)
    (hv : ∀ᶠ t in Critical.toward (Critical.speed j u), Minimizes (j t) (u t) (v t)) :
    (fun t => (v t).radius) ~[Critical.toward (Critical.speed j u)] (fun t =>
      Real.sqrt (Critical.coefficientSq (u 0) (Critical.fourthAt (u 0)) *
        |Critical.speed j u|) * Real.sqrt |t|) := by
  have hJ : 0 < j 0 := h0.symm ▸ (Critical.boundary_geometry hμ hi).1
  have hL : Critical.toward (Critical.speed j u) ≤ 𝓝 0 := by
    unfold Critical.toward
    split <;> exact nhdsWithin_le_nhds
  haveI : (Critical.toward (Critical.speed j u)).IsCountablyGenerated := by
    unfold Critical.toward
    split <;> infer_instance
  apply Critical.transverse hj hu h0 hμ hi hw (Cubic.law hμ hi)
  · exact Boundary.radius_tendsto_zero hJ h0 (conclusions hJ)
      (hj.continuousAt.tendsto.mono_left hL) (hu.continuousAt.tendsto.mono_left hL) hv
  · exact hv.mono fun _ hm => selected_state hm

end Gutzwiller
