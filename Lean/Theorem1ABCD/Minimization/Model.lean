import Theorem1ABCD.ZeroSource.Ties
import Theorem1ABCD.ZeroSource.Zero
import Theorem1ABCD.Minimization.Ground

open Filter Topology
namespace Gutzwiller
open State Phase Attainment Envelope

noncomputable section

/-- A fixed choice of normalized linear ground state, including at a tie.
All claims about the response at zero are one-sided limits. -/
def branch (J μ r : ℝ) : State :=
  if h : 0 ≤ J ∧ 0 ≤ r then
    Classical.choose (Attainment.attain (μ := μ) h.1 r h.2)
  else number 0

def response (J μ r : ℝ) := (branch J μ r).field.re

variable {J μ : ℝ}

theorem branch_minimum (hJ : 0 < J) (μ : ℝ) (r : ℝ) (hr : 0 ≤ r) :
    linear J μ (branch J μ r) r = L J μ r := by
  rw [branch,dif_pos (And.intro hJ.le hr)]
  exact Classical.choose_spec (Attainment.attain hJ.le r hr)

theorem family (hJ : 0 < J) (μ : ℝ) : Family J μ (L J μ) (response J μ) :=
  ⟨Attainment.lower hJ.le,fun r hr => ⟨_,branch_minimum hJ μ r hr,rfl⟩⟩

/-- All positive-source analytic input in this reduction is now concentrated
in the following differential inequality. It is the conclusion of the
doubled-space proof in Correlation, under its own operator assumptions. -/
def Decay (J μ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ d : ℝ,
    HasDerivAt (fun x => response J μ x / x) d r ∧ d < 0

theorem data (hJ : 0 < J) (h : Decay J μ) :
    LinearData J μ (L J μ) (response J μ) where
  lower := Attainment.lower hJ.le
  attain := Attainment.attain hJ.le
  component := fun _ r hr he => Euler.component (fun v => Attainment.lower hJ.le v r hr.le) he
  energy_cont := (family hJ μ).continuous hJ
  derivative := fun r hr => (family hJ μ).derivative hr (h r hr).choose_spec.1.continuousAt
  susceptibility := h
  simple_limit := fun hd => Zero.simple_limit hJ hd (family hJ μ)
  tied_limit := fun ht => tied_limit hJ ht (family hJ μ)

end
end Gutzwiller
