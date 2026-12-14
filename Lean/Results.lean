import Crossing
import LinearResponse
import CoherentLimit
import Low
import High

/-!
# Critical behaviour and limits of minimizers

Crossing combines the cubic response with the boundary limit.
The imports collect the four regimes of Proposition 2.
-/

namespace Gutzwiller
open Filter Topology
open Phase State LinearData Coercivity
variable {μ : ℝ}

/-- Proposition 2(b) at positive hopping, including joint convergence. -/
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

end Gutzwiller
