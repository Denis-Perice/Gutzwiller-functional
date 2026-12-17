import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smoothness of a local solution on a real Banach space

The map `(t, v) ↦ (t, F (t, v))` has derivative the identity at the origin.
Its local inverse recovers the continuous branch `u` along the smooth curve
`t ↦ (t, g t)`. In particular the fourth-order energy argument can use a
nonconstant forcing term without a separate inverse theorem.
-/

open Filter Topology

namespace Gutzwiller.SmoothRoot

/-- A continuous solution branch through the origin is C⁴ there if the equation
has derivative the second projection and the prescribed right side is C⁴. -/
theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × E → E} {u : ℝ → E}
    (hu : ContinuousAt u 0) (h0 : u 0 = 0)
    (hF : ContDiff ℝ 4 F)
    (hd : HasFDerivAt F (ContinuousLinearMap.snd ℝ ℝ E) (0, 0))
    (g : ℝ → E) (hg : ContDiff ℝ 4 g)
    (hr : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, u t) = g t) :
    ContDiffAt ℝ 4 u 0 := by
  let G : ℝ × E → ℝ × E := fun p => (p.1, F p)
  have hc : ContDiffAt ℝ 4 G (0, 0) := (contDiff_fst.prodMk hF).contDiffAt
  have hdG : HasFDerivAt G
      (ContinuousLinearEquiv.refl ℝ (ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E)) (0, 0) :=
    hasFDerivAt_fst.prodMk hd
  have hn : (1 : WithTop ℕ∞) ≤ 4 := by norm_num
  let e := hc.toOpenPartialHomeomorph G hdG hn
  have he : (0, (0 : E)) ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hdG hn
  have htu : Tendsto (fun t => (t, u t)) (𝓝 0) (𝓝 (0, (0 : E))) := by
    simpa only [id_eq, h0] using (continuousAt_id.prodMk hu).tendsto
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), (t, u t) ∈ e.source :=
    htu.eventually (e.open_source.eventually_mem he)
  have hbase : G (0, 0) = (0, g 0) := by
    have hz := hr.self_of_nhds
    rw [h0] at hz
    exact Prod.ext rfl hz
  have hi : ContDiffAt ℝ 4 e.symm (G (0, 0)) := hc.to_localInverse hdG hn
  rw [hbase] at hi
  have hcurve : ContDiffAt ℝ 4 (fun t => (t, g t)) 0 :=
    (contDiff_id.prodMk hg).contDiffAt
  apply (hi.comp 0 hcurve).snd.congr_of_eventuallyEq
  filter_upwards [hr, hs] with t ht hmem
  change u t = (e.symm (t, g t)).2
  rw [← ht]
  exact (congrArg Prod.snd (e.left_inv hmem)).symm

end Gutzwiller.SmoothRoot
