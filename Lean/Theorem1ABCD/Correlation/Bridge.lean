import Theorem1ABCD.Correlation.Tensor
import Theorem1ABCD.Correlation.Correlation

/-!
# From a rotation of the two occupation modes to strict susceptibility decay

The tensor identity of Tensor.lean supplies the Doubles predicate of
Correlation.lean. The rotation and quadratic-form inputs do not involve
the response vector or the sign of a correlation.
-/

namespace Gutzwiller.Bridge

open Gutzwiller.Correlation
noncomputable section

/-- The nonnegative doubled form has at most one independent null vector.
This hypothesis does not specify which vector spans the kernel. -/
structure Spectral (d : Modes) (r : ℝ) : Prop where
  nonnegative : ∀ u, formDomain u → 0 ≤ energy d r u
  simple : ∀ u v, formDomain u → formDomain v → energy d r u = 0 →
    energy d r v = 0 → 0 < v (0,0) → ∃ s : ℝ, ∀ i, u i = s * v i

variable {d : Modes} {δ φ : Site} {r m : ℝ}

/-- The two vectors in Doubles are constructed from the one-site data.
The candidate solution does not have to be perpendicular to φ. -/
theorem doubles (T : Tensor.Rotation δ r (K d r) destroy create)
    (sp : Spectral d r) (hv : φ 0 ≠ 0)
    (hn : HasSum (fun n => φ n ^ 2) 1) (hφ : moment φ)
    (hm : HasSum (fun n => φ n * lower φ n) m)
    (hg : ∀ n, siteK δ r φ n = 0) : Doubles d δ r m φ := by
  intro X hX he c hc
  obtain ⟨ψ, x, h0, _, hψ, hx, hK, hex, _, hsum⟩ :=
    T.correspondence (φ := φ) (X := X) hn hφ hX hm hg he hc
  have hp : 0 < ψ (0,0) := h0.symm ▸ sq_pos_of_ne_zero hv
  have heψ : energy d r ψ = 0 := by simp [energy, hK]
  refine ⟨ψ, x, ⟨hψ, hp, ?_, sp.nonnegative, ?_⟩, hx, hex, hsum⟩
  · intro i
    rw [hK]
    rfl
  · intro u hu hu0
    exact sp.simple u ψ hu hψ hu0 heψ hp

/-! ## Reducing the spectral assumptions to the one-site form -/

/-- The shifted one-site form. -/
def siteEnergy (δ : Site) (r : ℝ) (u : Site) : ℝ :=
  ∑' n, u n * siteK δ r u n

structure OneSite (δ : Site) (r : ℝ) (φ : Site) : Prop where
  nonnegative : ∀ u, moment u → 0 ≤ siteEnergy δ r u
  simple : ∀ u, moment u → siteEnergy δ r u = 0 → ∃ s : ℝ, ∀ n, u n = s * φ n

/-- Form-level change of basis. The terms in the two sums are the
one-site forms of each column and each row in the original coordinates.
This input is independent of the kernel of either form. -/
def Decomposes (T : Tensor.Rotation δ r (K d r) destroy create) : Prop :=
  ∀ u : Modes, formDomain u → ∃ z : Tensor.Double,
    (T.U z : Modes) = u ∧
    (∀ m, moment (fun n => z (n,m))) ∧ (∀ n, moment (fun m => z (n,m))) ∧
    Summable (fun m => siteEnergy δ r (fun n => z (n,m))) ∧
    Summable (fun n => siteEnergy δ r (fun m => z (n,m))) ∧
    energy d r u = (∑' m, siteEnergy δ r (fun n => z (n,m))) +
                   (∑' n, siteEnergy δ r (fun m => z (n,m)))

variable {T : Tensor.Rotation δ r (K d r) destroy create}

/-- Vanishing of the nonnegative sum pins down every column, and the
zeroth row then fixes all of their coefficients. -/
theorem Decomposes.kernel (H : Decomposes T) {f : Tensor.Site}
    (h : OneSite δ r f) (hv : f 0 ≠ 0) {u : Modes}
    (hu : formDomain u) (he : energy d r u = 0) :
    ∃ a : ℝ, ∀ i, u i = a * T.U (Tensor.prod f f) i := by
  obtain ⟨z, hz, hc, hr, sc, sr, hzE⟩ := H u hu
  have pc := fun m => h.nonnegative _ (hc m)
  have pr := fun n => h.nonnegative _ (hr n)
  have pc' : 0 ≤ ∑' m, siteEnergy δ r (fun n => z (n,m)) := tsum_nonneg pc
  have pr' : 0 ≤ ∑' n, siteEnergy δ r (fun m => z (n,m)) := tsum_nonneg pr
  have hc0 (m : ℕ) : siteEnergy δ r (fun n => z (n,m)) = 0 := by
    have Hm := sc.le_tsum m (fun i _ => pc i)
    exact le_antisymm (by linarith only [Hm, pr', hzE, he]) (pc m)
  have hr0 : siteEnergy δ r (fun m => z (0,m)) = 0 := by
    have Hn := sr.le_tsum 0 (fun i _ => pr i)
    exact le_antisymm (by linarith only [Hn, pc', hzE, he]) (pr 0)
  obtain ⟨s, hs⟩ := h.simple _ (hr 0) hr0
  have eq : z = (s / f 0) • Tensor.prod f f := by
    apply lp.ext
    funext i
    obtain ⟨a, ha⟩ := h.simple _ (hc i.2) (hc0 i.2)
    change z (i.1,i.2) = s / f 0 * (f i.1 * f i.2)
    have aux : a * f 0 = s * f i.2 := (ha 0).symm.trans (hs i.2)
    rw [ha i.1]
    field_simp
    linear_combination f i.1 * aux
  refine ⟨s / f 0, fun i => ?_⟩
  rw [← hz, eq, T.U.map_smul]
  rfl

theorem Decomposes.spectral (H : Decomposes T)
    (h : OneSite δ r φ) (hv : φ 0 ≠ 0) (hφ : moment φ) : Spectral d r := by
  constructor
  · intro u hu
    obtain ⟨z, _, hc, hr, _, _, hzE⟩ := H u hu
    rw [hzE]
    exact add_nonneg (tsum_nonneg fun m => h.nonnegative _ (hc m))
      (tsum_nonneg fun n => h.nonnegative _ (hr n))
  · intro u v hu hv' eu ev pos
    let f : Tensor.Site := ⟨φ, Tensor.moment.mem hφ⟩
    obtain ⟨a, ha⟩ := H.kernel (f := f) h hv hu eu
    obtain ⟨b, hb⟩ := H.kernel (f := f) h hv hv' ev
    have hne : b ≠ 0 := by
      intro hzero
      rw [hb, hzero, zero_mul] at pos
      exact lt_irrefl _ pos
    refine ⟨a / b, fun i => ?_⟩
    rw [ha, hb]
    field_simp

end
end Gutzwiller.Bridge
