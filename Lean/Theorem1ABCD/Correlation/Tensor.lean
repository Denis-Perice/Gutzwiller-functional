import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The centred two-copy resolvent identity

This is the tensor step of the strict susceptibility proof. The one-site
equation and tensor equation below are coordinate equations on ℕ and ℕ × ℕ.
We use genuine square-summable vectors, so every inner product we take
comes with a summable series. The solution of the one-site equation can
have an arbitrary ground-state component.
-/

noncomputable section
namespace Gutzwiller.Tensor
open scoped RealInnerProductSpace
open Real

abbrev Site := ℓ²(ℕ, ℝ)
abbrev Double := ℓ²(ℕ × ℕ, ℝ)
abbrev Modes := ℕ × ℕ → ℝ

theorem hasSum_dot {ι : Type} (u v : ℓ²(ι, ℝ)) :
    HasSum (fun i => u i * v i) ⟪u, v⟫ := by
  apply (lp.hasSum_inner (𝕜 := ℝ) u v).congr_fun
  intro i
  change u i * v i = v i * u i
  exact mul_comm _ _

theorem summable_sq {ι : Type} (u : ℓ²(ι, ℝ)) : Summable (fun i => u i ^ 2) := by
  simpa only [sq] using (hasSum_dot u u).summable

theorem mem_two {ι : Type} {u : ι → ℝ} (h : Summable (fun i => u i ^ 2)) : Memℓp u 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h

private theorem pair_summable {u v : ℕ → ℝ}
    (hu : Summable (fun n => u n ^ 2)) (hv : Summable (fun n => v n ^ 2)) :
    Summable (fun i : ℕ × ℕ => (u i.1 * v i.2) ^ 2) := by
  have H := Summable.mul_of_nonneg (f := fun n => u n ^ 2) (g := fun n => v n ^ 2)
    hu hv (fun n => sq_nonneg (u n)) (fun n => sq_nonneg (v n))
  exact H.congr fun i => (mul_pow (u i.1) (v i.2) 2).symm

/-- Elementary tensor in the actual two-mode Hilbert space. -/
def prod (u v : Site) : Double :=
  ⟨fun i => u i.1 * v i.2, mem_two (pair_summable (summable_sq u) (summable_sq v))⟩

@[simp] theorem prod_apply (u v : Site) (i : ℕ × ℕ) :
    prod u v i = u i.1 * v i.2 := rfl

theorem prod_inner (u v x y : Site) :
    ⟪prod u v, prod x y⟫ = ⟪u, x⟫ * ⟪v, y⟫ := by
  have H := hasSum_dot (prod u v) (prod x y)
  have S : HasSum (fun i : ℕ × ℕ => (u i.1 * x i.1) * (v i.2 * y i.2))
      ⟪prod u v, prod x y⟫ := by
    apply H.congr_fun
    intro i
    simp only [prod_apply]
    ring
  exact S.unique ((hasSum_dot u x).mul (hasSum_dot v y) S.summable)

/-- Relative excitation, in the original site coordinates. -/
def wedge (φ v : Site) : Double :=
  (√2 / 2) • (prod v φ - prod φ v)

@[simp] theorem wedge_apply (φ v : Site) (i : ℕ × ℕ) :
    wedge φ v i = (√2 / 2) * (v i.1 * φ i.2 - φ i.1 * v i.2) := rfl

theorem wedge_inner (φ u v : Site) (hφ : ‖φ‖ = 1) :
    ⟪wedge φ u, wedge φ v⟫ = ⟪u, v⟫ - ⟪u, φ⟫ * ⟪φ, v⟫ := by
  simp only [wedge, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, prod_inner, real_inner_self_eq_norm_sq φ, hφ]
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h]
  ring

theorem wedge_perp (φ v : Site) : ⟪prod φ φ, wedge φ v⟫ = 0 := by
  simp only [wedge, real_inner_smul_right, inner_sub_right, prod_inner]
  ring

/-- The diagonal δ includes the subtraction of the ground energy. -/
def lower (φ : ℕ → ℝ) (n : ℕ) := √((n : ℝ) + 1) * φ (n+1)
def raiseOp (φ : ℕ → ℝ) (n : ℕ) := √(n : ℝ) * φ (n-1)
def siteK (δ : ℕ → ℝ) (r : ℝ) (φ : ℕ → ℝ) (n : ℕ) :=
  δ n * φ n - r * (lower φ n + raiseOp φ n)

def twoK (δ : ℕ → ℝ) (r : ℝ) (u : Modes) (i : ℕ × ℕ) :=
  siteK δ r (fun n => u (n, i.2)) i.1 + siteK δ r (fun m => u (i.1, m)) i.2

theorem twoK_prod (δ : ℕ → ℝ) (r : ℝ) (u v : Site) (i : ℕ × ℕ) :
    twoK δ r (prod u v) i =
      siteK δ r u i.1 * v i.2 + u i.1 * siteK δ r v i.2 := by
  simp only [twoK, siteK, lower, raiseOp, prod_apply]
  ring

theorem twoK_wedge (δ : ℕ → ℝ) (r : ℝ) (u v : Site) (i : ℕ × ℕ) :
    twoK δ r (wedge u v) i =
      (√2 / 2) * (twoK δ r (prod v u) i - twoK δ r (prod u v) i) := by
  simp only [twoK, siteK, lower, raiseOp, prod_apply, wedge_apply]
  ring

/-- The projection on the ground state drops out of the difference. -/
theorem centred_equation {δ : ℕ → ℝ} {r m : ℝ} {φ y z : Site}
    (hφ : ∀ n, siteK δ r φ n = 0)
    (hy : ∀ n, siteK δ r y n = z n - m * φ n) :
    twoK δ r (wedge φ y) = (wedge φ z : Modes) := by
  funext i
  rw [twoK_wedge, twoK_prod, twoK_prod, wedge_apply, hφ, hφ, hy, hy]
  ring

/-- Changing the solution along the one-dimensional kernel has no effect. -/
theorem wedge_centre (φ y : Site) (s : ℝ) :
    wedge φ (y - s • φ) = wedge φ y := by
  apply lp.ext
  funext i
  simp only [wedge_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem raise_mean {φ : ℕ → ℝ} {m : ℝ}
    (hm : HasSum (fun n => φ n * lower φ n) m) :
    HasSum (fun n => raiseOp φ n * φ n) m := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, raiseOp, Nat.cast_zero, Real.sqrt_zero,
    zero_mul, sub_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  apply hm.congr_fun
  intro i
  unfold lower
  ring

/-- The form norm of a single site, in coordinates. -/
def moment (φ : ℕ → ℝ) : Prop :=
  Summable (fun n : ℕ => (((n : ℝ) + 1) * φ n) ^ 2)

/-- The form norm on two copies, including the Hilbert space norm. -/
def total (u : Modes) (i : ℕ × ℕ) : ℝ := ((i.1 : ℝ) + i.2 + 1) * u i
def formDomain (u : Modes) : Prop := Summable (fun i => total u i ^ 2)

theorem moment.mem {φ : ℕ → ℝ} (h : moment φ) : Memℓp φ 2 := by
  apply mem_two
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_ h
  intro n
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp))

theorem moment.low {φ : ℕ → ℝ} (h : moment φ) : Memℓp (lower φ) 2 := by
  apply mem_two
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_
    ((summable_nat_add_iff 1).mpr h)
  intro n
  simp only [lower, Nat.cast_add, Nat.cast_one, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem moment.high {φ : ℕ → ℝ} (h : moment φ) : Memℓp (raiseOp φ) 2 := by
  apply mem_two
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_ h
  intro n
  simp only [raiseOp, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

def weighted (u : Site) (h : moment u) : Site :=
  ⟨fun n => ((n : ℝ) + 1) * u n, mem_two h⟩

@[simp] theorem weighted_apply (u : Site) (h : moment u) (n : ℕ) :
    weighted u h n = ((n : ℝ) + 1) * u n := rfl

theorem prod_weight (u v : Site) (hu : moment u) (hv : moment v) :
    total (prod u v) =
      (prod (weighted u hu) v + prod u (weighted v hv) - prod u v : Double) := by
  funext i
  simp only [total, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
    prod_apply, weighted_apply]
  ring

theorem wedge_weight (u v : Site) (hu : moment u) (hv : moment v) :
    total (wedge u v) =
      (wedge (weighted u hu) v + wedge u (weighted v hv) - wedge u v : Double) := by
  funext i
  simp only [total, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
    wedge_apply, weighted_apply]
  ring

/-- The unrotated difference of the two lowering (or raising) operators. -/
def relative (a : (ℕ → ℝ) → ℕ → ℝ) (u : Modes) (i : ℕ × ℕ) : ℝ :=
  (√2 / 2) * (a (fun n => u (n, i.2)) i.1 - a (fun m => u (i.1, m)) i.2)

theorem relative_low (φ v : Site) (hv : (v : ℕ → ℝ) = lower φ) :
    relative lower (prod φ φ) = (wedge φ v : Modes) := by
  funext i
  simp only [relative, wedge_apply, prod_apply, hv, lower]
  ring

theorem relative_high (φ v : Site) (hv : (v : ℕ → ℝ) = raiseOp φ) :
    relative raiseOp (prod φ φ) = (wedge φ v : Modes) := by
  funext i
  simp only [relative, wedge_apply, prod_apply, hv, raiseOp]
  ring

/-- Change from the two site modes to the sum and difference modes.
The real convention multiplies the coefficient with relative occupation m
by (-1)^(m(m+1)/2) after the real orthogonal change of modes. It removes
the factor -i on antisymmetric vectors and leaves a minus sign on creation.

The assumptions refer solely to the change of basis, for arbitrary inputs.
No resolvent, ground vector, or positivity enters these laws. -/
structure Rotation (δ : ℕ → ℝ) (r : ℝ) (K destroy create : Modes → Modes) where
  U : Double →ₗᵢ[ℝ] Double
  vacuum : ∀ u : Double, U u (0,0) = u (0,0)
  number : ∀ u v : Double, total u = (v : Modes) → total (U u) = (U v : Modes)
  operator : ∀ u v : Double, twoK δ r u = (v : Modes) → K (U u) = (U v : Modes)
  down : ∀ u v : Double, (∀ n m, u (n,m) = u (m,n)) →
    relative lower u = (v : Modes) → destroy (U u) = (U v : Modes)
  up : ∀ u v : Double, (∀ n m, u (n,m) = u (m,n)) →
    relative raiseOp u = (v : Modes) → create (U u) = (-U v : Double)

namespace Rotation
variable {δ : ℕ → ℝ} {r : ℝ} {K destroy create : Modes → Modes}
variable (T : Rotation δ r K destroy create)

theorem weighted_domain (u v : Double) (h : total u = (v : Modes)) :
    formDomain (T.U u) := by
  unfold formDomain
  rw [T.number u v h]
  exact summable_sq _

theorem copy_ground (φ : Site) (hφ : ∀ n, siteK δ r φ n = 0) :
    K (T.U (prod φ φ)) = 0 := by
  have H : twoK δ r (prod φ φ) = ((0 : Double) : Modes) := by
    funext i
    rw [twoK_prod, hφ, hφ]
    change 0 * φ i.2 + φ i.1 * 0 = 0
    ring
  simpa using T.operator _ _ H

theorem rotated_solution (φ y z : Site) (m : ℝ)
    (hφ : ∀ n, siteK δ r φ n = 0)
    (hy : ∀ n, siteK δ r y n = lower φ n - m * φ n)
    (hz : (z : ℕ → ℝ) = lower φ) :
    K (T.U (wedge φ y)) = destroy (T.U (prod φ φ)) := by
  have aux : ∀ n, siteK δ r y n = z n - m * φ n := by
    intro n
    rw [hy, hz]
  rw [T.operator _ _ (centred_equation hφ aux)]
  exact (T.down _ _ (fun n k => mul_comm (φ n) (φ k)) (relative_low φ z hz)).symm

/-- The centred identity, independent of the representative of y modulo φ. -/
theorem centred_pairing (φ y w : Site)
    (hφ : ‖φ‖ = 1) (hw : (w : ℕ → ℝ) = raiseOp φ) :
    HasSum (fun i => create (T.U (prod φ φ)) i * T.U (wedge φ y) i)
      (-(⟪w, y⟫ - ⟪w, φ⟫ * ⟪φ, y⟫)) := by
  have S := hasSum_dot (-T.U (wedge φ w)) (T.U (wedge φ y))
  rw [inner_neg_left, T.U.inner_map_map, wedge_inner _ _ _ hφ] at S
  rw [T.up _ _ (fun n k => mul_comm (φ n) (φ k)) (relative_high φ w hw)]
  exact S

/-- The reduced resolvent chooses y perpendicular to the ground state. -/
theorem resolvent_pairing (φ y w : Site)
    (hφ : ‖φ‖ = 1) (hw : (w : ℕ → ℝ) = raiseOp φ) (hy : ⟪φ, y⟫ = 0) :
    HasSum (fun i => create (T.U (prod φ φ)) i * T.U (wedge φ y) i)
      (-⟪w, y⟫) := by
  simpa only [hy, mul_zero, sub_zero] using T.centred_pairing φ y w hφ hw

/-- The extra constant m is determined by the single-site matrix element. -/
theorem sum_pairing (φ y w : Site) {m cross : ℝ} (hφ : ‖φ‖ = 1)
    (hw : (w : ℕ → ℝ) = raiseOp φ)
    (hm : HasSum (fun n => φ n * lower φ n) m)
    (hc : HasSum (fun n => (raiseOp φ n - m * φ n) * y n) cross) :
    HasSum (fun i => create (T.U (prod φ φ)) i * T.U (wedge φ y) i)
      (-cross) := by
  have hwφ : ⟪w, φ⟫ = m := (hasSum_dot w φ).unique (by rw [hw]; exact raise_mean hm)
  have heq : ⟪w, y⟫ - ⟪w, φ⟫ * ⟪φ, y⟫ = cross := by
    rw [hwφ]
    apply HasSum.unique _ hc
    apply ((hasSum_dot w y).sub ((hasSum_dot φ y).mul_left m)).congr_fun
    intro n
    rw [hw]
    ring
  rw [← heq]
  exact T.centred_pairing φ y w hφ hw

include T in
/-- All conclusions are in the coordinate conventions of Correlation.lean.
No inverse on the full two-mode Hilbert space is required. -/
theorem correspondence {φ X : ℕ → ℝ} {m cross : ℝ}
    (hn : HasSum (fun n => φ n ^ 2) 1)
    (hφ : moment φ) (hX : moment X)
    (hm : HasSum (fun n => φ n * lower φ n) m)
    (hg : ∀ n, siteK δ r φ n = 0)
    (hs : ∀ n, siteK δ r X n = lower φ n - m * φ n)
    (hc : HasSum (fun n => (raiseOp φ n - m * φ n) * X n) cross) :
    ∃ ψ x : Modes,
      ψ (0,0) = φ 0 ^ 2 ∧ HasSum (fun i => ψ i ^ 2) 1 ∧
      formDomain ψ ∧ formDomain x ∧ K ψ = 0 ∧ K x = destroy ψ ∧
      HasSum (fun i => ψ i * x i) 0 ∧
      HasSum (fun i => create ψ i * x i) (-cross) := by
  let f : Site := ⟨φ, hφ.mem⟩
  let y : Site := ⟨X, hX.mem⟩
  let u : Site := ⟨lower φ, hφ.low⟩
  let w : Site := ⟨raiseOp φ, hφ.high⟩
  have nf : ⟪f, f⟫ = 1 := (hasSum_dot f f).unique (by simpa only [sq] using hn)
  have nf' : ‖f‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at nf
    nlinarith [norm_nonneg f]
  refine ⟨T.U (prod f f), T.U (wedge f y), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [T.vacuum, prod_apply, sq]
  · have H := hasSum_dot (T.U (prod f f)) (T.U (prod f f))
    rw [T.U.inner_map_map, prod_inner, nf, one_mul] at H
    simpa only [sq] using H
  · exact T.weighted_domain _ _ (prod_weight f f hφ hφ)
  · exact T.weighted_domain _ _ (wedge_weight f y hφ hX)
  · exact T.copy_ground f hg
  · exact T.rotated_solution f y u m hg hs rfl
  · have H := hasSum_dot (T.U (prod f f)) (T.U (wedge f y))
    rw [T.U.inner_map_map, wedge_perp] at H
    exact H
  · exact T.sum_pairing f y w nf' rfl hm hc

end Rotation
end Gutzwiller.Tensor
