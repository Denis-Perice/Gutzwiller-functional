import Theorem1ABCD.Correlation.Bridge
import Theorem1ABCD.Correlation.Regularity

/-!
# Decomposition of the doubled quadratic form

This is the form-domain step of the strict correlation argument.
We work with the real two-mode rotation of Tensor.lean. Its number
identity implies surjectivity and invariance of the form domain in both
directions. Applying the operator identity to finite truncations gives
the form identity on the whole domain. For a one-site diagonal of at most
quadratic growth, the two series of one-site forms converge absolutely.

The theorem physical supplies Bridge.Decomposes for Regularity.δ.
The rotation itself and the one-site spectral result are separate inputs
to Bridge.Decomposes.spectral.
-/

open scoped RealInnerProductSpace
namespace Gutzwiller.Decomposition
open Gutzwiller.Correlation Filter Topology
noncomputable section

variable {δ : Site} {d : Modes} {r : ℝ}

/-! ## The number sectors -/

private def numberSector (N : ℕ) : Submodule ℝ Tensor.Double where
  carrier := {u | ∀ i : ℕ × ℕ, i.1 + i.2 ≠ N → u i = 0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro u v hu hv i hi
    change u i + v i = 0
    rw [hu i hi, hv i hi, add_zero]
  smul_mem' := by
    intro a u hu i hi
    change a * u i = 0
    rw [hu i hi, mul_zero]

private theorem sectorFinite (N : ℕ) : FiniteDimensional ℝ (numberSector N) := by
  let e : numberSector N →ₗ[ℝ] (↥(Finset.antidiagonal N) → ℝ) :=
    { toFun := fun u i => (u : Tensor.Double) i.1
      map_add' := by intro u v; rfl
      map_smul' := by intro a u; rfl }
  apply FiniteDimensional.of_injective e
  intro u v huv
  apply Subtype.ext
  apply lp.ext
  funext i
  by_cases hi : i.1 + i.2 = N
  · exact congrFun huv ⟨i, Finset.mem_antidiagonal.mpr hi⟩
  · exact (u.property i hi).trans (v.property i hi).symm

private theorem sectorInvariant (T : Tensor.Rotation δ r (K d r) destroy create) (N : ℕ)
    (u : Tensor.Double) (hu : u ∈ numberSector N) : T.U u ∈ numberSector N := by
  let a : ℝ := (N : ℝ) + 1
  have he : Tensor.total u = ((a • u : Tensor.Double) : Modes) := by
    funext i
    change ((i.1 : ℝ) + i.2 + 1) * u i = a * u i
    by_cases hi : i.1 + i.2 = N
    · have hcast : (i.1 : ℝ) + i.2 = N := by exact_mod_cast hi
      rw [hcast]
    · rw [hu i hi, mul_zero, mul_zero]
  have htu := T.number u (a • u) he
  rw [map_smul] at htu
  intro i hi
  have eq := congrFun htu i
  change ((i.1 : ℝ) + i.2 + 1) * (T.U u) i = a * (T.U u) i at eq
  by_contra hn
  have hcast : (i.1 : ℝ) + i.2 ≠ (N : ℝ) := by exact_mod_cast hi
  apply hcast
  exact add_right_cancel (mul_right_cancel₀ hn eq : ((i.1:ℝ) + i.2) + 1 = (N:ℝ) + 1)

private theorem sectorOnto (T : Tensor.Rotation δ r (K d r) destroy create) (N : ℕ)
    (u : Tensor.Double) (hu : u ∈ numberSector N) :
    ∃ x : Tensor.Double, x ∈ numberSector N ∧ T.U x = u := by
  letI := sectorFinite N
  let F : numberSector N →ₗ[ℝ] numberSector N := T.U.toLinearMap.restrict (sectorInvariant T N)
  have hinj : Function.Injective F := by
    intro x y hxy
    exact Subtype.ext (T.U.injective (congrArg Subtype.val hxy))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨u, hu⟩
  exact ⟨(x : Tensor.Double), x.property, congrArg Subtype.val hx⟩

private theorem single_preimage (T : Tensor.Rotation δ r (K d r) destroy create)
    (i : ℕ × ℕ) (b : ℝ) :
    ∃ a : Tensor.Double, a ∈ numberSector (i.1+i.2) ∧ T.U a = lp.single 2 i b := by
  apply sectorOnto T (i.1 + i.2)
  intro j hj
  rw [lp.single_apply]
  exact Pi.single_eq_of_ne (by rintro rfl; exact hj rfl) _

/-- Each finite number sector maps onto itself. The range is closed and
contains the coordinate vectors, hence it contains their convergent sums. -/
theorem surjective (T : Tensor.Rotation δ r (K d r) destroy create) :
    Function.Surjective T.U := by
  intro u
  let S := LinearMap.range T.U.toLinearMap
  have hc : IsClosed (S : Set Tensor.Double) := T.U.isometry.isClosedEmbedding.isClosed_range
  have hs := lp.hasSum_single (p := 2) (by norm_num) u
  change u ∈ S
  apply hc.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  apply S.sum_mem
  intro i _
  obtain ⟨a, _, ha⟩ := single_preimage T i (u i)
  exact ⟨a,ha⟩

abbrev Index := ℕ × ℕ
private def weight (i : Index) : ℝ := (i.1 : ℝ) + i.2 + 1

private theorem wpos (i : Index) : 0 < weight i := by
  unfold weight
  positivity

theorem mem {u : Modes} (hu : formDomain u) : Memℓp u 2 := by
  apply Tensor.mem_two
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ hu
  intro i
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp; positivity))

private def unweight (y : Tensor.Double) : Tensor.Double :=
  ⟨fun i => y i / weight i, mem <| by
    change Summable (fun i => (weight i * (y i / weight i))^2)
    simp only [mul_div_cancel₀ _ (wpos _).ne']
    exact Tensor.summable_sq y⟩

private theorem unweight_spec (y : Tensor.Double) :
    Tensor.total (unweight y) = (y : Modes) :=
  funext fun i => mul_div_cancel₀ (y i) (wpos i).ne'

variable (T : Tensor.Rotation δ r (K d r) destroy create)

/-- Commutation with the inverse of 1 + N gives the number identity in reverse. -/
theorem inverse_number (z y : Tensor.Double)
    (h : Tensor.total (T.U z) = (T.U y : Modes)) : Tensor.total z = (y : Modes) := by
  have hx := unweight_spec y
  have eq : z = unweight y := by
    apply T.U.injective
    apply lp.ext
    funext i
    exact mul_left_cancel₀ (wpos i).ne' (congrFun (h.trans (T.number _ y hx).symm) i)
  rwa [eq]

/-- At each index the output depends only on the input with that total number. -/
theorem sector_congr (i : Index)
    {z y : Tensor.Double} (h : ∀ j : Index, j.1 + j.2 = i.1 + i.2 → z j = y j) :
    T.U z i = T.U y i := by
  obtain ⟨a, hs, ha⟩ := single_preimage T i 1
  have dot : ⟪z, a⟫ = ⟪y, a⟫ := by
    rw [← (Tensor.hasSum_dot z a).tsum_eq, ← (Tensor.hasSum_dot y a).tsum_eq]
    apply tsum_congr
    intro j
    by_cases hj : j.1 + j.2 = i.1 + i.2
    · rw [h j hj]
    simp [hs j hj]
  rw [← T.U.inner_map_map z a, ← T.U.inner_map_map y a, ha] at dot
  simp only [lp.inner_single_right] at dot
  change (1:ℝ) * T.U z i = 1 * T.U y i at dot
  simpa only [one_mul] using dot

private def cut (z : Tensor.Double) (N : ℕ) : Tensor.Double :=
  ⟨fun i => if i.1 + i.2 ≤ N then z i else 0, Tensor.mem_two <| by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (Tensor.summable_sq z)
    intro i
    split <;> simp [sq_nonneg]⟩

private theorem cut_eq (z : Tensor.Double) {i : Index} {N : ℕ} (h : i.1 + i.2 ≤ N) :
    cut z N i = z i := if_pos h

private theorem twoK_mem (z : Tensor.Double) (N : ℕ) :
    Memℓp (Tensor.twoK δ r (cut z N)) 2 := by
  apply Tensor.mem_two
  refine summable_of_ne_finset_zero
    (s := Finset.range (N+2) ×ˢ Finset.range (N+2)) ?_
  rintro ⟨n,m⟩ hi
  simp only [Finset.mem_product, Finset.mem_range] at hi
  have hh (a b : ℕ) (h : N < a+b) : cut z N (a,b) = 0 := if_neg (not_le.mpr h)
  simp only [Tensor.twoK, Tensor.siteK, Tensor.lower, Tensor.raiseOp]
  rw [hh n m (by omega), hh (n+1) m (by omega), hh (n-1) m (by omega),
    hh n (m+1) (by omega), hh n (m-1) (by omega)]
  simp

private theorem twoK_cut (z : Tensor.Double) {i : Index} {N : ℕ}
    (hi : i.1 + i.2 + 1 ≤ N) :
    Tensor.twoK δ r (cut z N) i = Tensor.twoK δ r z i := by
  obtain ⟨n,m⟩ := i
  simp only [Tensor.twoK, Tensor.siteK, Tensor.lower, Tensor.raiseOp]
  have hh (a b : ℕ) (h : a+b ≤ N) : cut z N (a,b) = z (a,b) := cut_eq z h
  rw [hh n m (by omega), hh (n+1) m (by omega), hh (n-1) m (by omega),
    hh n (m+1) (by omega), hh n (m-1) (by omega)]

private theorem K_cut (z : Tensor.Double) (i : Index)
    {N : ℕ} (hi : i.1 + i.2 + 2 ≤ N) :
    K d r (T.U (cut z N)) i = K d r (T.U z) i := by
  obtain ⟨n,m⟩ := i
  have hh (a b : ℕ) (h : a+b ≤ N) : T.U (cut z N) (a,b) = T.U z (a,b) := by
    apply sector_congr T
    exact fun j hj => cut_eq z (hj.le.trans h)
  simp only [K, transfer]
  rw [hh n m (by omega), hh (n-1) m (by omega), hh (n+1) m (by omega),
    hh (n-2) (m+2) (by omega), hh (n+2) (m-2) (by omega)]

/-- Intertwining into the dual of the number form domain.
We need the operator identity only on finitely supported vectors. -/
theorem dual_operator (z w : Tensor.Double)
    (hw : Tensor.twoK δ r z = Tensor.total w) :
    K d r (T.U z) = Tensor.total (T.U w) := by
  funext i
  let N := i.1 + i.2 + 2
  let v : Tensor.Double := ⟨_, twoK_mem (δ := δ) (r := r) z N⟩
  have hx := unweight_spec v
  have ha : T.U (unweight v) i = T.U w i := by
    apply sector_congr T
    intro j hj
    apply mul_left_cancel₀ (wpos j).ne'
    exact (congrFun hx j).trans ((twoK_cut z (i := j) (N := N) (by unfold N; omega)).trans
      (congrFun hw j))
  rw [← K_cut T z i (N := N) le_rfl, T.operator (cut z N) v rfl,
    ← T.number _ v hx]
  simp only [Tensor.total, ha]

/-! ## The one-site forms -/

theorem column_moment {u : Modes} (hu : formDomain u) (m : ℕ) :
    moment (fun n => u (n,m)) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((show Summable (fun i => (weight i * u i)^2) from hu).prod_symm.prod_factor m)
  intro n
  unfold weight
  dsimp only [Prod.swap]
  rw [mul_pow, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem swap_domain {u : Modes} (hu : formDomain u) :
    formDomain (fun i => u i.swap) := by
  apply (show Summable (fun i => (weight i * u i)^2) from hu).prod_symm.congr
  intro i
  simp only [weight, Prod.fst_swap, Prod.snd_swap, add_comm (i.2:ℝ) (i.1:ℝ)]

theorem growth (J μ : ℝ) (L : ℝ → ℝ) (α : ℝ) :
    ∃ C : ℝ, ∀ n : ℕ, |Regularity.δ J μ L α n| ≤ C * ((n:ℝ)+1)^2 := by
  refine ⟨|J-μ-1/2| + 1/2 + |J*α^2-L α|, fun n => ?_⟩
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hw : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith
  have h1 : (1:ℝ) ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have he : Regularity.δ J μ L α n =
      (J-μ-1/2) * n + (n:ℝ)^2/2 + (J*α^2-L α) := by
    unfold Regularity.δ Phase.V
    ring
  rw [he, add_mul, add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    (le_mul_of_one_le_right (abs_nonneg _) h1)
  · rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  · rw [abs_of_nonneg (by positivity)]
    nlinarith

private theorem sqK_bound (a b c t r : ℝ) :
    ((a - r * (b + c)) / t)^2 ≤
      3 * ((a / t)^2 + r^2 * ((b / t)^2 + (c / t)^2)) := by
  rw [sub_div, mul_div_assoc, add_div]
  nlinarith only [sq_nonneg (a / t + r * (b / t)),
    sq_nonneg (a / t + r * (c / t)), sq_nonneg (r * (b / t) - r * (c / t))]

/-- The diagonal has quadratic growth. After division by the total
number weight the two ladder coefficients are bounded by one. -/
theorem column_bound (r : ℝ)
    (hδ : ∃ C : ℝ, ∀ n : ℕ, |δ n| ≤ C * ((n:ℝ)+1)^2) {u : Modes}
    (hu : formDomain u) :
    Summable (fun i : ℕ × ℕ =>
      (siteK δ r (fun n => u (n,i.2)) i.1 / ((i.1:ℝ)+i.2+1))^2) := by
  obtain ⟨C,hC⟩ := hδ
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hw (i) : 1 ≤ weight i := by unfold weight; simp; positivity
  have su : Summable (fun i => (u i)^2) :=
    Tensor.summable_sq (⟨u, mem hu⟩ : Tensor.Double)
  change Summable (fun i => (weight i * u i)^2) at hu
  have up : Summable (fun i : ℕ × ℕ => (u (i.1+1,i.2))^2) := by
    refine su.comp_injective (i := fun i : ℕ × ℕ => (i.1+1,i.2)) ?_
    intro a b h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) h₂
  have dn : Summable (fun i : ℕ × ℕ => (u (i.1-1,i.2))^2) := by
    obtain ⟨rows, sums⟩ := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp su
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun n => rows (n-1), (summable_nat_add_iff 1).mp (by simpa using sums)⟩
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
    (((hu.mul_left (C^2)).add ((up.add dn).mul_left (r^2))).mul_left 3)
  intro i
  have hn : (i.1:ℝ)+1 ≤ weight i := by
    unfold weight
    linarith only [Nat.cast_nonneg (α := ℝ) i.2]
  have hs (x y : ℝ) (hx : x ≤ weight i) :
      (Real.sqrt x * y / weight i)^2 ≤ y^2 := by
    have hsx := Real.sqrt_le_iff.mpr ⟨(wpos i).le,
      hx.trans (by nlinarith only [hw i])⟩
    rw [sq_le_sq, abs_div, abs_of_pos (wpos i), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (wpos i), mul_comm |y|]
    exact mul_le_mul_of_nonneg_right hsx (abs_nonneg _)
  have hd : (δ i.1 * u i / weight i)^2 ≤ C^2 * (weight i * u i)^2 := by
    rw [← mul_pow, sq_le_sq, abs_div, abs_of_pos (wpos i), abs_mul, abs_mul C,
      abs_of_nonneg hc, abs_mul, abs_of_pos (wpos i), div_le_iff₀ (wpos i)]
    calc
      _ ≤ C * (weight i)^2 * |u i| :=
        mul_le_mul_of_nonneg_right ((hC _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) hc)) (abs_nonneg _)
      _ = _ := by ring
  exact (sqK_bound (δ i.1 * u i) (lower (fun n => u (n,i.2)) i.1)
    (raiseOp (fun n => u (n,i.2)) i.1) (weight i) r).trans
    (mul_le_mul_of_nonneg_left (add_le_add hd
      (mul_le_mul_of_nonneg_left (add_le_add (hs _ _ hn)
        (hs _ _ ((le_add_of_nonneg_right zero_le_one).trans hn))) (sq_nonneg r))) (by norm_num))

/-! ## Pairing and summing -/

private theorem pair (p q : Tensor.Double) {u v : Modes}
    (hp : Tensor.total u = (p : Modes)) (hq : v = Tensor.total q) :
    HasSum (fun i => u i * v i) ⟪p,q⟫ := by
  apply (Tensor.hasSum_dot p q).congr_fun
  intro i
  rw [← hp, hq]
  unfold Tensor.total
  ring

private theorem components (r : ℝ) (hδ : ∃ C : ℝ, ∀ n : ℕ, |δ n| ≤ C * ((n:ℝ)+1)^2)
    {z : Modes} (hform : formDomain z) :
    ∃ a b : Tensor.Double,
      (fun i : Index => siteK δ r (fun n => z (n,i.2)) i.1) = Tensor.total a ∧
      (fun i : Index => siteK δ r (fun m => z (i.1,m)) i.2) = Tensor.total b := by
  let A : Modes := fun i => siteK δ r (fun n => z (n,i.2)) i.1
  let B : Modes := fun i => siteK δ r (fun m => z (i.1,m)) i.2
  have ha : Summable (fun i => (A i / weight i)^2) := column_bound r hδ hform
  have hb : Summable (fun i => (B i / weight i)^2) := by
    apply (column_bound r hδ (swap_domain hform)).prod_symm.congr
    intro i
    change (B i / ((i.2:ℝ)+i.1+1))^2 = _
    rw [add_comm (i.2:ℝ) (i.1:ℝ)]
    rfl
  let a : Tensor.Double := ⟨_, Tensor.mem_two ha⟩
  let b : Tensor.Double := ⟨_, Tensor.mem_two hb⟩
  have hA : A = Tensor.total a := funext fun i => (mul_div_cancel₀ (A i) (wpos i).ne').symm
  have hB : B = Tensor.total b := funext fun i => (mul_div_cancel₀ (B i) (wpos i).ne').symm
  exact ⟨a, b, hA, hB⟩

private theorem preimage {u : Modes} (hu : formDomain u) :
    ∃ z p : Tensor.Double, (T.U z : Modes) = u ∧ Tensor.total u = (T.U p : Modes) ∧
      Tensor.total z = (p : Modes) ∧ formDomain z := by
  obtain ⟨z, hz⟩ := surjective T (⟨u, mem hu⟩ : Tensor.Double)
  obtain ⟨p, hp⟩ := surjective T (⟨Tensor.total u, Tensor.mem_two hu⟩ : Tensor.Double)
  have hzu : (T.U z : Modes) = u := congrArg (fun x : Tensor.Double => (x : Modes)) hz
  have hpu : Tensor.total u = (T.U p : Modes) := by rw [hp]
  have hzp := inverse_number T z p (by rw [hzu, hpu])
  have hform : formDomain z := by
    change Summable (fun i => Tensor.total z i ^ 2)
    rw [hzp]
    exact Tensor.summable_sq p
  exact ⟨z, p, hzu, hpu, hzp, hform⟩

private theorem rows {f : Modes} {t : ℝ} (h : HasSum f t) :
    HasSum (fun n => ∑' m, f (n,m)) t := by
  rw [← h.tsum_eq, h.summable.tsum_prod]
  exact h.summable.prod.hasSum

private theorem columns {f : Modes} {t : ℝ} (h : HasSum f t) :
    HasSum (fun m => ∑' n, f (n,m)) t := by
  have he : HasSum (fun i : Index => f i.swap) t := by
    rw [← h.tsum_eq, ← (Equiv.prodComm ℕ ℕ).tsum_eq f]
    exact h.summable.prod_symm.hasSum
  exact rows he

private theorem add_components {z : Modes} {a b : Tensor.Double}
    (hA : (fun i : Index => siteK δ r (fun n => z (n,i.2)) i.1) = Tensor.total a)
    (hB : (fun i : Index => siteK δ r (fun m => z (i.1,m)) i.2) = Tensor.total b) :
    Tensor.twoK δ r z = Tensor.total (a+b) := by
  have he : Tensor.siteK = siteK := rfl
  funext i
  rw [Tensor.twoK, he]
  exact (congrArg₂ (· + ·) (congrFun hA i) (congrFun hB i)).trans
    (mul_add (weight i) (a i) (b i)).symm

private theorem rotated_sum {u : Modes} {z p a b : Tensor.Double}
    (hzu : (T.U z : Modes) = u)
    (hpu : Tensor.total u = (T.U p : Modes))
    (hs : Tensor.twoK δ r z = Tensor.total (a+b)) :
    energy d r u = ⟪p,a⟫ + ⟪p,b⟫ := by
  have hK : K d r u = Tensor.total (T.U (a+b)) := by
    rw [← hzu]
    exact dual_operator T z _ hs
  have rotated := pair (T.U p) (T.U (a+b)) hpu hK
  rw [T.U.inner_map_map, inner_add_right] at rotated
  exact rotated.tsum_eq

private theorem left_sum {z : Modes} {p a : Tensor.Double}
    (hzp : Tensor.total z = (p : Modes))
    (hA : (fun i : Index => siteK δ r (fun n => z (n,i.2)) i.1) = Tensor.total a) :
    HasSum (fun m => Bridge.siteEnergy δ r (fun n => z (n,m))) ⟪p,a⟫ := by
  unfold Bridge.siteEnergy
  exact columns (pair p a hzp hA)

private theorem right_sum {z : Modes} {p b : Tensor.Double}
    (hzp : Tensor.total z = (p : Modes))
    (hB : (fun i : Index => siteK δ r (fun m => z (i.1,m)) i.2) = Tensor.total b) :
    HasSum (fun n => Bridge.siteEnergy δ r (fun m => z (n,m))) ⟪p,b⟫ := by
  unfold Bridge.siteEnergy
  exact rows (pair p b hzp hB)

private theorem row_moment {u : Modes} (hu : formDomain u) (n : ℕ) :
    moment (fun m => u (n,m)) := column_moment (swap_domain hu) n

/-- Decompose the rotated form into absolutely convergent row and column
forms. No positivity or spectral hypothesis on the one-site problem enters. -/
theorem decomposes (hδ : ∃ C : ℝ, ∀ n : ℕ, |δ n| ≤ C * ((n:ℝ)+1)^2) :
    Bridge.Decomposes T := by
  intro u hu
  obtain ⟨z, p, hzu, hpu, hzp, hform⟩ := preimage T hu
  obtain ⟨a,b,hA,hB⟩ := components r hδ hform
  have rotated := rotated_sum T hzu hpu (add_components hA hB)
  have left := left_sum hzp hA
  have right := right_sum hzp hB
  refine ⟨z, hzu, column_moment hform, row_moment hform,
    left.summable, right.summable, ?_⟩
  rw [rotated, left.tsum_eq, right.tsum_eq]

/-- The diagonal of the shifted Gutzwiller operator satisfies the required bound
for every choice of parameters and every energy shift. -/
theorem physical {J μ α : ℝ} {L : ℝ → ℝ}
    (R : Tensor.Rotation (Regularity.δ J μ L α) r (K d r) destroy create) :
    Bridge.Decomposes R :=
  decomposes R (growth J μ L α)

end
end Gutzwiller.Decomposition
