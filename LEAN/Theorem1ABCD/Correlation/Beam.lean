import Theorem1ABCD.Correlation.Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Real two-mode transform

V acts on all real coefficient sequences and B is its restriction to ℓ².
The rows are obtained by normalized sum and difference lowerings at the
vacuum. The two commutators give the corresponding creation laws. The
recurrences give the involution and the exchange parity before any norm
estimate. Norm preservation is first proved on finite number sectors,
then on the full square-summable space.

The sign change converting the difference mode to the convention of
the strict correlation proof is separate.
-/

namespace Gutzwiller.Beam
noncomputable section

open Tensor Real Finset

abbrev Op := Modes → Modes

def first (a : (ℕ → ℝ) → ℕ → ℝ) (u : Modes) (i : ℕ × ℕ) :=
  a (fun n => u (n,i.2)) i.1

def second (a : (ℕ → ℝ) → ℕ → ℝ) (u : Modes) (i : ℕ × ℕ) :=
  a (fun m => u (i.1,m)) i.2

def symmetric (a : (ℕ → ℝ) → ℕ → ℝ) (u : Modes) (i : ℕ × ℕ) : ℝ :=
  (√2/2) * (first a u i + second a u i)

/-- Lowering in the sum mode. -/
def plus : Modes →ₗ[ℝ] Modes where
  toFun := symmetric lower
  map_add' := by
    intro u v
    funext ⟨n,m⟩
    simp only [symmetric, first, second, lower, Pi.add_apply]
    ring
  map_smul' := by
    intro s u
    funext ⟨n,m⟩
    change symmetric lower (s • u) (n,m) = s * symmetric lower u (n,m)
    simp only [symmetric, first, second, lower, Pi.smul_apply, smul_eq_mul]
    ring

/-- Lowering in the difference mode. -/
def minus : Modes →ₗ[ℝ] Modes where
  toFun := relative lower
  map_add' := by
    intro u v
    funext ⟨n,m⟩
    simp only [relative, lower, Pi.add_apply]
    ring
  map_smul' := by
    intro s u
    funext ⟨n,m⟩
    change relative lower (s • u) (n,m) = s * relative lower u (n,m)
    simp only [relative, lower, Pi.smul_apply, smul_eq_mul]
    ring

theorem commute (u : Modes) : plus (minus u) = minus (plus u) := by
  funext ⟨n,m⟩
  change symmetric lower (relative lower u) (n,m) = relative lower (symmetric lower u) (n,m)
  simp only [symmetric, relative, first, second, lower]
  ring

/-- Each row is built by applying the normalized lowerings at the vacuum.
    The adjoint column is built by the corresponding creations. -/
def row : ℕ → ℕ → Modes →ₗ[ℝ] ℝ
  | 0, 0 => LinearMap.proj (0,0)
  | 0, m+1 => (√((m:ℝ)+1))⁻¹ • (row 0 m).comp minus
  | n+1, m => (√((n:ℝ)+1))⁻¹ • (row n m).comp plus

def V : Modes →ₗ[ℝ] Modes := LinearMap.pi (fun i : ℕ × ℕ => row i.1 i.2)

theorem vacuum (u : Modes) : V u (0,0) = u (0,0) := by
  change row 0 0 u = _
  rw [row]
  rfl

theorem next_first (u : Modes) (n m : ℕ) :
    V u (n+1,m) = (√((n:ℝ)+1))⁻¹ * V (plus u) (n,m) := by
  change row (n+1) m u = _
  rw [row]
  rfl

theorem next_second (u : Modes) (n m : ℕ) :
    V u (n,m+1) = (√((m:ℝ)+1))⁻¹ * V (minus u) (n,m) := by
  induction n generalizing u with
  | zero =>
    change row 0 (m+1) u = _
    rw [row]
    rfl
  | succ k ih =>
    rw [next_first, ih, next_first, commute]
    ring

theorem sum_low (u : Modes) : V (symmetric lower u) = first lower (V u) := by
  funext ⟨n,m⟩
  change V (plus u) (n,m) = √((n:ℝ)+1) * V u (n+1,m)
  rw [next_first, mul_inv_cancel_left₀ (by positivity : √((n:ℝ)+1) ≠ 0)]

theorem diff_low (u : Modes) : V (relative lower u) = second lower (V u) := by
  funext ⟨n,m⟩
  change V (minus u) (n,m) = √((m:ℝ)+1) * V u (n,m+1)
  rw [next_second, mul_inv_cancel_left₀ (by positivity : √((m:ℝ)+1) ≠ 0)]

/-- The two lowering recurrences and the vacuum value determine an
    operator on all sequences. -/
theorem by_lowering (F G : Op)
    (z : ∀ u, F u (0,0) = G u (0,0))
    (p : ∀ n m : ℕ, (∀ u, F u (n,m) = G u (n,m)) → ∀ u,
      first lower (F u) (n,m) = first lower (G u) (n,m))
    (q : ∀ m : ℕ, (∀ u, F u (0,m) = G u (0,m)) → ∀ u,
      second lower (F u) (0,m) = second lower (G u) (0,m)) :
    ∀ u, F u = G u := by
  intro u
  funext ⟨n,m⟩
  induction n generalizing u with
  | zero =>
    induction m generalizing u with
    | zero => exact z u
    | succ k ih => exact mul_left_cancel₀ (by positivity : √((k:ℝ)+1) ≠ 0) (q k ih u)
  | succ k ih => exact mul_left_cancel₀ (by positivity : √((k:ℝ)+1) ≠ 0) (p k m ih u)

private theorem halfSq : (√2/2 : ℝ)^2 = 1/2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem first_low (u : Modes) : V (first lower u) = symmetric lower (V u) := by
  have H : first lower u = (√2/2 : ℝ) • (symmetric lower u + relative lower u) := by
    funext ⟨n,m⟩
    simp only [symmetric, first, second, relative, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    linear_combination (-2 * lower (fun k => u (k,m)) n) * halfSq
  rw [H, map_smul, map_add, sum_low, diff_low]
  rfl

theorem second_low (u : Modes) : V (second lower u) = relative lower (V u) := by
  have H : second lower u = (√2/2 : ℝ) • (symmetric lower u - relative lower u) := by
    funext ⟨n,m⟩
    simp only [symmetric, first, second, relative, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    linear_combination (-2 * lower (fun k => u (n,k)) m) * halfSq
  rw [H, map_smul, map_sub, sum_low, diff_low]
  rfl

theorem involution (u : Modes) : V (V u) = u := by
  apply by_lowering (fun v => V (V v)) (fun v => v) _ _ _ u
  all_goals dsimp only
  · intro v
    rw [vacuum, vacuum]
  · intro n m ih v
    rw [← sum_low, ← first_low, ih]
  · intro m ih v
    rw [← diff_low, ← second_low, ih]

private theorem occupation (v : ℕ → ℝ) (n : ℕ) :
    raiseOp (lower v) n = n * v n := by
  cases n with
  | zero => simp [raiseOp]
  | succ k =>
    simp only [raiseOp, lower, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]

private theorem ccr (v : ℕ → ℝ) (n : ℕ) :
    lower (raiseOp v) n = raiseOp (lower v) n + v n := by
  rw [occupation]
  simp only [lower, raiseOp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  ring

private def combo (s : ℝ) (a : (ℕ → ℝ) → ℕ → ℝ) (u : Modes) (i : ℕ × ℕ) :=
  (√2/2) * (first a u i + s * second a u i)

private theorem combo_plus (a : (ℕ → ℝ) → ℕ → ℝ) :
    combo 1 a = symmetric a := by
  funext u i
  simp [combo, symmetric]

private theorem combo_minus (a : (ℕ → ℝ) → ℕ → ℝ) :
    combo (-1) a = relative a := by
  funext u i
  simp [combo, relative, first, second, sub_eq_add_neg]

private theorem commutator (s t : ℝ) (u : Modes) :
    combo s lower (combo t raiseOp u) =
      combo t raiseOp (combo s lower u) + ((1+s*t)/2) • u := by
  funext ⟨n,m⟩
  have h := ccr (fun k => u (k,m)) n
  have g := ccr (fun k => u (n,k)) m
  simp only [combo, first, second, lower, raiseOp, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h g ⊢
  linear_combination (√2/2)^2 * h + ((√2/2)^2 * s * t) * g +
    ((1+s*t) * u (n,m)) * halfSq

theorem sum_high (u : Modes) : V (symmetric raiseOp u) = first raiseOp (V u) := by
  apply by_lowering (fun v => V (symmetric raiseOp v)) (fun v => first raiseOp (V v)) _ _ _ u
  all_goals dsimp only
  · intro v
    rw [vacuum]
    simp [symmetric, first, second, raiseOp]
  · intro n m ih v
    have H := commutator 1 1 v
    norm_num [combo_plus] at H
    rw [← sum_low, H, map_add, Pi.add_apply, ih, sum_low]
    exact (ccr (fun k => V v (k,m)) n).symm
  · intro m ih v
    have H := commutator (-1) 1 v
    norm_num [combo_plus, combo_minus] at H
    rw [← diff_low, H, ih, diff_low]
    simp [first, second, raiseOp, lower]

theorem diff_high (u : Modes) : V (relative raiseOp u) = second raiseOp (V u) := by
  apply by_lowering (fun v => V (relative raiseOp v)) (fun v => second raiseOp (V v)) _ _ _ u
  all_goals dsimp only
  · intro v
    rw [vacuum]
    simp [relative, second, raiseOp]
  · intro n m ih v
    have H := commutator 1 (-1) v
    norm_num [combo_plus, combo_minus] at H
    rw [← sum_low, H, ih, sum_low]
    simp only [first, second, raiseOp, lower]
    ring
  · intro m ih v
    have H := commutator (-1) (-1) v
    norm_num [combo_minus] at H
    rw [← diff_low, H, map_add, Pi.add_apply, ih, diff_low]
    exact (ccr (fun k => V v (0,k)) m).symm

theorem parity (u : Modes) (n m : ℕ) :
    V (fun i => u (i.2,i.1)) (n,m) = (-1:ℝ)^m * V u (n,m) := by
  induction n generalizing u with
  | zero =>
    induction m generalizing u with
    | zero => simp [vacuum]
    | succ k ih =>
      have h : minus (fun i => u (i.2,i.1)) = -(fun i => minus u (i.2,i.1)) := by
        funext ⟨a,b⟩
        change relative lower (fun i => u (i.2,i.1)) (a,b) = -relative lower u (b,a)
        simp only [relative, lower]
        ring
      rw [next_second, next_second u, h, map_neg, Pi.neg_apply, ih, pow_succ]
      ring
  | succ k ih =>
    have h : plus (fun i => u (i.2,i.1)) = fun i => plus u (i.2,i.1) := by
      funext ⟨a,b⟩
      change symmetric lower (fun i => u (i.2,i.1)) (a,b) = symmetric lower u (b,a)
      simp only [symmetric, first, second, lower]
      ring
    rw [next_first, next_first u, h, ih]
    ring

theorem number (u : Modes) : V (total u) = total (V u) := by
  have H : total u =
      symmetric raiseOp (symmetric lower u) + relative raiseOp (relative lower u) + u := by
    funext ⟨n,m⟩
    have h := occupation (fun k => u (k,m)) n
    have g := occupation (fun k => u (n,k)) m
    simp only [symmetric, first, second, relative, total, lower, raiseOp, Pi.add_apply] at h g ⊢
    linear_combination -2 * (√2/2)^2 * h - 2 * (√2/2)^2 * g -
      (2*((n:ℝ)+m)*u (n,m)) * halfSq
  rw [H, map_add, map_add, sum_high, diff_high, sum_low, diff_low]
  funext ⟨n,m⟩
  change raiseOp (lower (fun k => V u (k,m))) n + raiseOp (lower (fun k => V u (n,k))) m +
    V u (n,m) = ((n:ℝ)+m+1)*V u (n,m)
  rw [occupation, occupation]
  ring

/-! ## Orthogonality on every finite particle sector -/

def mass (u : Modes) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), (u (n,N-n))^2

private theorem first_mass (u : Modes) (N : ℕ) :
    mass (first lower u) N =
      ∑ n ∈ range (N+1+1), (n:ℝ) * (u (n,N+1-n))^2 := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, mass]
  apply sum_congr rfl
  intro n _
  simp only [first, lower, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1),
    Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right]

private theorem second_mass (u : Modes) (N : ℕ) :
    mass (second lower u) N =
      ∑ n ∈ range (N+1+1), ((N:ℝ)+1-n) * (u (n,N+1-n))^2 := by
  rw [sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero, mass]
  apply sum_congr rfl
  intro n hn
  have h : n ≤ N := by simp at hn; omega
  change (√(((N-n:ℕ):ℝ)+1) * u (n,N-n+1))^2 = _
  rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_sub h,
    show N+1-n = N-n+1 by omega, show (N:ℝ)-n+1 = (N:ℝ)+1-n by ring]

theorem mass_recurrence (u : Modes) (N : ℕ) :
    mass (first lower u) N + mass (second lower u) N = ((N:ℝ)+1) * mass u (N+1) := by
  rw [first_mass, second_mass, ← sum_add_distrib, mass, Finset.mul_sum]
  apply sum_congr rfl
  intro n _
  ring

private theorem split_mass (u : Modes) (N : ℕ) :
    mass (symmetric lower u) N + mass (relative lower u) N =
    mass (first lower u) N + mass (second lower u) N := by
  simp only [mass, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  change ((√2/2)*(first lower u (n,N-n) + second lower u (n,N-n)))^2 +
      ((√2/2)*(first lower u (n,N-n) - second lower u (n,N-n)))^2 = _
  rw [mul_pow, mul_pow, halfSq]
  ring

/-- Isometry on each sector, proved without an infinite rearrangement. -/
theorem mass_preserved (u : Modes) (N : ℕ) : mass (V u) N = mass u N := by
  induction N generalizing u with
  | zero => simp [mass, vacuum]
  | succ k ih =>
    apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
    rw [← mass_recurrence, ← mass_recurrence, ← sum_low, ← diff_low, ih, ih, split_mass]

private theorem fin_heq {n m k : ℕ} (e : n = m) (a : k < n) (b : k < m) :
    HEq (⟨k,a⟩ : Fin n) (⟨k,b⟩ : Fin m) := by subst m; rfl

/-- Reindex occupations by total number and first occupation. -/
def sectors : (Σ n : ℕ, Fin (n+1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val,p.1-p.2.val)
  invFun i := ⟨i.1+i.2, ⟨i.1,by omega⟩⟩
  left_inv := by
    rintro ⟨n,k,h⟩
    dsimp only
    have e : k + (n-k) = n := by omega
    apply Sigma.ext e
    exact fin_heq (congrArg (· + 1) e) _ _
  right_inv := by rintro ⟨n,m⟩; simp

theorem sector_tsum (u : Modes) (N : ℕ) :
    (∑' k : Fin (N+1), (u (sectors ⟨N,k⟩))^2) = mass u N := by
  rw [tsum_fintype, mass, Finset.sum_range]
  rfl

theorem mass_summable_iff (u : Modes) :
    Summable (fun i => (u i)^2) ↔ Summable (mass u) := by
  rw [← sectors.summable_iff]
  change Summable (fun p : (Σ n : ℕ, Fin (n+1)) => (u (sectors p))^2) ↔ _
  rw [summable_sigma_of_nonneg (f := fun p : (Σ n : ℕ, Fin (n+1)) => (u (sectors p))^2)
    (fun _ => sq_nonneg _)]
  simp only [sector_tsum]
  exact ⟨And.right, fun h => ⟨fun _ => (hasSum_fintype _).summable, h⟩⟩

theorem mass_tsum {u : Modes} (h : Summable (fun i => (u i)^2)) :
    ∑' i, (u i)^2 = ∑' N, mass u N := by
  rw [← sectors.tsum_eq]
  have hs := sectors.summable_iff.mpr h
  exact hs.tsum_sigma.trans (tsum_congr (fun N => sector_tsum u N))

theorem summable_V (u : Double) : Summable (fun i => V u i ^ 2) := by
  rw [mass_summable_iff, show mass (V u) = mass u by funext N; exact mass_preserved u N]
  exact (mass_summable_iff _).mp (summable_sq u)

private theorem norm_sq (u : Double) : ‖u‖^2 = ∑' i, (u i)^2 := by
  rw [← real_inner_self_eq_norm_sq, ← (hasSum_dot u u).tsum_eq]
  simp only [sq]

/-- The extension to the complete two-mode Hilbert space. -/
def B : Double →ₗᵢ[ℝ] Double where
  toFun u := ⟨V u, mem_two (summable_V u)⟩
  map_add' u v := lp.ext (V.map_add u v)
  map_smul' s u := lp.ext (V.map_smul s u)
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq, norm_sq]
    change (∑' i, V u i ^ 2) = _
    rw [mass_tsum (summable_V u), mass_tsum (summable_sq u)]
    exact tsum_congr fun N => mass_preserved u N

theorem B_apply (u : Double) : ⇑(B u) = V u := rfl
theorem B_involution (u : Double) : B (B u) = u := lp.ext (involution u)

end
end Gutzwiller.Beam
