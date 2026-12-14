import Phase
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Fourth-order perturbation of the atomic ground state

This file accompanies the zero-source and cubic-response lemmas of the
Gutzwiller ground-state paper. All occupations are natural numbers and the
parameters are real. We work coordinatewise, with Φ = a + a* and the
Hamiltonian V − J α Φ + J α² in units U = 1.

* `gap_positive` and `reduced_inverse` justify inversion at the simple atomic
  minimizer. `particle_hole_sum` gives the sum in eq:ground-susceptibility-sum.
* `coefficient_equations` and `unique_energy` solve the formal eigenvalue
  equations to fourth order with ground coordinate fixed at one.
* `fourth_energy` and `kato_paths` give the reduced-resolvent and occupation
  expressions in eq:ground-quartic-resolvent and eq:ground-quartic-coefficient.
* `kato_positive` covers the vacuum, one particle and higher occupations.
  `fourth_positive` and `cubic_positive` give the signs of the two scaled
  coefficients in the cubic-response lemma.

The link between these formal coefficients and the analytic eigenvalue
branch, including uniform Taylor remainder bounds, is outside this file.
-/

namespace Gutzwiller.Quartic

noncomputable section

/-- Use the same on-site energy and occupation as the zero-source calculation. -/
abbrev V := Phase.V
abbrev occupation := Phase.n₀

/-- A gap is indexed by the target occupation k. -/
def gap (J μ : ℝ) (n k : ℕ) : ℝ := V J μ k - V J μ n

theorem gap_factor (J μ : ℝ) (n k : ℕ) :
    gap J μ n k = ((k:ℝ)-n) * (((k:ℝ)+n-1)/2 - (μ-J)) := by
  rw [gap, Phase.atomic_difference]
  ring

theorem particle (J μ : ℝ) (n : ℕ) :
    gap J μ n (n+1) = n + J - μ :=
  Phase.particle_gap J μ n

theorem hole (J μ : ℝ) {n : ℕ} (h : 1 ≤ n) :
    gap J μ n (n-1) = μ-J-n+1 :=
  Phase.hole_gap J μ h

theorem gap_sum (J μ : ℝ) {n : ℕ} (h : 1 ≤ n) :
    gap J μ n (n+1) + gap J μ n (n-1) = 1 := by
  rw [particle, hole J μ h]
  ring

theorem two_particles (J μ : ℝ) (n : ℕ) :
    gap J μ n (n+2) = 2 * gap J μ n (n+1) + 1 := by
  rw [particle, gap_factor]
  push_cast
  ring

theorem two_holes (J μ : ℝ) {n : ℕ} (h : 2 ≤ n) :
    gap J μ n (n-2) = 2 * gap J μ n (n-1) + 1 := by
  rw [hole J μ (by omega : 1 ≤ n), gap_factor, Nat.cast_sub h]
  push_cast
  ring

/-- A nondegenerate atomic ground state has strictly positive gaps to all
    other occupations, including the case μ < J. -/
theorem gap_positive {J μ : ℝ} (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ))
    {n k : ℕ} (hn : occupation J μ = n) (hk : k ≠ n) : 0 < gap J μ n k := by
  subst n
  exact sub_pos.mpr (Phase.atomic_strict (J := J) (μ := μ) hk fun h =>
    h.1.elim fun i hi => simple i hi)

def ket (n : ℕ) : ℕ → ℝ := fun k => if k = n then 1 else 0

def field (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (k + 1) * u (k + 1) + Real.sqrt k * u (k - 1)

def diagonal (w u : ℕ → ℝ) (k : ℕ) : ℝ := w k * u k

theorem single (w : ℕ → ℝ) (n : ℕ) :
    field (diagonal w (field (ket n))) n =
      (n+1 : ℝ) * w (n+1) + (n:ℝ) * w (n-1) := by
  cases n with
  | zero => simp [field, diagonal, ket]
  | succ k =>
    simp (disch := omega) [field, diagonal, ket, if_neg]
    ring_nf
    simp (disch := positivity) only [Real.sq_sqrt]
    ring

theorem double (w : ℕ → ℝ) (n : ℕ) (hw : w n = 0) :
    field (diagonal w (field (diagonal w (field (diagonal w (field (ket n))))))) n =
      ((n:ℝ)+1) * (n+2:ℝ) * (w (n+1))^2 * w (n+2) +
      (n:ℝ) * (n-1:ℝ) * (w (n-1))^2 * w (n-2) := by
    rcases n with _ | _ | k
    all_goals simp (disch := omega) [field, diagonal, ket, hw, if_neg]
    all_goals ring_nf
    all_goals simp (disch := positivity) only [Real.sq_sqrt]
    all_goals ring

/-- Entries of the reduced resolvent. The ground-state entry is zero. -/
def weight (J μ : ℝ) (n k : ℕ) : ℝ :=
  if k = n then 0 else (gap J μ n k)⁻¹

theorem weight_eq (J μ : ℝ) (n k : ℕ) :
    weight J μ n k = (gap J μ n k)⁻¹ := by
  by_cases hk : k = n
  · subst k
    simp [weight, gap]
  · simp [weight, hk]

/-- Matrix element with two field insertions and one resolvent. -/
def loop (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  field (diagonal w (field (ket n))) n

/-- Matrix element with four field insertions and three resolvents. -/
def chain (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  field (diagonal w (field (diagonal w (field (diagonal w (field (ket n))))))) n

/-- The right side of the reduced-resolvent formula, in units of J⁴. -/
def kato (J μ : ℝ) (n : ℕ) : ℝ :=
  let w := weight J μ n
  loop w n * loop (fun k => (w k)^2) n - chain w n

/-- The displayed sum over gaps. For n = 0 or 1 an absent contribution
    vanishes by its ladder factor. Natural subtraction stays in ℕ. -/
def paths (s p q r t : ℝ) : ℝ :=
  ((s+1)/p + s/q) * ((s+1)/p^2 + s/q^2) -
  (s+1)*(s+2)/(p^2*r) - s*(s-1)/(q^2*t)

/-- Occupation expansion of the Kato expression. -/
theorem kato_paths (J μ : ℝ) (n : ℕ) :
    kato J μ n = paths n (gap J μ n (n+1)) (gap J μ n (n-1))
      (gap J μ n (n+2)) (gap J μ n (n-2)) := by
  have hw : weight J μ n n = 0 := by simp [weight]
  dsimp only [kato, loop, chain]
  rw [single, single, double _ _ hw]
  simp only [paths, weight_eq, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- The diagonal matrix element of the perturbation vanishes. -/
theorem field_diagonal (n : ℕ) : field (ket n) n = 0 := by
  cases n with
  | zero => simp [field, ket]
  | succ k => simp (disch := omega) [field, ket]

/-- The second-order loop matches the susceptibility expression in Phase.lean.
    This is the finite sum before the nondegenerate hypothesis is applied. -/
theorem particle_hole_sum (J μ : ℝ) (n : ℕ) :
    J * loop (weight J μ n) n =
      J * ((n:ℝ)+1) / (V J μ (n+1)-V J μ n) +
      if n = 0 then 0 else J * n / (V J μ (n-1)-V J μ n) := by
  unfold loop
  rw [single]
  simp only [weight_eq, gap, div_eq_mul_inv]
  split
  · subst n
    simp
  · ring

/-- Resolvent inversion on the complement of the ground vector. -/
theorem reduced_inverse {J μ : ℝ} (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ))
    {n : ℕ} (hn : occupation J μ = n) (u : ℕ → ℝ) (k : ℕ) :
    gap J μ n k * diagonal (weight J μ n) u k = u k - ket n k * u n := by
  by_cases hk : k = n
  · subst k
    simp [gap, ket]
  · have h := (gap_positive simple hn hk).ne'
    rw [diagonal, weight_eq, ← mul_assoc, mul_inv_cancel₀ h]
    simp [ket, hk]

/-! ## Coefficient equations in intermediate normalization -/

/-- Coefficients u₁ through u₄ of a formal eigenvector, normalized by u₀ = |n⟩
    and uⱼ(n) = 0 for j > 0. The sequence w gives the reduced resolvent. -/
def u₁ (J : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  diagonal w (fun k => J * field (ket n) k)

def e₂ (J : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  J - J * field (u₁ J w n) n

def u₂ (J : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  diagonal w (fun k => J * field (u₁ J w n) k)

def u₃ (J : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  diagonal w (fun k => J * field (u₂ J w n) k + (e₂ J w n - J) * u₁ J w n k)

def u₄ (J : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  diagonal w (fun k => J * field (u₃ J w n) k + (e₂ J w n - J) * u₂ J w n k)

theorem second_energy (J : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    e₂ J w n = J - J^2 * loop w n := by
  simp only [e₂, u₁, loop, field, diagonal]
  ring

private theorem odd_path (J : ℝ) (w : ℕ → ℝ) (n : ℕ) (hw : w n = 0) :
    field (u₂ J w n) n = 0 := by
  rcases n with _ | _ | k
  all_goals simp (disch := omega) [field, u₂, u₁, diagonal, ket, hw, if_neg]

/-- At the fourth step the term e₂ − J cancels the scalar shift.
    The two surviving contributions are exactly the Kato expression. -/
theorem fourth_energy (J μ : ℝ) (n : ℕ) :
    -J * field (u₃ J (weight J μ n) n) n = J^4 * kato J μ n := by
  simp only [u₃, u₂, u₁, second_energy, kato, loop, chain, field, diagonal]
  ring

/-- Each row is a coefficient of the eigenvalue equation at a fixed
    occupation k. The four rows correspond to orders one through four.
    This is a finite polynomial identity with no remainder estimate. -/
theorem coefficient_equations {J μ : ℝ} (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ))
    {n : ℕ} (hn : occupation J μ = n) (k : ℕ) :
    let w := weight J μ n
    let a := e₂ J w n
    let b := J^4 * kato J μ n
    gap J μ n k * u₁ J w n k = J * field (ket n) k ∧
    gap J μ n k * u₂ J w n k = J * field (u₁ J w n) k + (a-J) * ket n k ∧
    gap J μ n k * u₃ J w n k = J * field (u₂ J w n) k + (a-J) * u₁ J w n k ∧
    gap J μ n k * u₄ J w n k =
      J * field (u₃ J w n) k + (a-J) * u₂ J w n k + b * ket n k := by
  dsimp only
  have hw : weight J μ n n = 0 := by simp [weight]
  have h₁ : u₁ J (weight J μ n) n n = 0 := by simp [u₁, diagonal, hw]
  have h₂ : u₂ J (weight J μ n) n n = 0 := by simp [u₂, diagonal, hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u₁, reduced_inverse simple hn, field_diagonal]
    ring
  · rw [u₂, reduced_inverse simple hn, e₂]
    ring
  · rw [u₃, reduced_inverse simple hn, odd_path J _ _ hw, h₁]
    ring
  · rw [u₄, reduced_inverse simple hn, h₂, ← fourth_energy]
    ring

/-- The non-ground coordinates determine the normalized state correction,
    and the ground coordinate determines the energy correction. -/
theorem step_unique {J μ : ℝ} (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ))
    {n : ℕ} (hn : occupation J μ = n) {f v u : ℕ → ℝ} {a b : ℝ}
    (hv : v n = 0) (hu : u n = 0)
    (h : ∀ k, gap J μ n k * v k = f k + a * ket n k)
    (g : ∀ k, gap J μ n k * u k = f k + b * ket n k) :
    a = b ∧ v = u := by
  have he : a = b := by
    have H := h n
    have G := g n
    simp only [hv, hu, mul_zero, ket, if_true, mul_one] at H G
    exact add_left_cancel (H.symm.trans G)
  refine ⟨he, ?_⟩
  funext k
  by_cases hk : k = n
  · rw [hk, hv, hu]
  · apply mul_left_cancel₀ (gap_positive simple hn hk).ne'
    rw [h, g, he]

/-- Any formal solution in intermediate normalization has these energy
    coefficients, including the vanishing first and third coefficients. -/
theorem unique_energy {J μ : ℝ} (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ))
    {n : ℕ} (hn : occupation J μ = n) {v₁ v₂ v₃ v₄ : ℕ → ℝ} {a b c d : ℝ}
    (z₁ : v₁ n = 0) (z₂ : v₂ n = 0) (z₃ : v₃ n = 0) (z₄ : v₄ n = 0)
    (h₁ : ∀ k, gap J μ n k * v₁ k = J * field (ket n) k + a * ket n k)
    (h₂ : ∀ k, gap J μ n k * v₂ k =
      J * field v₁ k + a * v₁ k + (b-J) * ket n k)
    (h₃ : ∀ k, gap J μ n k * v₃ k =
      J * field v₂ k + a * v₂ k + (b-J) * v₁ k + c * ket n k)
    (h₄ : ∀ k, gap J μ n k * v₄ k =
      J * field v₃ k + a * v₃ k + (b-J) * v₂ k + c * v₁ k + d * ket n k) :
    a = 0 ∧ b = J - J^2 * loop (weight J μ n) n ∧ c = 0 ∧ d = J^4 * kato J μ n := by
  let w := weight J μ n
  have hw : w n = 0 := by simp [w, weight]
  have eq := coefficient_equations simple hn
  obtain ⟨ha, rfl⟩ := step_unique simple hn (f := fun k => J * field (ket n) k)
    (b := 0) z₁ (show u₁ J w n n = 0 by simp [u₁, diagonal, hw]) h₁
    (by intro k; simpa only [zero_mul, add_zero] using (eq k).1)
  simp only [ha, zero_mul, add_zero] at h₂ h₃ h₄
  obtain ⟨hb, rfl⟩ := step_unique simple hn (f := fun k => J * field (u₁ J w n) k)
    (b := e₂ J w n - J) z₂ (show u₂ J w n n = 0 by simp [u₂, diagonal, hw]) h₂
    (fun k => (eq k).2.1)
  rw [hb] at h₃ h₄
  obtain ⟨hc, rfl⟩ := step_unique simple hn
    (f := fun k => J * field (u₂ J w n) k + (e₂ J w n - J) * u₁ J w n k)
    (b := 0) z₃ (show u₃ J w n n = 0 by simp [u₃, diagonal, hw]) h₃
    (by intro k; simpa only [zero_mul, add_zero] using (eq k).2.2.1)
  simp only [hc, zero_mul, add_zero] at h₄
  have hd := step_unique simple hn
    (f := fun k => J * field (u₃ J w n) k + (e₂ J w n - J) * u₂ J w n k)
    (b := J^4 * kato J μ n) z₄ (show u₄ J w n n = 0 by simp [u₄, diagonal, hw]) h₄
    (fun k => (eq k).2.2.2)
  exact ⟨ha, (sub_left_inj.mp hb).trans (second_energy J w n), hc, hd.1⟩

/-- No downward step is possible in the vacuum. -/
theorem vacuum_paths {p : ℝ} (q t : ℝ) (hp : 0 < p) :
    paths 0 p q (2*p+1) t = 1/(p^3 * (2*p+1)) := by
  unfold paths
  norm_num
  field_simp
  ring

/-- At one particle the chain through occupation −1 is absent. -/
theorem one_paths {p q : ℝ} (t : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) :
    paths 1 p q (2*p+1) t =
      2*(p+2)/(p^3*(2*p+1)) + 2/(p^2*q^2) + 1/q^3 := by
  calc
    _ = 2*(p+2)/(p^3*(2*p+1)) + 2*(p+q)/(p^2*q^2) + 1/q^3 := by
      unfold paths
      norm_num
      field_simp
      ring
    _ = _ := by rw [hs, mul_one]

/-- When both chains are present the final expression is a sum
    of three strictly positive terms. -/
theorem higher_paths (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) :
    paths s p q (2*p+1) (2*q+1) =
      (s+1)*(s*p+s+1)/(p^3*(2*p+1)) + s*((s+1)*q+s)/(q^3*(2*q+1)) +
      s*(s+1)/(p^2*q^2) := by
  calc
    _ = (s+1)*(s*p+s+1)/(p^3*(2*p+1)) + s*((s+1)*q+s)/(q^3*(2*q+1)) +
        s*(s+1)*(p+q)/(p^2*q^2) := by
      unfold paths
      field_simp
      ring
    _ = _ := by rw [hs, mul_one]

/-- Strict positivity for every nondegenerate atomic minimizer. -/
theorem kato_positive {J μ : ℝ} (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ)) :
    0 < kato J μ (occupation J μ) := by
  generalize hn : occupation J μ = n
  have hp := gap_positive simple hn (show n+1 ≠ n by omega)
  rw [kato_paths, two_particles]
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.cast_zero, vacuum_paths _ _ hp]
    positivity
  have hq := gap_positive simple hn (show n-1 ≠ n by omega)
  have hs := gap_sum J μ (show 1 ≤ n by omega)
  by_cases hn1 : n = 1
  · subst hn1
    rw [Nat.cast_one, one_paths _ hp hq hs]
    positivity
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [two_holes J μ (show 2 ≤ n by omega), higher_paths _ hp hq hs]
  positivity

/-- The factor 24 J⁴ restores the fourth derivative of the energy. -/
def fourth (J μ : ℝ) : ℝ := 24 * J^4 * kato J μ (occupation J μ)

theorem fourth_positive {J μ : ℝ} (hJ : 0 < J) (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ)) :
    0 < fourth J μ := by
  unfold fourth
  have := kato_positive simple
  positivity

/-- Coefficient of α³ in m₀'(0) α − m₀(α). -/
theorem cubic_positive {J μ : ℝ} (hJ : 0 < J) (simple : ∀ k : ℕ, μ - J ≠ (k:ℝ)) :
    0 < fourth J μ / (12*J) :=
  div_pos (fourth_positive hJ simple) (by positivity)

end
end Gutzwiller.Quartic
