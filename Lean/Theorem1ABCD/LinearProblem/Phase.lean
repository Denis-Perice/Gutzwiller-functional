import Mathlib.Data.Real.Archimedean
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-source susceptibility and the Mott boundary

The normalization is U = 1, J > 0. All parameters are real. Only the
susceptibility uses the extended real line, to include atomic degeneracy.

* `atomic_minimizers` proves the occupation claim after eq:bosons-number.
* `simpleResponse` and `chi` encode the analytic input in the lemma
  "Response at α = 0". The particle and hole terms use the actual gaps
  of V. The operator perturbation calculation is outside this module.
* `particle_hole` and `chi_on_lobe` simplify that formula.
* `critical_difference`, `above_lobe` and `chi_above_occupation` prove
  the two cases in Step 3. `phase_criterion` gives the stated equivalences.
* `mott_occupation`, `vacuum`, `supercritical_iff` and `threshold_iff`
  give the parameter conditions used in the proof of Theorem 1(c).
-/

noncomputable section
namespace Gutzwiller.Phase

/-- On-site interaction in units U = 1, eq:convention. -/
def V (J μ : ℝ) (n : ℕ) : ℝ := (J - μ) * n + (n : ℝ) * ((n : ℝ) - 1) / 2

/-- Natural-number ceiling is automatically clipped at zero, eq:bosons-number. -/
def n₀ (J μ : ℝ) : ℕ := ⌈μ - J⌉₊

/-- Atomic degeneracy includes the vacuum/one-particle tie. -/
def Degenerate (J μ : ℝ) : Prop := ∃ n : ℕ, μ - J = (n : ℝ)

/-- The lobe function and critical hopping, eq:lobes. We use Jc only at μ > 0. -/
def lobe (n : ℕ) (x : ℝ) : ℝ := x * (1 - x) / ((n : ℝ) + 1 - x)

def Jc (μ : ℝ) : ℝ := lobe ⌈μ⌉₊ (μ - ⌊μ⌋₊)

/-- The finite particle and hole sum in eq:particle-hole, with no hole at n = 0. -/
def simpleResponse (J μ : ℝ) (n : ℕ) : ℝ :=
  J * ((n : ℝ) + 1) / (V J μ (n + 1) - V J μ n) +
  if n = 0 then 0 else J * n / (V J μ (n - 1) - V J μ n)

/-- The perturbative input expressed as a function. At a tie the
susceptibility is infinite. Else one uses only the particle and hole gaps. -/
def chi (J μ : ℝ) : EReal :=
  if μ - J = (n₀ J μ : ℝ) then ⊤ else (simpleResponse J μ (n₀ J μ) : EReal)

variable {J μ : ℝ} {n : ℕ}

theorem degenerate_iff : Degenerate J μ ↔ μ - J = (n₀ J μ : ℝ) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [n₀, hk, Nat.ceil_natCast]
  · exact fun h => ⟨_, h⟩

theorem upper_occupation : μ - J ≤ (n₀ J μ : ℝ) := Nat.le_ceil _

theorem zero_occupation : n₀ J μ = 0 ↔ μ ≤ J := by
  rw [n₀, Nat.ceil_eq_zero, sub_nonpos]

private theorem lower_occupation (h : 0 < n₀ J μ) :
    (n₀ J μ : ℝ) - 1 < μ - J := by
  have hp : 0 < μ - J := Nat.ceil_pos.mp h
  have hl : (n₀ J μ : ℝ) < μ - J + 1 := Nat.ceil_lt_add_one hp.le
  linarith

theorem particle_gap (J μ : ℝ) (n : ℕ) :
    V J μ (n+1) - V J μ n = (n:ℝ) + J - μ := by
  simp only [V, Nat.cast_add, Nat.cast_one]
  ring

theorem hole_gap (J μ : ℝ) (hn : 0 < n) :
    V J μ (n-1) - V J μ n = μ - J - (n:ℝ) + 1 := by
  rw [V, V, Nat.cast_sub hn, Nat.cast_one]
  ring

theorem atomic_difference (J μ : ℝ) (m n : ℕ) :
    V J μ m - V J μ n =
      ((m:ℝ) - n) * ((m:ℝ) + n - 1 - 2 * (μ-J)) / 2 := by
  unfold V
  ring

/-- Strict comparison away from the atomic minimizers. -/
theorem atomic_strict (h₁ : n ≠ n₀ J μ)
    (h₂ : ¬ (Degenerate J μ ∧ n = n₀ J μ + 1)) :
    V J μ (n₀ J μ) < V J μ n := by
  rw [← sub_pos, atomic_difference]
  apply div_pos _ (by norm_num)
  rcases lt_or_gt_of_ne h₁ with hl | hr
  · have hn := lower_occupation (show 0 < n₀ J μ by omega)
    have hlt : (n:ℝ) + 1 ≤ n₀ J μ := by exact_mod_cast hl
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have hgt : (n₀ J μ:ℝ) + 1 ≤ n := by exact_mod_cast hr
    apply mul_pos (by linarith)
    have hu := upper_occupation (J := J) (μ := μ)
    by_cases h : n = n₀ J μ + 1
    · have hne : μ - J ≠ (n₀ J μ:ℝ) := fun he => h₂ ⟨degenerate_iff.mpr he,h⟩
      have := lt_of_le_of_ne hu hne
      linarith
    · have htwo : (n₀ J μ:ℝ) + 2 ≤ n := by
        exact_mod_cast (show n₀ J μ + 2 ≤ n by omega)
      linarith

theorem atomic_min (J μ : ℝ) (n : ℕ) : V J μ (n₀ J μ) ≤ V J μ n := by
  by_cases h : n = n₀ J μ
  · rw [h]
  by_cases hh : Degenerate J μ ∧ n = n₀ J μ + 1
  · rw [hh.2]
    have hg := particle_gap J μ (n₀ J μ)
    have := degenerate_iff.mp hh.1
    linarith
  exact (atomic_strict h hh).le

/-- Exact minimizer statement immediately following eq:bosons-number. -/
theorem atomic_minimizers :
    (∀ m : ℕ, V J μ n ≤ V J μ m) ↔
      n = n₀ J μ ∨ (Degenerate J μ ∧ n = n₀ J μ + 1) := by
  constructor
  · intro hn
    by_contra h
    exact (not_lt_of_ge (hn (n₀ J μ))) (atomic_strict (fun e => h (.inl e)) (fun e => h (.inr e)))
  · rintro (rfl | ⟨hd,rfl⟩) m
    · exact atomic_min J μ m
    · have hs := particle_gap J μ (n₀ J μ)
      have := degenerate_iff.mp hd
      linarith [atomic_min J μ m]

theorem lobe_lt {x : ℝ} (hn : 0 < n) (hx : 0 < x) (hx' : x ≤ 1) :
    lobe n x < x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [lobe, div_lt_iff₀ (by linarith : 0 < (n:ℝ) + 1 - x)]
  nlinarith [mul_pos hx hn']

theorem Jc_nat (n : ℕ) : Jc n = 0 := by
  simp [Jc, lobe]

theorem Jc_nonneg (hμ : 0 < μ) : 0 ≤ Jc μ := by
  have hl := Nat.floor_le hμ.le
  have hu := Nat.lt_floor_add_one μ
  have hn : (0:ℝ) ≤ ⌈μ⌉₊ := Nat.cast_nonneg _
  unfold Jc lobe
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- This formula uses the right endpoint x = 1 when μ is the integer n.
The definition uses x = 0 there. Both give zero. -/
theorem Jc_on_lobe (hμ : 0 < μ) (hc : ⌈μ⌉₊ = n) :
    Jc μ = ((n:ℝ) - μ) * (μ - n + 1) / (2 * n - μ) := by
  have hn : 0 < n := hc ▸ Nat.ceil_pos.mpr hμ
  have hle : μ ≤ (n:ℝ) := Nat.ceil_le.mp hc.le
  rcases hle.eq_or_lt with he | hlt
  · rw [he, Jc_nat]
    simp
  have hfloor : ⌊μ⌋₊ = n-1 := by
    apply (Nat.floor_eq_iff hμ.le).mpr
    rw [Nat.cast_sub hn, Nat.cast_one]
    have h := Nat.ceil_lt_add_one hμ.le
    rw [hc] at h
    constructor <;> linarith
  rw [Jc, hc, hfloor, Nat.cast_sub hn, Nat.cast_one, lobe]
  ring

/-- If μ has already passed the atomic occupation, the hopping is
strictly beyond the lobe even for integral μ. -/
theorem above_lobe (hJ : 0 < J) (h : (n₀ J μ:ℝ) < μ) : Jc μ < J := by
  have hμ : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg _) h
  have hn : n₀ J μ ≤ ⌊μ⌋₊ := Nat.le_floor h.le
  have hnf : (n₀ J μ:ℝ) ≤ ⌊μ⌋₊ := by exact_mod_cast hn
  have hu := upper_occupation (J := J) (μ := μ)
  rcases (Nat.floor_le hμ.le).eq_or_lt with he | hlt
  · rw [← he, Jc_nat]
    exact hJ
  · have hs : μ - ⌊μ⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one μ]
    exact lt_of_lt_of_le (lobe_lt (Nat.ceil_pos.mpr hμ) (by linarith) hs) (by linarith)

theorem degenerate_chi : chi J μ = ⊤ ↔ Degenerate J μ := by
  unfold chi
  rw [degenerate_iff]
  split
  · simp_all
  · simp_all [EReal.coe_ne_top]

theorem chi_below (h : μ < J) : chi J μ = ((J / (J-μ) : ℝ) : EReal) := by
  have hn := zero_occupation.mpr h.le
  rw [chi, hn, if_neg (by simp; linarith), simpleResponse, particle_gap]
  simp

/-- A nonzero simple occupation has two strictly positive gaps. -/
theorem simple_gaps (hj : J < μ) (hd : ¬ Degenerate J μ) :
    0 < (n₀ J μ:ℝ) + J - μ ∧ 0 < μ-J-(n₀ J μ:ℝ)+1 := by
  have hu := lt_of_le_of_ne (upper_occupation (J := J) (μ := μ))
    (mt degenerate_iff.mpr hd)
  have hl := lower_occupation (J := J) (μ := μ) (Nat.ceil_pos.mpr (sub_pos.mpr hj))
  constructor <;> linarith

theorem simple_sum (J μ : ℝ) (hn : 0 < n) :
    simpleResponse J μ n =
      J * ((n:ℝ)+1) / ((n:ℝ)+J-μ) + J * n / (μ-J-(n:ℝ)+1) := by
  rw [simpleResponse, if_neg hn.ne', particle_gap, hole_gap J μ hn]

theorem particle_hole (hj : J < μ) (hd : ¬ Degenerate J μ) :
    simpleResponse J μ (n₀ J μ) =
      J * (μ - J + 1) / (((n₀ J μ:ℝ)+J-μ)*(μ-J-(n₀ J μ:ℝ)+1)) := by
  have hn : 0 < n₀ J μ := Nat.ceil_pos.mpr (sub_pos.mpr hj)
  obtain ⟨hl,hu⟩ := simple_gaps hj hd
  rw [simple_sum J μ hn]
  field_simp
  ring

theorem chi_on_lobe (hj : J < μ) (hd : ¬ Degenerate J μ) :
    chi J μ = ((J / lobe (n₀ J μ) ((n₀ J μ:ℝ) - (μ-J)) : ℝ) : EReal) := by
  rw [chi, if_neg (mt degenerate_iff.mpr hd), particle_hole hj hd, lobe]
  congr 1
  rw [div_div_eq_mul_div]
  congr 1 <;> ring

/-- Case 3.1 in the phase criterion. The two gaps are positive and the
unshifted ceiling agrees with the current atomic occupation. -/
theorem inside_occupation (hJ : 0 < J) (hμ : 0 < μ) (h : μ ≤ (n₀ J μ:ℝ)) :
    J < μ ∧ ¬ Degenerate J μ ∧ ⌈μ⌉₊ = n₀ J μ := by
  have hj : J < μ := by
    by_contra! hle
    rw [zero_occupation.mpr hle, Nat.cast_zero] at h
    linarith
  refine ⟨hj, ?_, ?_⟩
  · rw [degenerate_iff]
    linarith
  · exact le_antisymm (Nat.ceil_le.mpr h) (Nat.ceil_mono (by linarith : μ-J ≤ μ))

/-- The factorization in eq:ground-critical-difference, including μ = n₀. -/
theorem critical_difference (hJ : 0 < J) (hμ : 0 < μ) (h : μ ≤ (n₀ J μ:ℝ)) :
    simpleResponse J μ (n₀ J μ) - 1 =
      (2 * (n₀ J μ:ℝ) - μ) * (J - Jc μ) /
        (((n₀ J μ:ℝ)+J-μ)*(μ-J-(n₀ J μ:ℝ)+1)) := by
  obtain ⟨hj,hd,hc⟩ := inside_occupation hJ hμ h
  obtain ⟨hl,hu⟩ := simple_gaps hj hd
  have hp : 0 < 2 * (n₀ J μ:ℝ) - μ := by linarith
  rw [particle_hole hj hd, Jc_on_lobe hμ hc,
    mul_sub (2 * (n₀ J μ:ℝ) - μ) J, mul_div_cancel₀ _ hp.ne']
  field_simp
  ring

/-- Case 3.2, including the zero occupation, a degenerate occupation and
a positive simple occupation. -/
theorem chi_above_occupation (hJ : 0 < J) (h : (n₀ J μ:ℝ) < μ) : 1 < chi J μ := by
  have hμ : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg _) h
  by_cases hd : Degenerate J μ
  · rw [degenerate_chi.mpr hd, ← EReal.coe_one]
    exact EReal.coe_lt_top _
  have hne : μ ≠ J := by
    rintro rfl
    exact hd ⟨0, by simp⟩
  rcases lt_or_gt_of_ne hne with hj | hj
  · rw [chi_below hj, ← EReal.coe_one, EReal.coe_lt_coe_iff, one_lt_div (sub_pos.mpr hj)]
    linarith
  · have hn : 0 < n₀ J μ := Nat.ceil_pos.mpr (sub_pos.mpr hj)
    obtain ⟨hl,hu⟩ := simple_gaps hj hd
    rw [chi, if_neg (mt degenerate_iff.mpr hd), ← EReal.coe_one, EReal.coe_lt_coe_iff,
      simple_sum J μ hn]
    have hfirst : 1 < J * ((n₀ J μ:ℝ)+1) / ((n₀ J μ:ℝ)+J-μ) := by
      rw [one_lt_div hl]
      nlinarith [mul_nonneg hJ.le (Nat.cast_nonneg (α := ℝ) (n₀ J μ))]
    exact lt_of_lt_of_le hfirst (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hJ.le (Nat.cast_nonneg _)) hu.le))

/-- Exact threshold conclusion of the response-at-zero lemma. -/
theorem phase_criterion (hJ : 0 < J) (hμ : 0 < μ) :
    (1 < chi J μ ↔ Jc μ < J) ∧ (chi J μ = 1 ↔ J = Jc μ) := by
  rcases le_or_gt μ (n₀ J μ:ℝ) with h | h
  · obtain ⟨hj,hd,_⟩ := inside_occupation hJ hμ h
    obtain ⟨hl,hu⟩ := simple_gaps hj hd
    have hc : 0 < 2 * (n₀ J μ:ℝ) - μ := by linarith
    have hp := mul_pos hl hu
    have he := critical_difference hJ hμ h
    rw [chi, if_neg (mt degenerate_iff.mpr hd), ← EReal.coe_one,
      EReal.coe_lt_coe_iff, EReal.coe_eq_coe_iff]
    constructor
    · rw [← sub_pos, he, div_pos_iff_of_pos_right hp, mul_pos_iff_of_pos_left hc, sub_pos]
    · rw [← sub_eq_zero, he, div_eq_zero_iff, mul_eq_zero]
      simp [hc.ne', hp.ne', sub_eq_zero]
  · have hJc := above_lobe hJ h
    have hχ := chi_above_occupation hJ h
    exact ⟨iff_of_true hχ hJc, iff_of_false hχ.ne' hJc.ne'⟩

theorem subcritical_iff (hJ : 0 < J) (hμ : 0 < μ) :
    chi J μ < 1 ↔ J < Jc μ := by
  have ht := phase_criterion hJ hμ
  rw [lt_iff_le_and_ne, ← not_lt, ht.1, ne_eq, ht.2, not_lt, ← ne_eq, ← lt_iff_le_and_ne]

/-- At and below a positive lobe boundary, the atomic ground state is simple. -/
theorem mott_occupation (hJ : 0 < J) (hμ : 0 < μ) (hle : J ≤ Jc μ) :
    ¬ Degenerate J μ ∧ ⌈μ⌉₊ = n₀ J μ ∧ chi J μ ≤ 1 := by
  have h : μ ≤ (n₀ J μ:ℝ) := le_of_not_gt (fun h => hle.not_gt (above_lobe hJ h))
  obtain ⟨_,hd,hc⟩ := inside_occupation hJ hμ h
  exact ⟨hd,hc, le_of_not_gt (fun hχ => hle.not_gt ((phase_criterion hJ hμ).1.mp hχ))⟩

theorem vacuum (hJ : 0 < J) (hμ : μ ≤ 0) :
    n₀ J μ = 0 ∧ ¬ Degenerate J μ ∧ chi J μ ≤ 1 ∧ (chi J μ = 1 ↔ μ = 0) := by
  have hj : μ < J := hμ.trans_lt hJ
  have hn := zero_occupation.mpr hj.le
  refine ⟨hn, ?_, ?_⟩
  · rw [degenerate_iff, hn, Nat.cast_zero]
    linarith
  · have hp := sub_pos.mpr hj
    rw [chi_below hj, ← EReal.coe_one, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    rw [div_le_iff₀ hp, div_eq_iff hp.ne']
    constructor
    · linarith
    · constructor <;> intro h <;> linarith

/-- No positive-hopping degeneracy lies on or below a positive lobe. -/
theorem degenerate_supercritical (hJ : 0 < J) (hd : Degenerate J μ) :
    0 < μ ∧ Jc μ < J ∧ chi J μ = ⊤ := by
  have he := degenerate_iff.mp hd
  have h : (n₀ J μ:ℝ) < μ := by linarith
  exact ⟨lt_of_le_of_lt (Nat.cast_nonneg _) h, above_lobe hJ h, degenerate_chi.mpr hd⟩

/-- Global version including μ ≤ 0. Only the positive branch uses Jc. -/
theorem supercritical_iff (hJ : 0 < J) :
    1 < chi J μ ↔ 0 < μ ∧ Jc μ < J := by
  rcases le_or_gt μ 0 with hμ | hμ
  · have hχ := (vacuum hJ hμ).2.2.1
    exact iff_of_false hχ.not_gt (fun h => hμ.not_gt h.1)
  · exact (phase_criterion hJ hμ).1.trans (iff_and_self.mpr fun _ => hμ)

theorem threshold_iff (hJ : 0 < J) :
    chi J μ = 1 ↔ μ = 0 ∨ (0 < μ ∧ J = Jc μ) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [(vacuum hJ hμ).2.2.2]
    simp [hμ.not_gt]
  · rw [(phase_criterion hJ hμ).2]
    simp [hμ, hμ.ne']

end Gutzwiller.Phase

/-! Geometry shared by the Mott limit and the critical exponent. -/
namespace Gutzwiller.Critical
open Gutzwiller.Phase

variable {μ : ℝ}

def NotInteger (μ : ℝ) : Prop := ∀ n : ℕ, μ ≠ (n : ℝ)

theorem boundary_geometry (hμ : 0 < μ) (hi : NotInteger μ) :
    0 < Jc μ ∧ μ < (⌈μ⌉₊:ℝ) ∧ (⌈μ⌉₊:ℝ) - 1 < μ - Jc μ := by
  have hu := lt_of_le_of_ne (Nat.le_ceil μ) (hi ⌈μ⌉₊)
  have hl := Nat.ceil_lt_add_one hμ.le
  have hn : (0:ℝ) < ⌈μ⌉₊ := hμ.trans hu
  have hd : 0 < 2 * (⌈μ⌉₊:ℝ) - μ := by linarith
  rw [Jc_on_lobe hμ rfl]
  refine ⟨div_pos (mul_pos (by linarith) (by linarith)) hd, hu, ?_⟩
  rw [lt_sub_comm, div_lt_iff₀ hd]
  nlinarith [mul_pos hn (show 0 < μ - (⌈μ⌉₊:ℝ) + 1 by linarith)]

end Gutzwiller.Critical
