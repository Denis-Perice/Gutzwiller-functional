import Theorem1ABCD.LinearProblem.Tail

/-! Estimates outside the two adjacent atomic levels, used both at a
zero-source tie and on the rays of Proposition 3(b). -/

noncomputable section
namespace Gutzwiller.Rays
open Gutzwiller.Tail

/-- The diagonal cost above the degenerate atomic ground energy, doubled. -/
def gap (n : ℕ) (ρ q : ℝ) : ℝ :=
  q - (2*(n:ℝ)+1)*ρ + (n:ℝ)*((n:ℝ)+1)

def mass (n : ℕ) (ψ : ℕ → ℝ) := 1 - ψ n ^ 2 - ψ (n+1) ^ 2
def missing (n : ℕ) (ψ : ℕ → ℝ) (ρ : ℝ) :=
  ρ - (n:ℝ)*ψ n ^ 2 - ((n:ℝ)+1)*ψ (n+1) ^ 2

def edge (n : ℕ) (ψ : ℕ → ℝ) := Real.sqrt ((n:ℝ)+1) * ψ n * ψ (n+1)

private def out (n : ℕ) (ψ : ℕ → ℝ) (i : ℕ) :=
  if i = n ∨ i = n+1 then 0 else ψ i ^ 2

private theorem out_nonneg (n : ℕ) (ψ : ℕ → ℝ) (i : ℕ) : 0 ≤ out n ψ i := by
  unfold out
  split <;> positivity

variable {ψ : ℕ → ℝ} {α ρ q : ℝ}

private theorem sums_out (h : Moments ψ α ρ q) (n : ℕ) :
    HasSum (out n ψ) (mass n ψ) ∧
    HasSum (fun i : ℕ => (i:ℝ)*out n ψ i) (missing n ψ ρ) := by
  constructor
  · apply ((h.prob.sub (hasSum_ite_eq n (ψ n ^ 2))).sub
      (hasSum_ite_eq (n+1) (ψ (n+1) ^ 2))).congr_fun
    intro i
    by_cases h₁ : i = n
    · subst i
      simp [out]
    by_cases h₂ : i = n+1
    · subst i
      simp [out]
    simp [out, h₁, h₂]
  · apply ((h.first.sub (hasSum_ite_eq n ((n:ℝ)*ψ n ^ 2))).sub
      (hasSum_ite_eq (n+1) (((n:ℝ)+1)*ψ (n+1) ^ 2))).congr_fun
    intro i
    by_cases h₁ : i = n
    · subst i
      simp [out]
    by_cases h₂ : i = n+1
    · subst i
      simp [out]
    simp [out, h₁, h₂]

private theorem occupation_cost (n i : ℕ) (ψ : ℕ → ℝ) :
    (1+(i:ℝ))*out n ψ i ≤ ((n:ℝ)+3)*(((i:ℝ)-n)*((i:ℝ)-n-1)*ψ i^2) := by
  by_cases he : i = n ∨ i = n+1
  · rcases he with rfl | rfl <;> simp [out]
  have cmp : 1 + (i:ℝ) ≤ ((n:ℝ)+3)*(((i:ℝ)-n)*((i:ℝ)-n-1)) := by
    rcases lt_or_ge i n with h | h
    · have h₁ : (i:ℝ)+1 ≤ n := by exact_mod_cast h
      have h₂ : 2 ≤ ((i:ℝ)-n)*((i:ℝ)-n-1) := by
        nlinarith [sq_nonneg ((i:ℝ)-n+1)]
      nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)+3 by positivity)]
    · have h₁ : (n:ℝ)+2 ≤ i := by exact_mod_cast (show n+2 ≤ i by omega)
      have h₂ : (i:ℝ)-n ≤ ((i:ℝ)-n)*((i:ℝ)-n-1) := by
        nlinarith [sq_nonneg ((i:ℝ)-n-2)]
      nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)+3 by positivity),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ (i:ℝ)-n-2 by linarith)]
  rw [out, if_neg he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right cmp (sq_nonneg _)

/-- Mass and density outside {n,n+1} are controlled by the atomic cost. -/
theorem leakage (h : Moments ψ α ρ q) (n : ℕ) :
    0 ≤ mass n ψ ∧ 0 ≤ missing n ψ ρ ∧ 0 ≤ gap n ρ q ∧
    mass n ψ + missing n ψ ρ ≤ ((n:ℝ)+3)*gap n ρ q := by
  obtain ⟨h₀,h₁⟩ := sums_out h n
  have hm := h₀.nonneg (out_nonneg n ψ)
  have hd := h₁.nonneg (fun i => mul_nonneg (Nat.cast_nonneg _) (out_nonneg n ψ i))
  have hg : HasSum (fun i : ℕ => ((i:ℝ)-n)*((i:ℝ)-n-1)*ψ i^2) (gap n ρ q) := by
    unfold gap
    rw [← mul_one ((n:ℝ)*((n:ℝ)+1))]
    apply ((h.second.sub (h.first.mul_left (2*(n:ℝ)+1))).add
      (h.prob.mul_left ((n:ℝ)*((n:ℝ)+1)))).congr_fun
    intro i
    ring
  have cmp := ((hg.mul_left ((n:ℝ)+3)).sub (h₀.add h₁)).nonneg (by
    intro i
    linarith only [occupation_cost n i ψ])
  refine ⟨hm,hd,?_,by linarith⟩
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ((n:ℝ)+3)*gap n ρ q) (by positivity)

private theorem one_edge (ψ : ℕ → ℝ) (n i : ℕ) (t : ℝ) :
    2*t*(Real.sqrt ((i:ℝ)+1)*ψ i*ψ (i+1) - (if i = n then edge n ψ else 0))
    ≤ out n ψ i + ((i:ℝ)+1)*out n ψ (i+1) +
      t^2*(ψ i^2 + ((i:ℝ)+1)*ψ (i+1)^2) := by
  have h₁ := out_nonneg n ψ i
  have h₂ := mul_nonneg (show 0 ≤ (i:ℝ)+1 by positivity) (out_nonneg n ψ (i+1))
  have a := mul_nonneg (sq_nonneg t) (sq_nonneg (ψ i))
  have b := mul_nonneg (sq_nonneg t) (show 0 ≤ ((i:ℝ)+1)*ψ (i+1)^2 by positivity)
  have he := Real.sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity)
  by_cases hn : i = n
  · subst i
    rw [if_pos rfl, edge]
    linarith only [a,b,h₁,h₂]
  rw [if_neg hn]
  by_cases h' : i = n+1
  · have eq : out n ψ (i+1) = ψ (i+1)^2 := if_neg (by omega)
    rw [eq]
    have := sq_nonneg (t*ψ i - Real.sqrt ((i:ℝ)+1)*ψ (i+1))
    rw [sub_sq, mul_pow, mul_pow, he] at this
    linarith only [this,h₁,b]
  · have eq : out n ψ i = ψ i^2 := if_neg (by omega)
    rw [eq]
    have := sq_nonneg (ψ i - t*(Real.sqrt ((i:ℝ)+1)*ψ (i+1)))
    rw [sub_sq, mul_pow, mul_pow, he] at this
    linarith only [this,h₂,a]

/-- Every edge except n to n+1 touches at least one omitted occupation.
Young's inequality on these edges followed by optimization in t. -/
theorem edge_error (h : Moments ψ α ρ q) (n : ℕ) :
    (α - edge n ψ)^2 ≤ (mass n ψ + missing n ψ ρ)*(1+ρ) := by
  obtain ⟨h₀,h₁⟩ := sums_out h n
  have shift (f : ℕ → ℝ) (r : ℝ) (hf : HasSum (fun i : ℕ => (i:ℝ)*f i) r) :
      HasSum (fun i : ℕ => ((i:ℝ)+1)*f (i+1)) r := by
    have hh := (hasSum_nat_add_iff (f := fun i : ℕ => (i:ℝ)*f i)
      (g := r) 1).mpr (by simpa using hf)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hm := h₀.add (shift _ _ h₁)
  have hd := h.prob.add (shift (fun i => ψ i^2) _ h.first)
  have hb := h.response.sub (hasSum_ite_eq n (edge n ψ))
  have hρ := (sq_nonneg α).trans (moment_bounds h).2.1
  have hd' : 0 < 1+ρ := by linarith
  let t := (α - edge n ψ)/(1+ρ)
  have ht : t*(1+ρ) = α - edge n ψ := div_mul_cancel₀ _ hd'.ne'
  have cmp := ((hm.add (hd.mul_left (t^2))).sub (hb.mul_left (2*t))).nonneg (by
    intro i
    exact sub_nonneg.mpr (one_edge ψ n i t))
  rw [← ht] at cmp ⊢
  linarith only [mul_nonneg hd'.le cmp]

end Gutzwiller.Rays
end
