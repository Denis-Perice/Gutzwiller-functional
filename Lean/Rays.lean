import Phase
import Tail

/-!
## Limiting rays in Proposition 2(b)

For μ = n + s J, `eventually_supercritical` checks the lobe inequalities
and `ray_limits` gives the four limits of the paper. Starting from a sequence
of minimizers in the nonnegative occupation gauge, the diagonal gap controls
the mass and first moment away from n and n+1. Comparing with a normalized
two-state trial then selects the upper weight, including both slope endpoints
when n > 0. No convergence or uniform moment bound is assumed.
-/

noncomputable section
namespace Gutzwiller.Rays
open Filter Gutzwiller.Phase Gutzwiller.Tail
open scoped Topology

variable {n : ℕ} {s J p : ℝ}

/-- Slopes of the rays in Proposition 2(b). The excluded ray at n=0
has μ=0 for all J. -/
def Admissible (n : ℕ) (s : ℝ) : Prop :=
  -(n : ℝ) ≤ s ∧ s ≤ (n : ℝ)+2 ∧ (n = 0 → 0 < s)

def weight (n : ℕ) (s : ℝ) := ((n : ℝ)+s) / (2*((n : ℝ)+1))

theorem weight_bounds (h : Admissible n s) :
    0 ≤ weight n s ∧ weight n s ≤ 1 ∧ 0 < (n : ℝ) + weight n s := by
  obtain ⟨hl,hu,hv⟩ := h
  have hp : 0 ≤ weight n s := div_nonneg (by linarith) (by positivity)
  refine ⟨hp, ?_, ?_⟩
  · rw [weight, div_le_iff₀ (by positivity)]
    linarith
  · by_cases h0 : n = 0
    · subst n
      simp only [weight, Nat.cast_zero, zero_add]
      exact div_pos (hv rfl) (by norm_num)
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h0) hp

theorem inverse_slope (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 < (n:ℝ) + p) :
    let s := 2*((n:ℝ)+1)*p - n
    Admissible n s ∧ weight n s = p := by
  dsimp
  have hn : 0 < (n:ℝ) + 1 := by positivity
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · intro hn0
    subst n
    simp only [Nat.cast_zero] at hd ⊢
    linarith
  · rw [weight, div_eq_iff (by positivity)]
    ring

theorem weight_endpoints (n : ℕ) :
    weight n (-(n:ℝ)) = 0 ∧ weight n ((n:ℝ)+2) = 1 := by
  constructor
  · simp [weight]
  · rw [weight, div_eq_iff (by positivity)]
    ring

/-- Strict at s=n+2 even though the limiting ratio is one. -/
theorem upper_ray (n : ℕ) (hs : 0 < s) (hJ : 0 < J) (h : s*J < 1) :
    Jc ((n:ℝ)+s*J) / J = s*(1-s*J) / ((n:ℝ)+2-s*J) ∧
    Jc ((n:ℝ)+s*J) / J < s / ((n:ℝ)+2) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hμ : 0 < (n:ℝ)+s*J := by positivity
  have hc : ⌈(n:ℝ)+s*J⌉₊ = n+1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [mul_pos hs hJ]
  have den : 0 < (n:ℝ)+2-s*J := by linarith
  have eq : Jc ((n:ℝ)+s*J) / J = s*(1-s*J) / ((n:ℝ)+2-s*J) := by
    rw [Jc_on_lobe hμ hc, Nat.cast_add, Nat.cast_one,
      show 2*((n:ℝ)+1) - (n+s*J) = (n:ℝ)+2-s*J by ring]
    field_simp
    ring
  refine ⟨eq, ?_⟩
  rw [eq, div_lt_div_iff₀ den (by positivity)]
  have strict : (1-s*J)*((n:ℝ)+2) < (n:ℝ)+2-s*J := by
    linarith only [mul_pos (mul_pos hs hJ) (show 0 < (n:ℝ)+1 by positivity)]
  linarith only [mul_lt_mul_of_pos_left strict hs]

/-- Strict at s=−n, with n positive. -/
theorem lower_ray (hn : 0 < n) (hs : s < 0) (hJ : 0 < J) (h : -1 < s*J) :
    Jc ((n:ℝ)+s*J) / J = (-s)*(1+s*J) / ((n:ℝ)-s*J) ∧
    Jc ((n:ℝ)+s*J) / J < (-s) / (n:ℝ) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < (n:ℝ) := by linarith
  have hμ : 0 < (n:ℝ)+s*J := by linarith
  have neg := mul_neg_of_neg_of_pos hs hJ
  have hc : ⌈(n:ℝ)+s*J⌉₊ = n := by
    rw [Nat.ceil_eq_iff hn.ne', Nat.cast_sub hn, Nat.cast_one]
    constructor <;> linarith
  have den : 0 < (n:ℝ)-s*J := by linarith
  have eq : Jc ((n:ℝ)+s*J) / J = (-s)*(1+s*J) / ((n:ℝ)-s*J) := by
    rw [Jc_on_lobe hμ hc, show 2*(n:ℝ) - (n+s*J) = (n:ℝ)-s*J by ring]
    field_simp
    ring
  refine ⟨eq, ?_⟩
  rw [eq, div_lt_div_iff₀ den n0]
  have strict : (1+s*J)*(n:ℝ) < (n:ℝ)-s*J := by
    linarith only [mul_neg_of_neg_of_pos neg (show 0 < (n:ℝ)+1 by positivity)]
  linarith only [mul_lt_mul_of_pos_left strict (neg_pos.mpr hs)]

theorem ray_supercritical (hs : Admissible n s) (hJ : 0 < J) (h : |s*J| < 1) :
    0 < (n:ℝ)+s*J ∧ Jc ((n:ℝ)+s*J) < J ∧ 1 < chi J ((n:ℝ)+s*J) := by
  obtain ⟨hl,hu,hv⟩ := hs
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  suffices hh : 0 < (n:ℝ)+s*J ∧ Jc ((n:ℝ)+s*J) < J from
    ⟨hh.1, hh.2, (supercritical_iff hJ).mpr hh⟩
  by_cases hp : 0 < s
  · refine ⟨by positivity, (div_lt_one hJ).mp ?_⟩
    exact (upper_ray n hp hJ h₂).2.trans_le ((div_le_one (by positivity)).mpr hu)
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => hp (hv h0))
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by linarith, ?_⟩
  rcases (le_of_not_gt hp).eq_or_lt with he | hneg
  · rw [he, zero_mul, add_zero, Jc_nat]
    exact hJ
  · apply (div_lt_one hJ).mp
    exact (lower_ray hn hneg hJ h₁).2.trans_le
      ((div_le_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))

theorem eventually_supercritical {j : ℕ → ℝ} (hs : Admissible n s)
    (hj : Tendsto j atTop (𝓝 0)) (hpos : ∀ i, 0 < j i) :
    ∀ᶠ i in atTop, 1 < chi (j i) ((n:ℝ)+s*j i) := by
  have h : Tendsto (fun i => |s*j i|) atTop (𝓝 0) := by
    simpa using (hj.const_mul s).abs
  filter_upwards [h.eventually_lt_const zero_lt_one] with i hi
  exact (ray_supercritical hs (hpos i) hi).2.2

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

/-- A positive superposition of the two atomic occupations. -/
def pair (n : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  (if i = n then Real.sqrt (1-p) else 0) +
  (if i = n+1 then Real.sqrt p else 0)

def order (n : ℕ) (p : ℝ) : ℝ := Real.sqrt (((n:ℝ)+1)*p*(1-p))

def slopeEnergy (n : ℕ) (s p : ℝ) : ℝ :=
  (1-s)*((n:ℝ)+p) - ((n:ℝ)+1)*p*(1-p)

def trialSecond (n : ℕ) (p : ℝ) : ℝ := (n:ℝ)^2 + (2*(n:ℝ)+1)*p

private theorem pair_sq (hp : 0 ≤ p) (hu : p ≤ 1) (n i : ℕ) :
    pair n p i ^ 2 = (if i = n then 1-p else 0) + (if i = n+1 then p else 0) := by
  by_cases h : i = n
  · subst i
    simp [pair, Real.sq_sqrt (sub_nonneg.mpr hu)]
  by_cases h' : i = n+1
  · subst i
    simp [pair, Real.sq_sqrt hp]
  simp [pair, h, h']

theorem pair_moments (n : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Moments (pair n p) (order n p) ((n:ℝ)+p) (trialSecond n p) := by
  constructor
  · intro i
    unfold pair
    split <;> split <;> positivity
  · have hh := (hasSum_ite_eq n (1-p)).add (hasSum_ite_eq (n+1) p)
    rw [sub_add_cancel] at hh
    exact hh.congr_fun (pair_sq hp hu n)
  · have hh := (hasSum_ite_eq n ((n:ℝ)*(1-p))).add
      (hasSum_ite_eq (n+1) (((n:ℝ)+1)*p))
    rw [show (n:ℝ)*(1-p)+((n:ℝ)+1)*p = n+p by ring] at hh
    apply hh.congr_fun
    intro i
    rw [pair_sq hp hu]
    by_cases h : i = n
    · subst i
      simp
    by_cases h' : i = n+1
    · subst i
      simp
    simp [h,h']
  · have hh := (hasSum_ite_eq n ((n:ℝ)^2*(1-p))).add
      (hasSum_ite_eq (n+1) (((n:ℝ)+1)^2*p))
    rw [show (n:ℝ)^2*(1-p)+((n:ℝ)+1)^2*p = trialSecond n p by
      unfold trialSecond; ring] at hh
    apply hh.congr_fun
    intro i
    rw [pair_sq hp hu]
    by_cases h : i = n
    · subst i
      simp
    by_cases h' : i = n+1
    · subst i
      simp
    simp [h,h']
  · apply (hasSum_ite_eq n (order n p)).congr_fun
    intro i
    by_cases h : i = n
    · subst i
      simp [pair, order, Real.sqrt_mul (show 0 ≤ ((n:ℝ)+1)*p by positivity),
        Real.sqrt_mul (show 0 ≤ (n:ℝ)+1 by positivity)]
      ring
    by_cases h' : i = n+1
    · subst i
      simp [pair, show n+1+1 ≠ n by omega]
    simp [pair,h,h']

theorem trial_energy (n : ℕ) (s J : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    energy J (n+s*J) (order n p) (n+p) (trialSecond n p) =
      -(n:ℝ) * ((n:ℝ)+1) / 2 + J*slopeEnergy n s p := by
  unfold energy order trialSecond slopeEnergy
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr hu))]
  ring

/-- Exact square completion in the degenerate ground space. -/
theorem selection_square (n : ℕ) (s r : ℝ) :
    slopeEnergy n s r - slopeEnergy n s (weight n s) =
      ((n:ℝ)+1)*(r-weight n s)^2 := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  unfold slopeEnergy weight
  field_simp
  ring

theorem two_state_selection {r : ℝ}
    (h : slopeEnergy n s r ≤ slopeEnergy n s (weight n s)) : r = weight n s := by
  have sq := selection_square n s r
  by_contra hne
  have hp := mul_pos (show 0 < (n:ℝ)+1 by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- Minimality in the real nonnegative gauge. Only comparison with
the explicit pair is used. -/
def Minimizer (J μ : ℝ) (ψ : ℕ → ℝ) (α ρ q : ℝ) : Prop :=
  Moments ψ α ρ q ∧ ∀ (v : ℕ → ℝ) (a r w : ℝ), Moments v a r w →
    energy J μ α ρ q ≤ energy J μ a r w

private theorem comparison (h : Minimizer J (n+s*J) ψ α ρ q)
    (hs : Admissible n s) (hJ : 0 < J) :
    (1-s)*ρ - α^2 ≤ slopeEnergy n s (weight n s) ∧
    gap n ρ q ≤ 2*J*(|slopeEnergy n s (weight n s)|+|s| *ρ) := by
  obtain ⟨hl,hu,_⟩ := weight_bounds hs
  have cmp := h.2 _ _ _ _ (pair_moments n hl hu)
  rw [trial_energy n s J hl hu] at cmp
  unfold energy at cmp
  have hg := (leakage h.1 n).2.2.1
  have e : gap n ρ q / 2 + J*((1-s)*ρ - α^2) ≤ J*slopeEnergy n s (weight n s) := by
    unfold gap
    linarith only [cmp]
  constructor
  · apply le_of_mul_le_mul_left _ hJ
    linarith only [e,hg]
  · have hα := (moment_bounds h.1).2.1
    have hρ := (sq_nonneg α).trans hα
    have ha := mul_le_mul_of_nonneg_right (le_abs_self s) hρ
    have ht := le_abs_self (slopeEnergy n s (weight n s))
    linarith only [e, mul_le_mul_of_nonneg_left hα hJ.le,
      mul_le_mul_of_nonneg_left ha hJ.le, mul_le_mul_of_nonneg_left ht hJ.le]

private theorem density_estimate (h : Moments ψ α ρ q) (n : ℕ) :
    ρ ≤ (n:ℝ)+1+((n:ℝ)+3)*gap n ρ q := by
  obtain ⟨hm,hd,_,cost⟩ := leakage h n
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm
  unfold mass missing at *
  linarith only [hm, cost, hn, sq_nonneg (ψ n)]

/-- A direct estimate, uniform near the tip, with no compactness input. -/
theorem ray_gap (h : Minimizer J (n+s*J) ψ α ρ q)
    (hs : Admissible n s) (hJ : 0 < J)
    (small : 4*J*|s| *((n:ℝ)+3) ≤ 1) :
    gap n ρ q ≤ 4*J*(|slopeEnergy n s (weight n s)|+|s| *((n:ℝ)+1)) := by
  have hg := (leakage h.1 n).2.2.1
  have cmp := (comparison h hs hJ).2
  have bound := mul_le_mul_of_nonneg_left (density_estimate h.1 n)
    (show 0 ≤ 2*J*|s| by positivity)
  have absorb := mul_le_mul_of_nonneg_right small hg
  linarith only [cmp, bound, absorb]

private theorem selection_bound (h : Minimizer J (n+s*J) ψ α ρ q)
    (hs : Admissible n s) (hJ : 0 < J) :
    (ψ (n+1)^2 - weight n s)^2 ≤
      (s-1)*(missing n ψ ρ - (n:ℝ)*mass n ψ) +
      2*((n:ℝ)+2+((n:ℝ)+3)*gap n ρ q)*|α-edge n ψ| := by
  have cmp := (comparison h hs hJ).1
  have hm := (leakage h.1 n).1
  have ha := moment_bounds h.1
  have hb : α ≤ (n:ℝ)+2+((n:ℝ)+3)*gap n ρ q := by
    linarith only [ha.2.1, density_estimate h.1 n, sq_nonneg (α-1/2)]
  have he : (edge n ψ)^2 ≤ ((n:ℝ)+1)*ψ (n+1)^2*(1-ψ (n+1)^2) := by
    unfold edge
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have := mul_nonneg (show 0 ≤ ((n:ℝ)+1)*ψ (n+1)^2 by positivity) hm
    unfold mass at this
    linarith only [this]
  have err := mul_le_mul_of_nonneg_left (le_abs_self (α-edge n ψ)) ha.1
  have err₂ := mul_le_mul_of_nonneg_right hb (abs_nonneg (α-edge n ψ))
  have st := selection_square n s (ψ (n+1)^2)
  have cost := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (sq_nonneg (ψ (n+1)^2 - weight n s))
  unfold slopeEnergy at st cmp
  unfold missing mass
  linarith only [st, cmp, cost, he, err, err₂, sq_nonneg (α-edge n ψ)]

private theorem sq_limit {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun i => (f i-a)^2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h.sqrt

variable {j a r w : ℕ → ℝ} {v : ℕ → ℕ → ℝ}

private theorem gap_limit (hs : Admissible n s)
    (hj : Tendsto j atTop (𝓝 0)) (hpos : ∀ i, 0 < j i)
    (h : ∀ i, Minimizer (j i) (n+s*j i) (v i) (a i) (r i) (w i)) :
    Tendsto (fun i => gap n (r i) (w i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 4*j i*|s| *((n:ℝ)+3)) atTop (𝓝 0) := by
    simpa using (((hj.const_mul 4).mul_const |s|).mul_const ((n:ℝ)+3))
  have small := ht.eventually_lt_const zero_lt_one
  apply squeeze_zero' (g := fun i =>
    4*j i*(|slopeEnergy n s (weight n s)|+|s| *((n:ℝ)+1)))
  · exact Eventually.of_forall fun i => (leakage (h i).1 n).2.2.1
  · filter_upwards [small] with i hi
    exact ray_gap (h i) hs (hpos i) hi.le
  · simpa using ((hj.const_mul 4).mul_const
      (|slopeEnergy n s (weight n s)|+|s| *((n:ℝ)+1)))

/-- The probability of n+1 and the response error converge for the
whole sequence, with no extraction or compactness hypothesis. -/
theorem selection_limit (hs : Admissible n s)
    (hj : Tendsto j atTop (𝓝 0)) (hpos : ∀ i, 0 < j i)
    (h : ∀ i, Minimizer (j i) (n+s*j i) (v i) (a i) (r i) (w i)) :
    Tendsto (fun i => mass n (v i)) atTop (𝓝 0) ∧
    Tendsto (fun i => missing n (v i) (r i)) atTop (𝓝 0) ∧
    Tendsto (fun i => a i - edge n (v i)) atTop (𝓝 0) ∧
    Tendsto (fun i => v i (n+1)^2) atTop (𝓝 (weight n s)) := by
  have hg := gap_limit hs hj hpos h
  have ht : Tendsto (fun i => ((n:ℝ)+3)*gap n (r i) (w i)) atTop (𝓝 0) := by
    simpa using hg.const_mul ((n:ℝ)+3)
  have hc : Tendsto (fun i => (n:ℝ)+2+((n:ℝ)+3)*gap n (r i) (w i))
      atTop (𝓝 ((n:ℝ)+2)) := by simpa using ht.const_add ((n:ℝ)+2)
  have hd : Tendsto (fun i => mass n (v i)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ht
    · exact Eventually.of_forall fun i => (leakage (h i).1 n).1
    · apply Eventually.of_forall
      intro i
      obtain ⟨_,hm,_,hl⟩ := leakage (h i).1 n
      linarith
  have he : Tendsto (fun i => missing n (v i) (r i)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ht
    · exact Eventually.of_forall fun i => (leakage (h i).1 n).2.1
    · apply Eventually.of_forall
      intro i
      obtain ⟨hm,_,_,hl⟩ := leakage (h i).1 n
      linarith
  have ha : Tendsto (fun i => a i - edge n (v i)) atTop (𝓝 0) := by
    have hu := (hd.add he).mul hc
    rw [zero_add, zero_mul] at hu
    apply sq_limit
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ?_ hu
    apply Eventually.of_forall
    intro i
    have hl := leakage (h i).1 n
    exact (edge_error (h i).1 n).trans (mul_le_mul_of_nonneg_left
      (by linarith only [density_estimate (h i).1 n]) (add_nonneg hl.1 hl.2.1))
  refine ⟨hd,he,ha,sq_limit ?_⟩
  have bound := ((he.sub (hd.const_mul (n:ℝ))).const_mul (s-1)).add
    ((hc.const_mul 2).mul ha.abs)
  simp only [mul_zero, sub_zero, abs_zero, add_zero] at bound
  exact squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _)
    (Eventually.of_forall fun i => selection_bound (h i) hs (hpos i)) bound

private theorem distance_sum (h : Moments ψ α ρ q) (n : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    HasSum (fun i => (ψ i-pair n p i)^2)
      (2-2*(ψ n*Real.sqrt (1-p)+ψ (n+1)*Real.sqrt p)) := by
  have hp' := (pair_moments n hp hu).prob
  have h₀ : HasSum (fun i => ψ i * pair n p i)
      (ψ n*Real.sqrt (1-p)+ψ (n+1)*Real.sqrt p) := by
    apply ((hasSum_ite_eq n (ψ n*Real.sqrt (1-p))).add
      (hasSum_ite_eq (n+1) (ψ (n+1)*Real.sqrt p))).congr_fun
    intro i
    by_cases h₁ : i = n
    · subst i
      simp [pair]
    by_cases h₂ : i = n+1
    · subst i
      simp [pair]
    simp [pair,h₁,h₂]
  have hs := (h.prob.add hp').sub (h₀.mul_left 2)
  rw [one_add_one_eq_two] at hs
  apply hs.congr_fun
  intro i
  ring

/-- All four limits on the rays of Proposition 2(b). The first expresses
strong convergence by the squared ℓ² distance in occupation coordinates. -/
theorem ray_limits (hs : Admissible n s)
    (hj : Tendsto j atTop (𝓝 0)) (hpos : ∀ i, 0 < j i)
    (h : ∀ i, Minimizer (j i) (n+s*j i) (v i) (a i) (r i) (w i)) :
    let p := weight n s
    Tendsto (fun i => ∑' k, (v i k - pair n p k)^2) atTop (𝓝 0) ∧
    Tendsto a atTop (𝓝 (order n p)) ∧
    Tendsto r atTop (𝓝 ((n:ℝ)+p)) ∧
    Tendsto (fun i => a i^2 / r i) atTop (𝓝 (((n:ℝ)+1)*p*(1-p)/((n:ℝ)+p))) := by
  let p := weight n s
  obtain ⟨hl,hu,hd⟩ := weight_bounds hs
  obtain ⟨hm,he,ha,hy⟩ := selection_limit hs hj hpos h
  have hx : Tendsto (fun i => v i n ^ 2) atTop (𝓝 (1-p)) := by
    have hh := (hm.const_sub 1).sub hy
    rw [sub_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun i => by unfold mass; ring
  have hx' : Tendsto (fun i => v i n) atTop (𝓝 (Real.sqrt (1-p))) :=
    hx.sqrt.congr' (Eventually.of_forall fun i => Real.sqrt_sq ((h i).1.positive n))
  have hy' : Tendsto (fun i => v i (n+1)) atTop (𝓝 (Real.sqrt p)) :=
    hy.sqrt.congr' (Eventually.of_forall fun i => Real.sqrt_sq ((h i).1.positive (n+1)))
  have hr : Tendsto r atTop (𝓝 ((n:ℝ)+p)) := by
    have hh := (he.add (hx.const_mul (n:ℝ))).add (hy.const_mul ((n:ℝ)+1))
    rw [show 0 + (n:ℝ)*(1-p) + ((n:ℝ)+1)*weight n s = (n:ℝ)+p by unfold p; ring] at hh
    apply hh.congr'
    exact Eventually.of_forall fun i => by unfold missing; ring
  have halpha : Tendsto a atTop (𝓝 (order n p)) := by
    have hh := ha.add ((hx'.const_mul (Real.sqrt ((n:ℝ)+1))).mul hy')
    have eq : 0 + Real.sqrt ((n:ℝ)+1) * Real.sqrt (1-p) * Real.sqrt p = order n p := by
      unfold order
      rw [Real.sqrt_mul (show 0 ≤ ((n:ℝ)+1)*p from mul_nonneg (by positivity) hl),
        Real.sqrt_mul (by positivity)]
      ring
    rw [eq] at hh
    exact hh.congr' (Eventually.of_forall fun i => sub_add_cancel _ _)
  refine ⟨?_,halpha,hr,?_⟩
  · have hh := ((((hx'.mul_const (Real.sqrt (1-p))).add
        (hy'.mul_const (Real.sqrt p))).const_mul 2).const_sub 2)
    have eq : 2-2*(Real.sqrt (1-p)*Real.sqrt (1-p)+Real.sqrt p*Real.sqrt p) = 0 := by
      rw [Real.mul_self_sqrt (sub_nonneg.mpr hu), Real.mul_self_sqrt hl]
      ring
    rw [eq] at hh
    exact hh.congr' (Eventually.of_forall fun i => (distance_sum (h i).1 n hl hu).tsum_eq.symm)
  · have hh := (halpha.pow 2).div hr hd.ne'
    unfold order at hh
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) hl) (sub_nonneg.mpr hu))] at hh
    exact hh

end Gutzwiller.Rays
