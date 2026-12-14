import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Strict correlation and susceptibility decay

This module accompanies the strict correlation proposition and the
susceptibility lemma in the Gutzwiller ground-state paper.

* The rotated Hamiltonian is written in real occupation coordinates.
  Ground.nonnegative and Ground.simple are spectral assumptions on its
  form. The signs of the state and of the reduced solution are proved.
* Ground.strict_correlation uses the coordinatewise implicit Euler limit
  and the centered tensor identity. Ground.resolvent_entry gives a direct
  proof of the strict resolvent sign without integrating the heat kernel.
* Linearized.local_identity combines the radial equation with the number
  commutator. Its boundary term has zero sum by moment control.
* hilbert_susceptibility derives the strict differential inequality from
  Hilbert-space derivatives, the shifted eigenvalue equation, the
  Hellmann–Feynman diagonal derivative and the tensor transport Doubles.
  LinearData.response in Ground.lean applies the mean value theorem.
-/

namespace Gutzwiller.Correlation

noncomputable section

open Real

abbrev Modes := ℕ × ℕ → ℝ

/-- The diagonal of the doubled Hamiltonian minus twice the ground energy. -/
def diagonal (J μ α E : ℝ) (i : ℕ × ℕ) : ℝ :=
  let n : ℝ := i.1
  let m : ℝ := i.2
  (n^2 + m^2)/4 + n*m + (J-μ-1/4)*(n+m) + 2*J*α^2 - 2*E

/-- The source and pair-transfer terms with signs removed. Natural
    subtraction at the endpoints is multiplied by a vanishing factor. -/
def transfer (r : ℝ) (u : Modes) (i : ℕ × ℕ) : ℝ :=
  let n := i.1
  let m := i.2
  r * sqrt (2*n) * u (n-1,m) + r * sqrt (2*(n+1)) * u (n+1,m) +
  sqrt ((n:ℝ)*(n-1:ℝ)*(m+1)*(m+2)) / 4 * u (n-2,m+2) +
  sqrt ((m:ℝ)*(m-1:ℝ)*(n+1)*(n+2)) / 4 * u (n+2,m-2)

/-- The rotated operator. The physical parameters are d = diagonal J μ α E
    and r = Jα. No sign restriction on d is required. -/
def K (d : Modes) (r : ℝ) (u : Modes) (i : ℕ × ℕ) : ℝ :=
  d i * u i - transfer r u i

def destroy (u : Modes) (i : ℕ × ℕ) : ℝ :=
  sqrt (i.2+1) * u (i.1,i.2+1)

def create (u : Modes) (i : ℕ × ℕ) : ℝ :=
  sqrt i.2 * u (i.1,i.2-1)

def formDomain (u : Modes) : Prop :=
  Summable (fun i : ℕ × ℕ => (((i.1:ℝ)+i.2+1) * u i)^2)

def energy (d : Modes) (r : ℝ) (u : Modes) : ℝ :=
  ∑' i, u i * K d r u i

/-- The spectral input consists of nonnegativity and a simple nullspace
    of the form. It imposes no coefficientwise sign on the state except
    for the choice of its phase at the vacuum. -/
structure Ground (d : Modes) (r : ℝ) (ψ : Modes) : Prop where
  domain : formDomain ψ
  vacuum : 0 < ψ (0,0)
  equation : ∀ i, K d r ψ i = 0
  nonnegative : ∀ u, formDomain u → 0 ≤ energy d r u
  simple : ∀ u, formDomain u → energy d r u = 0 → ∃ s : ℝ, ∀ i, u i = s * ψ i

variable {d ψ u x : Modes} {r : ℝ}

theorem formDomain.of_abs_le (hu : formDomain u) {v : Modes}
    (h : ∀ i, |v i| ≤ |u i|) : formDomain v := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hu
  intro i
  rw [← sq_abs, ← sq_abs (_ * u i), abs_mul, abs_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)) _

theorem Ground.vanish (g : Ground d r ψ) (hu : formDomain u)
    (h₀ : u (0,0) = 0) (h : ∀ i, u i * K d r u i ≤ 0) : ∀ i, u i = 0 := by
  obtain ⟨s, hs⟩ := g.simple u hu (le_antisymm (tsum_nonpos h) (g.nonnegative u hu))
  have hz : s = 0 := (mul_eq_zero.mp ((hs _).symm.trans h₀)).resolve_right g.vacuum.ne'
  intro i
  rw [hs, hz, zero_mul]

theorem transfer_nonneg (hr : 0 < r) (h : ∀ i, 0 ≤ u i) (i : ℕ × ℕ) :
    0 ≤ transfer r u i := by
  dsimp only [transfer]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by positivity) (h _)) (mul_nonneg (by positivity) (h _)))
    (mul_nonneg (by positivity) (h _))) (mul_nonneg (by positivity) (h _))

def negPart (u : Modes) : Modes := fun i => max (-u i) 0

theorem formDomain.neg (hu : formDomain u) : formDomain (negPart u) := by
  apply hu.of_abs_le
  intro i
  rw [negPart, abs_of_nonneg (le_max_right _ _)]
  exact max_le (neg_le_abs _) (abs_nonneg _)

/-- Test the equation by the negative part, using the off-diagonal signs
    before summing. The diagonal drops out at every negative coordinate. -/
theorem negative_row (hr : 0 < r) {i : ℕ × ℕ} (hi : u i < 0) :
    K d r (negPart u) i ≤ -K d r u i := by
  have t : ∀ i, 0 ≤ transfer r (fun j => u j + negPart u j) i := by
    apply transfer_nonneg hr
    intro j
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp (le_max_left _ _)
  have ht : 0 ≤ transfer r u i + transfer r (negPart u) i := by
    convert t i using 1
    dsimp only [transfer]
    ring
  have hn : negPart u i = -u i := max_eq_left (by linarith)
  unfold K
  rw [hn, mul_neg]
  linarith only [ht]

theorem Ground.negative_kernel (g : Ground d r ψ) (hr : 0 < r)
    (hu : formDomain u) (h : ∀ i, u i < 0 → 0 ≤ K d r u i) :
    ∃ s : ℝ, ∀ i, negPart u i = s * ψ i := by
  apply g.simple _ hu.neg
  refine le_antisymm (tsum_nonpos ?_) (g.nonnegative _ hu.neg)
  intro i
  by_cases hi : 0 ≤ u i
  · simp [negPart, hi]
  have hi' := lt_of_not_ge hi
  exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
    ((negative_row hr hi').trans (neg_nonpos.mpr (h i hi')))

theorem Ground.comparison (g : Ground d r ψ) (hr : 0 < r)
    (hu : formDomain u) (h₀ : 0 ≤ u (0,0)) (h : ∀ i, 0 ≤ K d r u i) :
    ∀ i, 0 ≤ u i := by
  obtain ⟨s,hs⟩ := g.negative_kernel hr hu (fun i _ => h i)
  have h₁ : negPart u (0,0) = 0 := by simp [negPart, h₀]
  have hz : s = 0 := (mul_eq_zero.mp ((hs _).symm.trans h₁)).resolve_right g.vacuum.ne'
  intro i
  have h₂ : negPart u i = 0 := by rw [hs, hz, zero_mul]
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq h₂)

theorem Ground.state_nonneg (g : Ground d r ψ) (hr : 0 < r) : ∀ i, 0 ≤ ψ i :=
  g.comparison hr g.domain g.vacuum.le (fun i => (g.equation i).ge)

/-- Projection to odd c-occupation. -/
def oddPart (u : Modes) : Modes := fun i => if i.2 % 2 = 1 then u i else 0

theorem formDomain.odd (hu : formDomain u) : formDomain (oddPart u) := by
  apply hu.of_abs_le
  intro i
  rw [oddPart]
  split <;> simp

theorem K_odd (d : Modes) (r : ℝ) (u : Modes) :
    K d r (oddPart u) = oddPart (K d r u) := by
  funext ⟨n,m⟩
  rcases m with _ | _ | k
  · simp [K, transfer, oddPart]
  · simp [K, transfer, oddPart]
  · by_cases h : k % 2 = 1
    · simp [K, transfer, oddPart, h, show (k+2)%2 = 1 by omega,
        show (k+2+2)%2 = 1 by omega]
    · simp [K, transfer, oddPart, h, show (k+2)%2 ≠ 1 by omega]

theorem Ground.even_state (g : Ground d r ψ) (n m : ℕ) (h : m % 2 = 1) :
    ψ (n,m) = 0 := by
  have v : ∀ i, oddPart ψ i = 0 := by
    apply g.vanish g.domain.odd (by simp [oddPart])
    intro i
    rw [K_odd]
    simp [oddPart, g.equation]
  simpa [oddPart, h] using v (n,m)

theorem Ground.odd_source (g : Ground d r ψ) : oddPart (destroy ψ) = destroy ψ := by
  funext ⟨n,m⟩
  by_cases h : m % 2 = 1
  · simp [oddPart, h]
  · simp [destroy, oddPart, h, g.even_state n (m+1) (by omega)]

theorem Ground.odd_target (g : Ground d r ψ) : oddPart (create ψ) = create ψ := by
  funext ⟨n,m⟩
  cases m with
  | zero => simp [oddPart, create]
  | succ k =>
    by_cases h : (k+1) % 2 = 1
    · simp [oddPart, h]
    · simp [create, oddPart, h, g.even_state n k (by omega)]

theorem Ground.resolvent_nonnegative (g : Ground d r ψ) (hr : 0 < r)
    (hx : formDomain x) (h : K d r x = destroy ψ) : ∀ i, 0 ≤ oddPart x i := by
  apply g.comparison hr hx.odd (by simp [oddPart])
  intro i
  rw [K_odd, h, g.odd_source]
  exact mul_nonneg (sqrt_nonneg _) (g.state_nonneg hr _)

/-- The three rows used in the strict correlation inequality. -/
theorem three_rows (g : Ground d r ψ) :
    d (1,0) * ψ (1,0) = r * sqrt 2 * ψ (0,0) + 2*r*ψ (2,0) ∧
    d (2,0) * ψ (2,0) = 2*r*ψ (1,0) + r * sqrt 6 * ψ (3,0) + ψ (0,2)/2 ∧
    d (0,2) * ψ (0,2) = r * sqrt 2 * ψ (1,2) + ψ (2,0)/2 := by
  have hs : sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_zero.mp (g.equation (1,0))]
    norm_num [transfer, hs]
    exact Or.inl (mul_comm _ _)
  · rw [sub_eq_zero.mp (g.equation (2,0))]
    norm_num [transfer, hs]
    ring
  · rw [sub_eq_zero.mp (g.equation (0,2))]
    norm_num [transfer, hs]
    ring

private theorem component_pos {a b : ℝ} (hb : 0 ≤ b) (h : 0 < a*b) : 0 < b :=
  lt_of_le_of_ne hb (by intro he; rw [← he, mul_zero] at h; exact lt_irrefl _ h)

theorem Ground.strict_coefficients (g : Ground d r ψ) (hr : 0 < r) :
    0 < ψ (1,0) ∧ 0 < ψ (2,0) ∧ 0 < ψ (0,2) := by
  obtain ⟨h₁,h₂,h₃⟩ := three_rows g
  have h := g.state_nonneg hr
  have h₁₀ := component_pos (h (1,0)) (a := d (1,0)) (by
    rw [h₁]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) g.vacuum)
      (mul_nonneg (by positivity) (h _)))
  have h₂₀ := component_pos (h (2,0)) (a := d (2,0)) (by
    rw [h₂]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) (h _)))
      (div_nonneg (h _) (by norm_num)))
  have h₀₂ := component_pos (h (0,2)) (a := d (0,2)) (by
    rw [h₃]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (h _)) (by positivity))
  exact ⟨h₁₀,h₂₀,h₀₂⟩

theorem Ground.shared_coordinate (g : Ground d r ψ) (hr : 0 < r) :
    0 < create ψ (0,1) ∧ 0 < destroy ψ (0,1) := by
  have h := (g.strict_coefficients hr).2.2
  norm_num [create, destroy]
  exact ⟨g.vacuum, by positivity⟩

theorem Ground.resolvent_strict (g : Ground d r ψ) (hr : 0 < r)
    (hx : formDomain x) (h : K d r x = destroy ψ) : 0 < oddPart x (0,1) := by
  have h₁ := g.resolvent_nonnegative hr hx h
  have h₂ : 0 < K d r (oddPart x) (0,1) := by
    rw [K_odd, h, g.odd_source]
    exact (g.shared_coordinate hr).2
  exact component_pos (h₁ _) (a := d (0,1))
    (lt_of_lt_of_le h₂ (sub_le_self _ (transfer_nonneg hr h₁ _)))

/-- The target is odd, so only the odd projection of the solution
    contributes. Thus no sign or parity assumption on x is needed. -/
theorem Ground.resolvent_entry (g : Ground d r ψ) (hr : 0 < r)
    (hx : formDomain x) (h : K d r x = destroy ψ)
    (hs : Summable (fun i => create ψ i * x i)) :
    0 < ∑' i, create ψ i * x i := by
  have he (i : ℕ × ℕ) : create ψ i * x i = create ψ i * oddPart x i := by
    have H := congrFun g.odd_target i
    by_cases hi : i.2 % 2 = 1
    · simp [oddPart, hi]
    · simp [oddPart, hi] at H
      simp [← H]
  apply hs.tsum_pos _ (0,1)
  · rw [he]
    exact mul_pos (g.shared_coordinate hr).1 (g.resolvent_strict hr hx h)
  · intro i
    rw [he]
    exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (g.state_nonneg hr _))
      (g.resolvent_nonnegative hr hx h _)

/-! ## The correlation at every finite time -/

/-- Positivity of the implicit step. A negative coordinate would make
    K applied to the negative part strictly negative there, whereas the
    negative part belongs to the nullspace. -/
theorem Ground.implicit_nonneg (g : Ground d r ψ) (hr : 0 < r)
    {τ : ℝ} (hτ : 0 ≤ τ) (hu : formDomain u)
    (h : ∀ i, 0 ≤ u i + τ * K d r u i) : ∀ i, 0 ≤ u i := by
  have ht (i : ℕ × ℕ) (hi : u i < 0) : 0 < K d r u i := by
    by_contra! hle
    linarith only [mul_nonpos_of_nonneg_of_nonpos hτ hle, h i, hi]
  obtain ⟨s,hs⟩ := g.negative_kernel hr hu (fun i hi => (ht i hi).le)
  intro i
  by_contra! hi
  have hz : K d r (negPart u) i = 0 := by
    rw [← mul_zero s, ← g.equation i]
    dsimp only [K, transfer]
    simp only [hs]
    ring
  exact (not_lt_of_ge hz.ge) ((negative_row hr hi).trans_lt (neg_neg_of_pos (ht i hi)))

/-- Coordinatewise lower bound for arbitrarily many implicit steps of
    length τ. Dropping nonnegative incoming terms gives the exponential
    with the actual diagonal energy. -/
theorem Ground.euler_lower (g : Ground d r ψ) (hr : 0 < r)
    {τ : ℝ} (hτ : 0 ≤ τ) (v : ℕ → Modes) (hv : ∀ i, 0 ≤ v 0 i)
    (mem : ∀ k, formDomain (v (k+1)))
    (step : ∀ k i, v (k+1) i + τ * K d r (v (k+1)) i = v k i)
    (k : ℕ) : (∀ i, 0 ≤ v k i) ∧ ∀ i, v 0 i ≤ exp (k * (τ * d i)) * v k i := by
  induction k with
  | zero => exact ⟨hv, by simp⟩
  | succ k ih =>
    have hp := g.implicit_nonneg hr hτ (mem k) (fun i => (ih.1 i).trans_eq (step k i).symm)
    refine ⟨hp, ?_⟩
    intro i
    have H : v k i ≤ exp (τ * d i) * v (k+1) i := by
      calc
        _ = v (k+1) i + τ * K d r (v (k+1)) i := (step k i).symm
        _ ≤ v (k+1) i + τ * (d i * v (k+1) i) :=
          add_le_add_left (mul_le_mul_of_nonneg_left
            (sub_le_self _ (transfer_nonneg hr hp i)) hτ) _
        _ = (τ * d i + 1) * v (k+1) i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hp i)
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_assoc]
    exact (ih.2 i).trans (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le)

open Filter Topology

/-- Only the coordinatewise Euler limit from the spectral theorem is
    required. The j-th row takes j+1 steps of length t/(j+1). -/
structure Heat (d : Modes) (r t : ℝ) (u y : Modes) where
  v : ℕ → ℕ → Modes
  initial : ∀ j, v j 0 = u
  mem : ∀ j k, formDomain (v j (k+1))
  step : ∀ j k i, v j (k+1) i + t / (j+1:ℝ) * K d r (v j (k+1)) i = v j k i
  limit : ∀ i, Tendsto (fun j => v j (j+1) i) atTop (𝓝 (y i))

variable {t : ℝ} {y : Modes}

theorem Ground.heat_lower (g : Ground d r ψ) (hr : 0 < r)
    (ht : 0 ≤ t) (hu : ∀ i, 0 ≤ u i) (h : Heat d r t u y) (i : ℕ × ℕ) :
    u i ≤ exp (t * d i) * y i := by
  apply ge_of_tendsto' ((h.limit i).const_mul (exp (t * d i)))
  intro j
  have H := (g.euler_lower hr (τ := t / (j+1:ℝ)) (by positivity)
    (h.v j) (by rw [h.initial]; exact hu) (h.mem j) (h.step j) (j+1)).2 i
  rw [h.initial, Nat.cast_succ, show (j+1:ℝ)*(t/(j+1:ℝ)*d i) = t*d i by field_simp] at H
  exact H

/-- The diagonal bound retains a strictly positive contribution from
    the shared occupation (0,1) at every finite nonnegative time. -/
theorem Ground.correlation_bound (g : Ground d r ψ) (hr : 0 < r)
    (ht : 0 ≤ t) (h : Heat d r t (destroy ψ) y)
    {m C : ℝ} (hp : HasSum (fun i => create ψ i * y i) (m^2-C)) :
    0 < create ψ (0,1) * destroy ψ (0,1) / exp (t * d (0,1)) ∧
    create ψ (0,1) * destroy ψ (0,1) / exp (t * d (0,1)) ≤ m^2-C := by
  have hn := g.state_nonneg hr
  have hs : ∀ i, 0 ≤ destroy ψ i := fun i => mul_nonneg (sqrt_nonneg _) (hn _)
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    exact nonneg_of_mul_nonneg_right ((hs i).trans (g.heat_lower hr ht hs h i)) (exp_pos _)
  obtain ⟨h₁,h₂⟩ := g.shared_coordinate hr
  refine ⟨div_pos (mul_pos h₁ h₂) (exp_pos _), ?_⟩
  rw [← hp.tsum_eq]
  refine le_trans ?_ (hp.summable.le_tsum (0,1) (fun i _ =>
    mul_nonneg (mul_nonneg (sqrt_nonneg _) (hn _)) (hy _)))
  rw [div_le_iff₀ (exp_pos _), mul_assoc, mul_comm (y _)]
  exact mul_le_mul_of_nonneg_left (g.heat_lower hr ht hs h _) h₁.le

theorem Ground.strict_correlation (g : Ground d r ψ) (hr : 0 < r)
    (ht : 0 ≤ t) (h : Heat d r t (destroy ψ) y)
    {m C : ℝ} (hp : HasSum (fun i => create ψ i * y i) (m^2-C)) : C < m^2 :=
  sub_pos.mp (let q := g.correlation_bound hr ht h hp; q.1.trans_le q.2)

/-! ## One-site equations in the occupation basis -/

abbrev Site := ℕ → ℝ

def lower (φ : Site) (n : ℕ) : ℝ := sqrt (n+1) * φ (n+1)
def raiseOp (φ : Site) (n : ℕ) : ℝ := sqrt n * φ (n-1)
def number (φ : Site) (n : ℕ) : ℝ := n * φ n

/-- Here δ includes the scalar shift and the subtraction of the ground energy. -/
def siteK (δ : Site) (r : ℝ) (φ : Site) (n : ℕ) : ℝ :=
  δ n * φ n - r * (lower φ n + raiseOp φ n)

/-- Removing the radial and angular derivatives in the correct proportions
    produces a solution of the reduced equation, up to a ground component. -/
def responseVector (J α : ℝ) (φ D : Site) (n : ℕ) : ℝ :=
  (α * D n - number φ n) / (2 * J * α)

variable {J α m m' : ℝ} {δ φ D : Site}

theorem commutator (δ : Site) (r : ℝ) (φ : Site) (n : ℕ) :
    siteK δ r (number φ) n = n * siteK δ r φ n + r * (raiseOp φ n - lower φ n) := by
  cases n with
  | zero => simp [siteK, number, lower, raiseOp]
  | succ k =>
    simp [siteK, number, lower, raiseOp]
    ring

/-- The state equation and its radial derivative. The latter uses the
    Hellmann–Feynman value for the derivative of the scalar shift. -/
structure Linearized (δ : Site) (J α m : ℝ) (φ D : Site) : Prop where
  state : ∀ n, siteK δ (J*α) φ n = 0
  tangent : ∀ n, siteK δ (J*α) D n = J * (lower φ n + raiseOp φ n - 2*m*φ n)

theorem Linearized.inhomogeneous (h : Linearized δ J α m φ D) (hJ : 0 < J)
    (hα : 0 < α) (n : ℕ) :
    siteK δ (J*α) (responseVector J α φ D) n = lower φ n - m * φ n := by
  calc
    _ = (α * siteK δ (J*α) D n - siteK δ (J*α) (number φ) n) / (2*J*α) := by
      simp only [siteK, responseVector, lower, raiseOp]
      ring
    _ = _ := by
      rw [commutator, h.state, h.tangent]
      field_simp
      ring

/-- Boundary term from summation by parts, zero at the vacuum. -/
def flux (α : ℝ) (φ D : Site) (n : ℕ) : ℝ :=
  sqrt n * (n * φ (n-1) * φ n -
    α * (n * φ n * D (n-1) - (n-1:ℝ) * φ (n-1) * D n))

theorem Linearized.local_identity (h : Linearized δ J α m φ D)
    (hJ : 0 < J) (hα : 0 < α) (n : ℕ) :
    4*J*α * ((raiseOp φ n - m * φ n) * responseVector J α φ D n) =
      α * ((lower φ n + raiseOp φ n) * D n) - φ n * lower φ n -
      2*m*α * (φ n * D n) + (flux α φ D (n+1) - flux α φ D n) := by
  have H : 4*J*α * responseVector J α φ D n = 2 * (α * D n - number φ n) := by
    unfold responseVector
    field_simp
    ring
  rw [mul_left_comm, H]
  apply mul_left_cancel₀ hJ.ne'
  have e := h.state n
  have de := h.tangent n
  simp only [siteK, lower, raiseOp, number, flux, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one] at e de ⊢
  linear_combination (n:ℝ) * φ n * de - (n:ℝ) * D n * e

def moment (φ : Site) : Prop := Summable (fun n : ℕ => (((n:ℝ)+1) * φ n)^2)

private theorem ab_square (a b : ℝ) : |a| * |b| ≤ a^2 + b^2 := by
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, sq_nonneg a, sq_nonneg b]

theorem moment.mixed (hφ : moment φ) (hD : moment D) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, |w n| ≤ n+1) :
    Summable (fun n : ℕ => sqrt (n+1) * w n * φ n * D (n+1)) := by
  unfold moment at hφ hD
  have ht := (summable_nat_add_iff 1).2 hD
  apply Summable.of_norm_bounded (hφ.add ht)
  intro n
  have h : sqrt (n+1) ≤ (n:ℝ)+2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [(show 0 ≤ (n:ℝ) by positivity)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ ((n:ℝ)+2) * ((n:ℝ)+1) * |φ n| * |D (n+1)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul h (hw n) (abs_nonneg _) (by positivity)) (abs_nonneg _)) (abs_nonneg _)
    _ = |((n:ℝ)+1)*φ n| * |(((n+1:ℕ):ℝ)+1)*D (n+1)| := by
      rw [abs_mul, abs_mul _ (D _), abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity),
        abs_of_nonneg (show 0 ≤ ((n+1:ℕ):ℝ)+1 by positivity)]
      push_cast
      ring
    _ ≤ _ := ab_square _ _

theorem flux_sum (hφ : moment φ) (hD : moment D) (α : ℝ) :
    HasSum (fun n => flux α φ D (n+1) - flux α φ D n) 0 := by
  have hw (n : ℕ) : |(n:ℝ)+1| ≤ n+1 := (abs_of_nonneg (by positivity)).le
  have ht (n : ℕ) : |(n:ℝ)| ≤ n+1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hs : Summable (fun n => flux α φ D (n+1)) := by
    refine ((hφ.mixed hφ _ hw).sub (((hD.mixed hφ _ hw).sub
      (hφ.mixed hD _ ht)).mul_left α)).congr ?_
    intro n
    simp only [flux, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have H := (hasSum_nat_add_iff 1 (f := flux α φ D)).mp hs.hasSum
  simpa [flux] using hs.hasSum.sub H

/-- Inputs from graph-norm differentiability and normalization.
    D is the real derivative of the positive normalized ground vector. -/
structure Response (δ : Site) (J α m m' : ℝ) (φ D : Site) : Prop extends
    Linearized δ J α m φ D where
  stateMoment : moment φ
  tangentMoment : moment D
  orthogonal : HasSum (fun n => φ n * D n) 0
  value : HasSum (fun n => φ n * lower φ n) m
  slope : HasSum (fun n => (lower φ n + raiseOp φ n) * D n) m'

/-- The angular and radial terms cancel by summing the local identity.
    Centering the target removes the undetermined ground component of X. -/
theorem Response.centered (h : Response δ J α m m' φ D) (hJ : 0 < J) (hα : 0 < α) :
    HasSum (fun n => (raiseOp φ n - m * φ n) * responseVector J α φ D n)
      ((α*m'-m)/(4*J*α)) := by
  have hs := (((h.slope.mul_left α).sub h.value).sub
    (h.orthogonal.mul_left (2*m*α))).add (flux_sum h.stateMoment h.tangentMoment α)
  rw [mul_zero, sub_zero, add_zero] at hs
  apply (hs.div_const (4*J*α)).congr_fun
  intro n
  rw [← h.toLinearized.local_identity hJ hα]
  field_simp

/-- The extra moment on the ground state puts the explicit response
    vector in the number-operator domain needed for the doubled solve. -/
def graphMoment (φ : Site) : Prop :=
  Summable (fun n : ℕ => (((n:ℝ)+1)^2 * φ n)^2)

theorem graphMoment.number_moment (h : graphMoment φ) : moment (number φ) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ h
  intro n
  unfold number
  rw [← mul_assoc, mul_pow, mul_pow _ (φ n)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by nlinarith [(show 0 ≤ (n:ℝ) by positivity)]) _)
    (sq_nonneg _)

theorem response_moment (h : graphMoment φ) (hD : moment D) (J α : ℝ) :
    moment (responseVector J α φ D) := by
  have hn := h.number_moment
  unfold moment at hn hD ⊢
  have hb := (((hD.mul_left (α^2)).add hn).mul_left 2).div_const ((2*J*α)^2)
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hb
  intro n
  rw [responseVector, ← mul_div_assoc, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [sq_nonneg (((n:ℝ)+1)*(α * D n + number φ n))]

/-- Obtaining the linearized equation from coordinatewise differentiation.
    The input diagonal derivative is the Hellmann–Feynman identity after
    subtracting the ground energy from the one-site diagonal. -/
theorem linearize {a : ℝ → Site} {v : ℝ → Site}
    (hd : ∀ n, HasDerivAt (fun z => v z n) (2*J*m) α)
    (hφ : ∀ n, HasDerivAt (fun z => a z n) (D n) α)
    (he : ∀ᶠ z in 𝓝 α, ∀ n, siteK (v z) (J*z) (a z) n = 0) :
    Linearized (v α) J α m (a α) D := by
  refine ⟨he.self_of_nhds, ?_⟩
  intro n
  have hl := (hφ (n+1)).const_mul (sqrt (n+1))
  have hr := (hφ (n-1)).const_mul (sqrt n)
  have h := ((hd n).mul (hφ n)).sub
    (((hasDerivAt_id' α).const_mul J).mul (hl.add hr))
  have hz : HasDerivAt (fun z : ℝ => (0:ℝ)) _ α :=
    h.congr_of_eventuallyEq (he.mono (fun z hz => (hz n).symm))
  have heq := hz.unique (hasDerivAt_const _ _)
  simp only [Pi.add_apply] at heq
  unfold siteK lower raiseOp
  linear_combination heq

/-! ## The susceptibility -/

def cross (φ X : Site) (m : ℝ) : ℝ :=
  ∑' n, (raiseOp φ n - m * φ n) * X n

/-- Remaining tensor input. It transports the inhomogeneous equation
    and the centered pairing, for any solution X. No sign is imposed on
    X, the transformed solution, or the pairing. -/
def Doubles (d : Modes) (δ : Site) (r m : ℝ) (φ : Site) : Prop :=
  ∀ (X : Site), moment X → (∀ n, siteK δ r X n = lower φ n - m * φ n) →
    ∀ c : ℝ, HasSum (fun n => (raiseOp φ n - m * φ n) * X n) c →
    ∃ ψ x : Modes, Ground d r ψ ∧ formDomain x ∧ K d r x = destroy ψ ∧
      HasSum (fun i => create ψ i * x i) (-c)

theorem Doubles.negative (H : Doubles d δ r m φ) (hr : 0 < r)
    {X : Site} (hX : moment X) (h : ∀ n, siteK δ r X n = lower φ n - m * φ n)
    {c : ℝ} (hc : HasSum (fun n => (raiseOp φ n - m * φ n) * X n) c) : c < 0 := by
  obtain ⟨ψ,x,g,hx,he,hs⟩ := H X hX h c hc
  have hp := g.resolvent_entry hr hx he hs.summable
  rw [hs.tsum_eq] at hp
  exact neg_pos.mp hp

variable {f : ℝ → ℝ}

/-- The quotient rule and the centered response calculation give the
    susceptibility derivative without a separate angular response input. -/
theorem susceptibility_derivative (hJ : 0 < J) (hα : 0 < α)
    (h : Response δ J α (f α) m' φ D) (hf : HasDerivAt f m' α) :
    HasDerivAt (fun z => f z / z)
      (4*J/α * cross φ (responseVector J α φ D) (f α)) α := by
  apply (hf.div (hasDerivAt_id' α) hα.ne').congr_deriv
  rw [cross, (h.centered hJ hα).tsum_eq]
  field_simp

theorem susceptibility_negative (hJ : 0 < J) (hα : 0 < α)
    (h : Response δ J α (f α) m' φ D) (hf : HasDerivAt f m' α) (hφ : graphMoment φ)
    (H : Doubles d δ (J*α) (f α) φ) :
    deriv (fun z => f z / z) α < 0 := by
  have ht := H.negative (mul_pos hJ hα) (response_moment hφ h.tangentMoment J α)
    (h.toLinearized.inhomogeneous hJ hα) (h.centered hJ hα)
  rw [(susceptibility_derivative hJ hα h hf).deriv, cross, (h.centered hJ hα).tsum_eq]
  exact mul_neg_of_pos_of_neg (by positivity) ht

/-- The derivative hypothesis in Ground.lean, with an explicit witness. -/
theorem susceptibility (hJ : 0 < J) (hα : 0 < α)
    (h : Response δ J α (f α) m' φ D) (hf : HasDerivAt f m' α) (hφ : graphMoment φ)
    (H : Doubles d δ (J*α) (f α) φ) :
    ∃ b : ℝ, HasDerivAt (fun z => f z / z) b α ∧ b < 0 := by
  have hd := susceptibility_derivative hJ hα h hf
  exact ⟨_, hd, hd.deriv ▸ susceptibility_negative hJ hα h hf hφ H⟩

/-! ## Recovering the scalar derivative data from real Hilbert space -/

abbrev H := lp (fun _ : ℕ => ℝ) 2

private theorem dot_sum (u v : H) :
    HasSum (fun n => u n * v n) (inner ℝ u v) := by
  apply (lp.hasSum_inner (𝕜 := ℝ) u v).congr_fun
  intro i
  change u i * v i = v i * u i
  exact mul_comm _ _

private theorem dot_deriv {a b : ℝ → H} {A B : H}
    (ha : HasDerivAt a A α) (hb : HasDerivAt b B α) :
    HasDerivAt (fun z => inner ℝ (a z) (b z))
      (inner ℝ A (b α) + inner ℝ (a α) B) α := by
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt α ha).clm_apply hb

theorem coordinate_deriv {a : ℝ → H} {A : H} (ha : HasDerivAt a A α) (n : ℕ) :
    HasDerivAt (fun z => a z n) (A n) α := by
  let p : H →ₗ[ℝ] ℝ :=
    { toFun := fun u => u n
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let P := p.mkContinuous 1 (fun u => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) u n)
  exact P.hasFDerivAt.comp_hasDerivAt α ha

/-- Differentiate the normalization and the one-site expectation in ℓ².
    b(z) is the annihilation operator applied to a(z). -/
theorem hilbert_response {a b : ℝ → H} {A B : H}
    (ha : HasDerivAt a A α) (hb : HasDerivAt b B α)
    (hu : ∀ᶠ z in 𝓝 α, ∀ n, b z n = lower (a z) n)
    (hn : ∀ᶠ z in 𝓝 α, ‖a z‖ = 1)
    (hf : ∀ᶠ z in 𝓝 α, f z = inner ℝ (a z) (b z))
    (hlin : Linearized δ J α (f α) (a α) A)
    (hm : moment (a α)) (hm' : moment A) :
    ∃ c : ℝ, Response δ J α (f α) c (a α) A ∧ HasDerivAt f c α := by
  have he (n : ℕ) : B n = lower A n := by
    apply (coordinate_deriv hb n).unique
    apply ((coordinate_deriv ha (n+1)).const_mul (sqrt (n+1))).congr_of_eventuallyEq
    exact hu.mono fun z hz => hz n
  have hc : HasDerivAt (fun _ : ℝ => (1:ℝ)) _ α :=
    (dot_deriv ha ha).congr_of_eventuallyEq (hn.mono (by
      intro z hz
      simp only [real_inner_self_eq_norm_sq, hz, one_pow]))
  have hzero := hc.unique (hasDerivAt_const _ _)
  rw [real_inner_comm (a α) A] at hzero
  have ho : inner ℝ (a α) A = 0 := by linarith
  have hv := hu.self_of_nhds
  refine ⟨_, ?_, (dot_deriv ha hb).congr_of_eventuallyEq hf⟩
  refine ⟨hlin, hm, hm', ?_, ?_, ?_⟩
  · rw [← ho]
    exact dot_sum _ _
  · rw [hf.self_of_nhds]
    exact (dot_sum _ _).congr_fun fun i => by rw [hv]
  · have hs : HasSum (fun n => raiseOp (a α) n * A n) (inner ℝ (a α) B) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, raiseOp, Nat.cast_zero, sqrt_zero, zero_mul,
        sub_zero]
      apply (dot_sum _ _).congr_fun
      intro i
      rw [he, lower, Nat.add_sub_cancel]
      push_cast
      ring
    apply ((dot_sum A (b α)).add hs).congr_fun
    intro i
    rw [hv]
    ring

/-- Combined statement with the differentiated equations and the
    expectation derivative proved above, using the usual graph data. -/
theorem hilbert_susceptibility {a b : ℝ → H} {A B : H} {v : ℝ → Site}
    (hJ : 0 < J) (hα : 0 < α) (ha : HasDerivAt a A α) (hb : HasDerivAt b B α)
    (hu : ∀ᶠ z in 𝓝 α, ∀ n, b z n = lower (a z) n)
    (hn : ∀ᶠ z in 𝓝 α, ‖a z‖ = 1)
    (hf : ∀ᶠ z in 𝓝 α, f z = inner ℝ (a z) (b z))
    (hd : ∀ n, HasDerivAt (fun z => v z n) (2*J*f α) α)
    (he : ∀ᶠ z in 𝓝 α, ∀ n, siteK (v z) (J*z) (a z) n = 0)
    (hm : graphMoment (a α)) (hm' : moment A)
    (hdbl : Doubles d (v α) (J*α) (f α) (a α)) :
    ∃ c : ℝ, HasDerivAt (fun z => f z / z) c α ∧ c < 0 := by
  have hm₁ : moment (a α) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hm
    intro n
    rw [mul_pow, mul_pow _ (a α n)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by nlinarith [(show 0 ≤ (n:ℝ) by positivity)]) _)
      (sq_nonneg _)
  have hl := linearize (a := fun z n => a z n) hd (coordinate_deriv ha) he
  obtain ⟨_,h,hf'⟩ := hilbert_response ha hb hu hn hf hl hm₁ hm'
  exact susceptibility hJ hα h hf' hm hdbl

end
end Gutzwiller.Correlation
