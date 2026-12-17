import Theorem1E.Critical
import Theorem1ABCD.Minimization.Model
import Theorem1ABCD.Correlation.Regularity

/-!
# Joint cubic response from occupation recurrences

This file proves Critical.CubicLaw at every positive nonintegral μ for
the actual linear minimizing family in Model.lean. It derives the limit
from Jacobi rows and variational bounds. In particular it uses neither
positive-source susceptibility decay nor a differentiated Taylor remainder.

* centered_limit pins the simple atomic occupation uniformly near the lobe.
* jacobi gives the exact equation x = |n⟩ + r F(x) after fixing x(n) = 1.
* divided and diff_limit control a secant between r and qr. Successive
  uses of the difference equation remove powers of r coordinatewise.
* shift_limit and near_limit take q = 0 and q = 1 ± r³. The first finds
  the quartic energy coefficient. The second keeps the neighboring
  energy values correlated, even on a shrinking separation of order r⁴.
* energy_peano and energy_boundary identify the quartic Peano coefficient
  of the actual infimum for both signs of the source.
* joint applies the variational secants from Zero.lean to squeeze the
  actual response. law uses the product filter in the statement.
-/

namespace Gutzwiller.Cubic
noncomputable section

open Filter Topology Quartic Phase Attainment

abbrev Seq := ℕ → ℝ

/-- At fixed occupation n the diagonal a is J times the reduced inverse. -/
def invGap (n : ℕ) (J s : ℝ) : Seq := fun k => J * weight J s n k

def F (n : ℕ) (a x : Seq) : Seq := fun k => a k * (field x k - field x n * x k)

def G (n : ℕ) (a x y z : Seq) : Seq :=
  fun k => a k * (field z k - field x n * z k - field z n * y k)

def centered (n : ℕ) (J s r : ℝ) : Seq :=
  fun k => ‖(branch J s r).ψ k‖ / ‖(branch J s r).ψ n‖

def atomic (n : ℕ) (a : Seq) := F n a (ket n)
def second (n : ℕ) (a : Seq) := G n a (ket n) (ket n) (atomic n a)

def solves (n : ℕ) (a : Seq) (r : ℝ) (x : Seq) : Prop :=
  ∀ k, x k = ket n k + r * F n a x k

variable {J s r q μ : ℝ} {a x y z : Seq} {n : ℕ}

theorem inv_center (n : ℕ) (J s : ℝ) : invGap n J s n = 0 := by
  simp [invGap, weight]

theorem vanish (h : a n = 0) (k : ℕ) : a k * ket n k = 0 := by
  by_cases hk : k = n <;> simp [ket, h, hk]

theorem step (h : ∀ k, x k = y k + r * z k) (k : ℕ) :
    field x k = field y k + r * field z k := by
  unfold field
  rw [h, h]
  ring

theorem difference (n : ℕ) (a : Seq) (h : ∀ k, x k = y k + r * z k) (k : ℕ) :
    F n a x k = F n a y k + r * G n a x y z k := by
  unfold F G
  rw [step h k, step h n, h k]
  ring

theorem scale (n : ℕ) (a x y z : Seq) (r : ℝ) (k : ℕ) :
    G n a x y (fun i => r*z i) k = r * G n a x y z k := by
  dsimp only [G, field]
  ring

/-- Position of the simple occupation in the open interval between ties. -/
def Local (n : ℕ) (J s : ℝ) : Prop :=
  0 < J ∧ (n:ℝ)-1 < s-J ∧ s-J < n ∧ n₀ J s = n

theorem Local.simple (h : Local n J s) : ∀ k : ℕ, s-J ≠ (k:ℝ) := by
  intro k hk
  apply h.2.2.1.ne
  rw [← h.2.2.2]
  exact degenerate_iff.mp ⟨k, hk⟩

theorem jacobi (h : Local n J s) (hr : 0 < r) :
    solves n (invGap n J s) r (centered n J s r) ∧
    Zero.normalized J s r = field (F n (invGap n J s) (centered n J s r)) n := by
  have hJ := h.1
  have hn := h.2.2.2
  have he := Regularity.amplitude_equation hJ hr (family hJ s)
    (branch_minimum hJ s r hr.le)
  have hc : 0 < ‖(branch J s r).ψ n‖ :=
    Regularity.amplitude_positive hJ hr (family hJ s) (branch_minimum hJ s r hr.le) n
  let v := centered n J s r
  have hv : v n = 1 := div_self hc.ne'
  have H (k : ℕ) : (gap J s n k + Zero.shift J s r) * v k = J*r * field v k := by
    have Hk := he k
    unfold Correlation.siteK Correlation.lower Correlation.raiseOp Regularity.amplitude
      Regularity.δ at Hk
    simp only [gap, Zero.shift, hn, v, centered, field]
    change (Phase.V J s k - Phase.V J s n + _) * _ = _
    field_simp
    linarith only [Hk]
  have C : Zero.shift J s r = J*r*field v n := by
    simpa only [gap, sub_self, zero_add, hv, mul_one] using H n
  have hs : solves n (invGap n J s) r v := by
    intro k
    by_cases hk : k = n
    · subst k
      simp only [hv, ket, if_true, F, inv_center, zero_mul, mul_zero, add_zero]
    have hg := (gap_positive h.simple (show occupation J s = n from hn) hk).ne'
    have hrow := H k
    rw [C] at hrow
    rw [ket, if_neg hk, zero_add, F, invGap, weight_eq]
    field_simp
    linarith only [hrow]
  refine ⟨hs, ?_⟩
  change Zero.shift J s r / (J*r^2) = field (F n (invGap n J s) v) n
  rw [C, step hs n, field_diagonal, zero_add]
  field_simp

/-- The first Jacobi correction is the first reduced-resolvent vector. -/
theorem atomic_eq (n : ℕ) (J s : ℝ) :
    atomic n (invGap n J s) = u₁ J (weight J s n) n := by
  funext k
  rw [atomic, F, field_diagonal, invGap, u₁, diagonal]
  ring

theorem simple_coeff (n : ℕ) (J s : ℝ) :
    field (atomic n (invGap n J s)) n = simpleResponse J s n := by
  rw [atomic_eq]
  have h : J * loop (weight J s n) n = simpleResponse J s n := particle_hole_sum _ _ _
  rw [← h]
  simp only [u₁, field, loop, diagonal]
  ring

theorem second_zero (n : ℕ) (a : Seq) : field (second n a) n = 0 := by
  rcases n with _ | _ | k
  all_goals simp (disch := omega) [field, second, G, atomic, F, ket, if_neg]

/-- A continuous lower bound for all off-centre gaps. -/
def bound (n : ℕ) (J s : ℝ) :=
  min ((n:ℝ)+J-s) (s-J-n+1)

theorem bound_pos (h : Local n J s) : 0 < bound n J s := by
  obtain ⟨_,hl,hu,_⟩ := h
  exact lt_min (by linarith) (by linarith)

theorem lower_gap (h : Local n J s) {k : ℕ} (hk : k ≠ n) :
    bound n J s ≤ Phase.V J s k - Phase.V J s n := by
  obtain ⟨_,hl,hu,_⟩ := h
  rw [atomic_difference]
  rcases hk.lt_or_gt with h|h
  · apply min_le_of_right_le
    have he : (k:ℝ)+1 ≤ n := by exact_mod_cast h
    have hg : 0 ≤ (n:ℝ)-k-1 := by linarith
    linarith [mul_nonneg hg (show 0 ≤ s-J-n+1 by linarith),
      mul_nonneg hg (show 0 ≤ (n:ℝ)-k by linarith)]
  · apply min_le_of_left_le
    have he : (n:ℝ)+1 ≤ k := by exact_mod_cast h
    have hg : 0 ≤ (k:ℝ)-n-1 := by linarith
    linarith [mul_nonneg hg (show 0 ≤ (n:ℝ)+J-s by linarith),
      mul_nonneg hg (show 0 ≤ (k:ℝ)-n by linarith)]

def major (n : ℕ) (J s r : ℝ) : ℝ :=
  2*J*r*(2+4*(Phase.V J s n + 2*J*r + (s-J+1/2+2*J*r)^2))

theorem concentration (h : Local n J s) (hr : 0 < r) :
    Zero.outside (branch J s r) n ≤ major n J s r / bound n J s := by
  let u := branch J s r
  let d := Coercivity.density u
  have hd : 0 ≤ d := Coercivity.density_nonneg _
  have hJ := h.1
  have hn := h.2.2.2
  have hc : bound n J s * Zero.outside u n ≤ State.diagonal J s u - Phase.V J s n := by
    have hg : ∀ k, k ≠ n₀ J s → bound n J s ≤ Phase.V J s k - Phase.V J s (n₀ J s) := by
      rw [hn]
      exact fun _ hk => lower_gap h hk
    simpa only [hn] using Zero.cost_bound u hg
  have he : State.linear J s u r ≤ Phase.V J s n + J*r^2 := by
    rw [show State.linear J s u r = _ from branch_minimum hJ s r hr.le, ← hn]
    exact sub_nonneg.mp (Zero.shift_nonneg hJ s hr)
  have he' : State.diagonal J s u - Phase.V J s n ≤ 2*J*r*(d+1) := by
    have hf : u.field.re ≤ d+1 := by
      refine (Complex.re_le_norm _).trans ((Coercivity.radius_le u).trans ?_)
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    rw [State.linear] at he
    linarith only [he,mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*J*r by positivity)]
  have l : d^2/2 - (s-J+1/2)*d ≤ State.diagonal J s u := Coercivity.diagonal_lower J s u
  rw [le_div_iff₀ (bound_pos h), mul_comm]
  unfold major
  exact hc.trans (he'.trans (mul_le_mul_of_nonneg_left (by
    linarith only [he', l, sq_nonneg (d-2*(s-J+1/2+2*J*r)), sq_nonneg (d-1/2)])
      (by positivity)))

variable {ι : Type} {ℓ : Filter ι} {j b t z' : ι → ℝ} {j₀ b₀ : ℝ}

theorem centered_limit (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (ht : Tendsto t ℓ (𝓝 0)) (hp : ∀ᶠ i in ℓ, 0 < t i)
    (h₀ : Local n j₀ b₀) (h : ∀ᶠ i in ℓ, Local n (j i) (b i)) :
    Tendsto (fun i => centered n (j i) (b i) (t i)) ℓ (𝓝 (ket n)) := by
  have hl : Tendsto (fun i => (j i,b i,t i)) ℓ (𝓝 (j₀,b₀,0)) :=
    hj.prodMk_nhds (hb.prodMk_nhds ht)
  have hm : Continuous (fun p : ℝ × ℝ × ℝ => major n p.1 p.2.1 p.2.2) := by
    unfold major Phase.V
    fun_prop
  have hd : Continuous (fun p : ℝ × ℝ × ℝ => bound n p.1 p.2.1) := by
    unfold bound
    fun_prop
  have hh := (hm.continuousAt.tendsto.comp hl).div (hd.continuousAt.tendsto.comp hl)
    (bound_pos h₀).ne'
  simp only [show major n j₀ b₀ 0 = 0 by simp [major], zero_div] at hh
  let u := fun i => branch (j i) (b i) (t i)
  have ho : Tendsto (fun i => Zero.outside (u i) n) ℓ (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => Zero.outside_nonneg _ _) ?_
    filter_upwards [h,hp] with i hi hi'
    exact concentration hi hi'
  have hc : Tendsto (fun i => ‖(u i).ψ n‖) ℓ (𝓝 1) := by
    simpa only [Zero.outside, sub_sub_cancel, sub_zero, Real.sqrt_one,
      Real.sqrt_sq (norm_nonneg _)] using (ho.const_sub 1).sqrt
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases hk : k = n
  · subst k
    simpa only [centered, ket, if_true, div_one] using hc.div hc one_ne_zero
  have hk' : Tendsto (fun i => ‖(u i).ψ k‖ ^ 2) ℓ (𝓝 0) :=
    tendsto_const_nhds.squeeze' ho (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => Zero.coordinate_bound _ hk)
  have hk'' : Tendsto (fun i => ‖(u i).ψ k‖) ℓ (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hk'.sqrt
  simpa only [centered, ket, if_neg hk, zero_div] using hk''.div hc one_ne_zero

def diff (r q : ℝ) (x y : Seq) : Seq := fun k => (x k - y k) / ((1-q)*r)

theorem diff_expansion (hd : (1-q)*r ≠ 0) (x y : Seq) (k : ℕ) :
    x k = y k + (1-q)*r*diff r q x y k := by
  rw [diff, mul_div_cancel₀ _ hd]
  ring

theorem diff_step (hx : solves n a r x) (hy : solves n a (q*r) y)
    (hd : (1-q)*r ≠ 0) (k : ℕ) :
    diff r q x y k = F n a x k + q*r * G n a x y (diff r q x y) k := by
  have E := difference n a (diff_expansion hd x y) k
  apply mul_left_cancel₀ hd
  linear_combination hx k - hy k - diff_expansion hd x y k + q*r * E

def jet (n : ℕ) (a x y z : Seq) (q : ℝ) : Seq := fun k =>
  G n a x (ket n) (F n a x) k + q * G n a x y z k

def cubic (n : ℕ) (a x y z : Seq) (q : ℝ) : Seq := fun k =>
  a k * (field (jet n a x y z q) k - field (F n a x) n * z k -
    q * field z n * F n a y k)

theorem split_diff (hx : solves n a r x) (hy : solves n a (q*r) y)
    (hd : (1-q)*r ≠ 0) (k : ℕ) :
    diff r q x y k = atomic n a k + r * jet n a x y (diff r q x y) q k := by
  rw [diff_step hx hy hd, jet, atomic]
  linear_combination difference n a hx k

theorem diff_second (h : a n = 0) (hx : solves n a r x) (hy : solves n a (q*r) y)
    (hd : (1-q)*r ≠ 0) (k : ℕ) :
    G n a x y (diff r q x y) k =
      second n a k + r * cubic n a x y (diff r q x y) q k := by
  have hu := step (split_diff hx hy hd) k
  have hz : field x n = r * field (F n a x) n := by
    rw [step hx n, field_diagonal, zero_add]
  have hv : a k * y k = a k * (q*r*F n a y k) := by
    linear_combination a k * hy k + vanish h k
  rw [G, second, G, field_diagonal, cubic, hu, hz]
  linear_combination -field (diff r q x y) n * hv + field (atomic n a) n * vanish h k

/-- Two nearby solutions give an exact energy secant. No derivative
    or estimate for the difference quotient has been used here. -/
theorem divided (h : a n = 0) (hx : solves n a r x) (hy : solves n a (q*r) y)
    (hd : (1-q)*r ≠ 0) :
    (field (F n a x) n - field (F n a y) n) / ((1-q)*r^2) =
      field (cubic n a x y (diff r q x y) q) n := by
  have hen : (1-q)*r^2 ≠ 0 := mul_ne_zero (left_ne_zero_of_mul hd)
    (pow_ne_zero _ (right_ne_zero_of_mul hd))
  rw [step (difference n a (diff_expansion hd x y)) n,
    step (diff_second h hx hy hd) n, second_zero]
  apply (div_eq_iff hen).mpr
  ring

theorem cubic_atomic (n : ℕ) (J s q : ℝ) :
    cubic n (invGap n J s) (ket n) (ket n) (atomic n (invGap n J s)) q =
      fun k => (1+q) * u₃ J (weight J s n) n k := by
  let a := invGap n J s
  let p := atomic n a
  let w := weight J s n
  have hp : p = u₁ J w n := atomic_eq n J s
  have ht : second n a = u₂ J w n := by
    funext k
    change a k * (field p k - field (ket n) n * p k - field p n * ket n k) = _
    rw [field_diagonal]
    change _ = w k * (J * field (u₁ J w n) k)
    rw [← hp]
    have hv := vanish (inv_center n J s) k
    change J*w k * ket n k = 0 at hv
    change J*w k * _ = _
    linear_combination -field p n * hv
  have hg : jet n a (ket n) (ket n) p q = fun k => (1+q)*u₂ J w n k := by
    funext k
    change second n a k + q * second n a k = _
    rw [ht]
    ring
  have hu : e₂ J w n = J - J * field p n := by rw [hp, e₂]
  funext k
  change a k * (field (jet n a (ket n) (ket n) p q) k -
    field p n * p k - q * field p n * p k) = (1+q)*u₃ J w n k
  rw [hg, u₃, hu, ← hp]
  change J*w k * _ = _
  simp only [diagonal, field]
  ring

variable {A X Y Z : ι → Seq} {Q : ℝ}

theorem inv_limit (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (h₀ : Local n j₀ b₀) :
    Tendsto (fun i => invGap n (j i) (b i)) ℓ (𝓝 (invGap n j₀ b₀)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases hk : k = n
  · subst k
    simp only [inv_center]
    exact tendsto_const_nhds
  have ht (m : ℕ) : Tendsto (fun i => Quartic.V (j i) (b i) m) ℓ
      (𝓝 (Quartic.V j₀ b₀ m)) := by
    unfold Quartic.V Phase.V
    exact ((hj.sub hb).mul_const _).add_const _
  have hp := gap_positive h₀.simple (show occupation j₀ b₀ = n from h₀.2.2.2) hk
  simp only [invGap, weight, if_neg hk]
  exact hj.mul (((ht k).sub (ht n)).inv₀ hp.ne')

theorem field_limit (hx : Tendsto X ℓ (𝓝 x)) (k : ℕ) :
    Tendsto (fun i => field (X i) k) ℓ (𝓝 (field x k)) :=
  ((tendsto_pi_nhds.mp hx (k+1)).const_mul _).add
    ((tendsto_pi_nhds.mp hx (k-1)).const_mul _)

theorem F_limit (ha : Tendsto A ℓ (𝓝 a)) (hx : Tendsto X ℓ (𝓝 x)) (n : ℕ) :
    Tendsto (fun i => F n (A i) (X i)) ℓ (𝓝 (F n a x)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact (tendsto_pi_nhds.mp ha k).mul ((field_limit hx k).sub
    ((field_limit hx n).mul (tendsto_pi_nhds.mp hx k)))

theorem G_limit (ha : Tendsto A ℓ (𝓝 a)) (hx : Tendsto X ℓ (𝓝 x))
    (hy : Tendsto Y ℓ (𝓝 y)) (hz : Tendsto Z ℓ (𝓝 z)) (n : ℕ) :
    Tendsto (fun i => G n (A i) (X i) (Y i) (Z i)) ℓ (𝓝 (G n a x y z)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact (tendsto_pi_nhds.mp ha k).mul (((field_limit hz k).sub
    ((field_limit hx n).mul (tendsto_pi_nhds.mp hz k))).sub
    ((field_limit hz n).mul (tendsto_pi_nhds.mp hy k)))

theorem cubic_limit (ha : Tendsto A ℓ (𝓝 a)) (hx : Tendsto X ℓ (𝓝 x))
    (hy : Tendsto Y ℓ (𝓝 y)) (hz : Tendsto Z ℓ (𝓝 z)) (hq : Tendsto z' ℓ (𝓝 Q)) (n : ℕ) :
    Tendsto (fun i => cubic n (A i) (X i) (Y i) (Z i) (z' i)) ℓ
      (𝓝 (cubic n a x y z Q)) := by
  have hj : Tendsto (fun i => jet n (A i) (X i) (Y i) (Z i) (z' i)) ℓ
      (𝓝 (jet n a x y z Q)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    exact (tendsto_pi_nhds.mp (G_limit ha hx tendsto_const_nhds (F_limit ha hx n) n) k).add
      (hq.mul (tendsto_pi_nhds.mp (G_limit ha hx hy hz n) k))
  apply tendsto_pi_nhds.mpr
  intro k
  exact (tendsto_pi_nhds.mp ha k).mul (((field_limit hj k).sub
    ((field_limit (F_limit ha hx n) n).mul (tendsto_pi_nhds.mp hz k))).sub
    ((hq.mul (field_limit hz n)).mul (tendsto_pi_nhds.mp (F_limit ha hy n) k)))

/-- The factor t on the right of the exact divided-difference equation
    buys one power of t. The estimates are coordinatewise. -/
theorem diff_limit (ha : Tendsto A ℓ (𝓝 a)) (hx : Tendsto X ℓ (𝓝 (ket n)))
    (hy : Tendsto Y ℓ (𝓝 (ket n))) (hq : Tendsto z' ℓ (𝓝 Q))
    (ht : Tendsto t ℓ (𝓝 0)) (h : ∀ᶠ i in ℓ, solves n (A i) (t i) (X i) ∧
      solves n (A i) (z' i*t i) (Y i) ∧ (1-z' i)*t i ≠ 0)
    (k : ℕ) (hh : Tendsto (fun i => (t i)^(k+1) • diff (t i) (z' i) (X i) (Y i)) ℓ (𝓝 0)) :
    Tendsto (fun i => diff (t i) (z' i) (X i) (Y i)) ℓ (𝓝 (atomic n a)) := by
  let D := fun i => diff (t i) (z' i) (X i) (Y i)
  have improve (p : ℕ) (hp : Tendsto (fun i => (t i)^(p+1) • D i) ℓ (𝓝 0)) :
      Tendsto (fun i => (t i)^p • D i) ℓ (𝓝 ((0:ℝ)^p • atomic n a)) := by
    have H := ((ht.pow p).smul (F_limit ha hx n)).add (hq.smul (G_limit ha hx hy hp n))
    have hg : G n a (ket n) (ket n) 0 = 0 := by funext l; simp [G, field]
    rw [hg, smul_zero, add_zero] at H
    apply H.congr'
    filter_upwards [h] with i hi
    funext l
    change (t i)^p * F n (A i) (X i) l + z' i * G n (A i) (X i) (Y i)
      (fun j => (t i)^(p+1) * D i j) l = (t i)^p * D i l
    rw [scale]
    have he := diff_step hi.1 hi.2.1 hi.2.2 l
    change D i l = F n (A i) (X i) l + z' i*t i * G n (A i) (X i) (Y i) (D i) l at he
    linear_combination -(t i)^p * he
  induction k with
  | zero => simpa only [pow_zero, one_smul] using improve 0 hh
  | succ k ih =>
    apply ih
    simpa only [zero_pow (Nat.succ_ne_zero k), zero_smul] using improve (k+1) hh

/-- Limit of the divided energy shift at two nearby source strengths.
    Q = 0 compares with the atomic value, Q = 1 computes the radial secant. -/
theorem divided_limit (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (hx : Tendsto X ℓ (𝓝 (ket n))) (hy : Tendsto Y ℓ (𝓝 (ket n)))
    (hq : Tendsto z' ℓ (𝓝 Q)) (ht : Tendsto t ℓ (𝓝 0)) (h₀ : Local n j₀ b₀)
    (h : ∀ᶠ i in ℓ, solves n (invGap n (j i) (b i)) (t i) (X i) ∧
      solves n (invGap n (j i) (b i)) (z' i*t i) (Y i) ∧ (1-z' i)*t i ≠ 0)
    (k : ℕ) (hh : Tendsto (fun i => (t i)^(k+1) • diff (t i) (z' i) (X i) (Y i)) ℓ (𝓝 0)) :
    Tendsto (fun i =>
      (field (F n (invGap n (j i) (b i)) (X i)) n -
       field (F n (invGap n (j i) (b i)) (Y i)) n) / ((1-z' i)*t i^2)) ℓ
      (𝓝 ((1+Q) * field (u₃ j₀ (weight j₀ b₀ n) n) n)) := by
  have ha := inv_limit hj hb h₀
  have hd := diff_limit ha hx hy hq ht h k hh
  have hh' := field_limit (cubic_limit ha hx hy hd hq n) n
  rw [cubic_atomic] at hh'
  have he (v : Seq) : field (fun k => (1+Q)*v k) n = (1+Q)*field v n := by
    unfold field; ring
  rw [he] at hh'
  apply hh'.congr'
  filter_upwards [h] with i hi
  exact (divided (inv_center _ _ _) hi.1 hi.2.1 hi.2.2).symm

def third (n : ℕ) (J s : ℝ) : ℝ := field (u₃ J (weight J s n) n) n

theorem shift_limit (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (ht : Tendsto t ℓ (𝓝 0)) (hp : ∀ᶠ i in ℓ, 0 < t i)
    (h₀ : Local n j₀ b₀) (h : ∀ᶠ i in ℓ, Local n (j i) (b i)) :
    Tendsto (fun i => (Zero.normalized (j i) (b i) (t i) - Critical.response (j i) (b i)) /
      t i^2) ℓ (𝓝 (third n j₀ b₀)) := by
  let X := fun i => centered n (j i) (b i) (t i)
  have hx := centered_limit hj hb ht hp h₀ h
  have H := divided_limit hj hb hx (Y := fun _ => ket n) tendsto_const_nhds
    (z' := fun _ => 0) tendsto_const_nhds ht h₀
  have hstep : ∀ᶠ i in ℓ, solves n (invGap n (j i) (b i)) (t i) (X i) ∧
      solves n (invGap n (j i) (b i)) (0*t i) (ket n) ∧ (1-0)*t i ≠ 0 := by
    filter_upwards [h,hp] with i hi hi'
    exact ⟨(jacobi hi hi').1, fun _ => by simp, by simpa using hi'.ne'⟩
  have hdiff : Tendsto (fun i => (t i)^(0+1) • diff (t i) 0 (X i) (ket n)) ℓ (𝓝 0) := by
    have H' := hx.sub (tendsto_const_nhds (x := ket n))
    rw [sub_self] at H'
    apply H'.congr'
    filter_upwards [hp] with i hi
    funext k
    change X i k - ket n k = (t i)^(0+1) * diff (t i) 0 (X i) (ket n) k
    simp only [diff,sub_zero,one_mul,Nat.zero_add,pow_one]
    field_simp
  have hs := H hstep 0 hdiff
  rw [add_zero,one_mul] at hs
  apply hs.congr'
  filter_upwards [h,hp] with i hi hi'
  rw [(jacobi hi hi').2, Critical.response, hi.2.2.2, sub_zero, one_mul, ← simple_coeff]
  rfl

def ratio (p r : ℝ) : ℝ := 1+p*r^3

theorem ratio_limit (ht : Tendsto t ℓ (𝓝 0)) (p : ℝ) :
    Tendsto (fun i => ratio p (t i)) ℓ (𝓝 1) := by
  simpa only [zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero, add_zero] using
    ((ht.pow 3).const_mul p).const_add 1

theorem near_limit (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (ht : Tendsto t ℓ (𝓝 0)) (hp : ∀ᶠ i in ℓ, 0 < t i)
    (h₀ : Local n j₀ b₀) (h : ∀ᶠ i in ℓ, Local n (j i) (b i)) {p : ℝ} (hn : p ≠ 0) :
    Tendsto (fun i => (Zero.normalized (j i) (b i) (t i) -
      Zero.normalized (j i) (b i) (ratio p (t i)*t i)) / ((1-ratio p (t i))*t i^2))
      ℓ (𝓝 (2*third n j₀ b₀)) := by
  let q := fun i => ratio p (t i)
  let X := fun i => centered n (j i) (b i) (t i)
  let Y := fun i => centered n (j i) (b i) (q i * t i)
  have hq := ratio_limit ht p
  have hu : Tendsto (fun i => q i * t i) ℓ (𝓝 0) := by simpa using hq.mul ht
  have hp' : ∀ᶠ i in ℓ, 0 < q i * t i := by
    filter_upwards [hq.eventually_const_lt zero_lt_one,hp] with i hi hi'
    exact mul_pos hi hi'
  have hx := centered_limit hj hb ht hp h₀ h
  have hy := centered_limit hj hb hu hp' h₀ h
  have hstep : ∀ᶠ i in ℓ, solves n (invGap n (j i) (b i)) (t i) (X i) ∧
      solves n (invGap n (j i) (b i)) (q i*t i) (Y i) ∧ (1-q i)*t i ≠ 0 := by
    filter_upwards [h,hp,hp'] with i hi hi' hiy
    refine ⟨(jacobi hi hi').1, (jacobi hi hiy).1, ?_⟩
    rw [show 1-q i = -p*t i^3 from by unfold q ratio; ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) (pow_ne_zero _ hi'.ne')) hi'.ne'
  have hdiff : Tendsto (fun i => (t i)^(3+1) • diff (t i) (q i) (X i) (Y i)) ℓ (𝓝 0) := by
    have H := (tendsto_const_nhds (x := -p⁻¹)).smul (hx.sub hy)
    rw [sub_self, smul_zero] at H
    apply H.congr'
    filter_upwards [hp] with i hi
    funext k
    change -p⁻¹ * (X i k - Y i k) = (t i)^(3+1) * diff (t i) (q i) (X i) (Y i) k
    rw [diff,show 1-q i = -p*t i^3 from by unfold q ratio; ring]
    field_simp
  have hs := divided_limit hj hb hx hy hq ht h₀ hstep 3 hdiff
  rw [one_add_one_eq_two] at hs
  apply hs.congr'
  filter_upwards [h,hp,hp'] with i hi hi' hiy
  rw [(jacobi hi hi').2, (jacobi hi hiy).2]

/-- Secant in the normalization of the cubic law. -/
def estimate (J s r q : ℝ) : ℝ :=
  (Critical.response J s -
    (q^2 * Zero.normalized J s (q*r) - Zero.normalized J s r) / (2*(q-1))) / r^2

theorem estimate_split {p : ℝ} (hn : p ≠ 0) (hr : 0 < r) (J s : ℝ) :
    estimate J s r (ratio p r) =
    -(Zero.normalized J s r - Critical.response J s) / r^2 -
    p*r/2 * Zero.normalized J s r -
    (ratio p r)^2/2 * ((Zero.normalized J s r - Zero.normalized J s (ratio p r*r)) /
      ((1-ratio p r)*r^2)) := by
  rw [estimate, show ratio p r - 1 = p*r^3 by unfold ratio; ring,
    show 1 - ratio p r = -p*r^3 by unfold ratio; ring]
  field_simp
  unfold ratio
  ring

theorem estimate_limit (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (ht : Tendsto t ℓ (𝓝 0)) (hp : ∀ᶠ i in ℓ, 0 < t i)
    (h₀ : Local n j₀ b₀) (h : ∀ᶠ i in ℓ, Local n (j i) (b i)) {p : ℝ} (hn : p ≠ 0) :
    Tendsto (fun i => estimate (j i) (b i) (t i) (ratio p (t i))) ℓ
      (𝓝 (-2*third n j₀ b₀)) := by
  have ha := shift_limit hj hb ht hp h₀ h
  have hd := near_limit hj hb ht hp h₀ h hn
  have hq := ratio_limit ht p
  have hx := centered_limit hj hb ht hp h₀ h
  have hw := inv_limit hj hb h₀
  have hc : Tendsto (fun i => Zero.normalized (j i) (b i) (t i)) ℓ
      (𝓝 (field (atomic n (invGap n j₀ b₀)) n)) := by
    apply (field_limit (F_limit hw hx n) n).congr'
    filter_upwards [h,hp] with i hi hi'
    exact (jacobi hi hi').2.symm
  have H := (ha.neg.sub (((ht.const_mul p).div_const 2).mul hc)).sub
    (((hq.pow 2).div_const 2).mul hd)
  rw [show -(third n j₀ b₀) - p * 0 / 2 * field (atomic n (invGap n j₀ b₀)) n -
    1^2 / 2 * (2 * third n j₀ b₀) = -2 * third n j₀ b₀ by ring] at H
  apply H.congr'
  filter_upwards [hp] with i hi
  simp only [neg_div, estimate_split hn hi]

theorem lower_estimate (hJ : 0 < J) (hr : 0 < r) (hq : 1 < q) (s : ℝ) :
    estimate J s r q ≤ (Critical.response J s * r - response J s r) / r^3 := by
  have h := Zero.comparison hJ (family hJ s) hr (zero_lt_one.trans hq)
  have he : response J s r / r ≤
      (q^2 * Zero.normalized J s (q*r) - Zero.normalized J s r) / (2*(q-1)) :=
    (le_div_iff₀ (by linarith)).mpr (by rw [mul_comm]; exact h)
  refine (div_le_div_of_nonneg_right (sub_le_sub_left he (Critical.response J s))
    (sq_nonneg r)).trans_eq ?_
  field_simp

theorem upper_estimate (hJ : 0 < J) (hr : 0 < r) (hq : 0 < q) (hu : q < 1) (s : ℝ) :
    (Critical.response J s * r - response J s r) / r^3 ≤ estimate J s r q := by
  have h := Zero.comparison hJ (family hJ s) hr hq
  have he : (q^2 * Zero.normalized J s (q*r) - Zero.normalized J s r) / (2*(q-1)) ≤
      response J s r / r :=
    (div_le_iff_of_neg (by linarith)).mpr (by rw [mul_comm]; exact h)
  refine le_trans ?_ (div_le_div_of_nonneg_right (sub_le_sub_left he (Critical.response J s))
    (sq_nonneg r))
  exact le_of_eq (by field_simp)

theorem joint (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (ht : Tendsto t ℓ (𝓝 0)) (hp : ∀ᶠ i in ℓ, 0 < t i)
    (h₀ : Local n j₀ b₀) (h : ∀ᶠ i in ℓ, Local n (j i) (b i)) :
    Tendsto (fun i => (Critical.response (j i) (b i) * t i - response (j i) (b i) (t i)) /
      (t i)^3) ℓ (𝓝 (-2*third n j₀ b₀)) := by
  refine (estimate_limit hj hb ht hp h₀ h one_ne_zero).squeeze'
    (estimate_limit hj hb ht hp h₀ h (by norm_num : (-1:ℝ) ≠ 0)) ?_ ?_
  · filter_upwards [hp,h] with i hi hl
    exact lower_estimate hl.1 hi (show 1 < ratio 1 (t i) by
      unfold ratio; linarith only [pow_pos hi 3]) _
  · filter_upwards [hp,h,(ratio_limit ht (-1)).eventually_const_lt zero_lt_one]
      with i hi hl hq
    exact upper_estimate hl.1 hi hq (by unfold ratio; linarith only [pow_pos hi 3]) _

theorem scale_fourth (h : Local n J s) :
    -2 * third n J s = fourth J s / (12*J) := by
  have he : occupation J s = n := h.2.2.2
  have hj := h.1
  rw [third, fourth, he]
  apply (eq_div_iff (by positivity)).mpr
  linear_combination 24 * fourth_energy J s n

theorem local_boundary (hμ : 0 < μ) (hi : Critical.NotInteger μ) :
    Local ⌈μ⌉₊ (Jc μ) μ := by
  obtain ⟨hc,hu,hd⟩ := Critical.boundary_geometry hμ hi
  exact ⟨hc, hd, by linarith, (mott_occupation hc hμ le_rfl).2.1.symm⟩

/-- Reversing the source is the number rotation by π. -/
theorem energy_abs (J s r : ℝ) : L J s |r| = L J s r := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have e (u : State) (t : ℝ) :
      State.linear J s (u.rotate (-1) (by simp)) t = State.linear J s u (-t) := by
    rw [State.linear, State.rotated_field, State.linear]
    simp [State.diagonal,State.rotate]
  unfold L
  congr 1
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_, e u r⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_, by simpa using e u (-r)⟩

theorem energy_zero (hj : 0 ≤ J) (s : ℝ) :
    L J s 0 = Phase.V J s (n₀ J s) := by
  obtain ⟨u,hu⟩ := attain (μ := s) hj 0 le_rfl
  refine le_antisymm ?_ ?_
  · simpa [State.linear,State.diagonal_number] using
      lower (μ := s) hj (State.number (n₀ J s)) 0 le_rfl
  · rw [← hu]
    simpa [State.linear] using diagonal_min J s u

/-- Two-sided joint Peano expansion of the infimum, retaining the quadratic
coefficient at the varying parameters. -/
theorem energy_peano (hj : Tendsto j ℓ (𝓝 j₀)) (hb : Tendsto b ℓ (𝓝 b₀))
    (ht : Tendsto t ℓ (𝓝 0)) (hp : ∀ᶠ i in ℓ, t i ≠ 0)
    (h₀ : Local n j₀ b₀) (h : ∀ᶠ i in ℓ, Local n (j i) (b i)) :
    Tendsto (fun i => (L (j i) (b i) (t i) - L (j i) (b i) 0 -
      j i * (1 - Critical.response (j i) (b i)) * t i ^ 2) / t i ^ 4)
      ℓ (𝓝 (fourth j₀ b₀ / 24)) := by
  have ha : Tendsto (fun i => |t i|) ℓ (𝓝 0) := by simpa using ht.abs
  have H := hj.neg.mul (shift_limit hj hb ha (hp.mono fun _ hi => abs_pos.mpr hi) h₀ h)
  have he := (eq_div_iff (show 12*j₀ ≠ 0 from (mul_pos (by norm_num) h₀.1).ne')).mp
    (scale_fourth h₀)
  rw [show -j₀ * third n j₀ b₀ = fourth j₀ b₀ / 24 by linear_combination he / 24] at H
  apply H.congr'
  filter_upwards [hp,h] with i hi hl
  have hJ := hl.1
  rw [Zero.normalized,Zero.shift,energy_abs,sq_abs,energy_zero hJ.le]
  field_simp
  ring

/-- At fixed nonintegral positive chemical potential, the quadratic term
vanishes on the critical line. -/
theorem energy_boundary (hμ : 0 < μ) (hi : Critical.NotInteger μ) :
    Tendsto (fun r : ℝ => (L (Jc μ) μ r - L (Jc μ) μ 0) / r^4)
      (𝓝[≠] 0) (𝓝 (Critical.fourthAt μ / 24)) := by
  have h₀ := local_boundary hμ hi
  have hu := (Critical.boundary_geometry hμ hi).2.1
  have hχ : Critical.response (Jc μ) μ = 1 := by
    apply sub_eq_zero.mp
    rw [Critical.response,critical_difference h₀.1 hμ (by rw [h₀.2.2.2]; exact hu.le)]
    simp
  simpa only [Critical.fourthAt,hχ,sub_self,mul_zero,zero_mul,sub_zero] using
    energy_peano tendsto_const_nhds tendsto_const_nhds
      (show Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin) h₀ (Eventually.of_forall fun _ => h₀)

/-- The locally uniform cubic law at every noninteger positive lobe boundary. -/
theorem law (hμ : 0 < μ) (hi : Critical.NotInteger μ) :
    Critical.CubicLaw Gutzwiller.response μ (Critical.fourthAt μ) := by
  let ℓ := (𝓝 (Jc μ, μ)) ×ˢ (𝓝[>] (0:ℝ))
  have hj : Tendsto (fun p : (ℝ × ℝ) × ℝ => p.1.1) ℓ (𝓝 (Jc μ)) :=
    (show Tendsto Prod.fst ℓ (𝓝 (Jc μ, μ)) from tendsto_fst).fst_nhds
  have hb : Tendsto (fun p : (ℝ × ℝ) × ℝ => p.1.2) ℓ (𝓝 μ) :=
    (show Tendsto Prod.fst ℓ (𝓝 (Jc μ, μ)) from tendsto_fst).snd_nhds
  have ht : Tendsto Prod.snd ℓ (𝓝[>] (0:ℝ)) := tendsto_snd
  obtain ⟨hl, hp⟩ := tendsto_nhdsWithin_iff.mp ht
  have hd := (Critical.boundary_geometry hμ hi).2.2
  have h₀ := local_boundary hμ hi
  have ht' := h₀.2.2.1
  have h : ∀ᶠ p in ℓ, Local ⌈μ⌉₊ p.1.1 p.1.2 := by
    filter_upwards [Critical.stable_occupation hμ hi hj hb, (hb.sub hj).eventually_const_lt hd,
      (hb.sub hj).eventually_lt_const ht'] with p hs h1 h2
    exact ⟨hs.1,h1,h2,hs.2.2.2⟩
  rw [Critical.CubicLaw, Critical.fourthAt, ← scale_fourth h₀]
  exact joint hj hb hl hp h₀ h

end
end Gutzwiller.Cubic
