import Theorem1ABCD.LinearProblem.Occupation

/-!
# The Jacobi equation from the one-site variational problem

Equation `eq:EL-ground-state` in the proof of `prop:ground-linear` (b).

* `rayleigh` passes the variational lower bound on normalized states
  to unnormalized sequences. The vanishing sequence is handled separately.
* `weighted` and `perturbed_field` update the infinite sums after a
  complex change of one occupation, including the boundary at occupation zero.
* `variation` gives the exact difference in quadratic forms and
  `stationary` forces the residual to vanish.
* `component` derives the Jacobi recurrence for any normalized minimizer.
  It requires no sign or reality hypothesis on its coefficients.
-/

open ComplexConjugate
noncomputable section
namespace Gutzwiller.Euler
open Phase
variable {J μ p e : ℝ} {u : State}

def pair (ψ : ℕ → ℂ) (k : ℕ) : ℂ :=
  conj (ψ k) * (Real.sqrt (k+1) : ℂ) * ψ (k+1)

/-- The Rayleigh inequality extends to all unnormalized sequences for
which the sums below exist, including the zero vector. -/
theorem rayleigh (hl : ∀ v, State.linear J μ v p ≥ e)
    {ψ : ℕ → ℂ} {N D : ℝ} {F : ℂ}
    (hn : HasSum (fun k => ‖ψ k‖ ^ 2) N)
    (hm : Summable (fun k : ℕ => (k:ℝ)^2 * ‖ψ k‖ ^ 2))
    (hd : HasSum (fun k => V J μ k * ‖ψ k‖ ^ 2) D)
    (hf : HasSum (pair ψ) F) :
    0 ≤ D + (J*p^2-e) * N - 2*J*p*F.re := by
  by_cases hp : 0 < N
  · let c := (√N)⁻¹
    have hc : 0 < c := by unfold c; positivity
    have he : c^2 * N = 1 := by
      unfold c
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    let v : State := {
      ψ := fun k => (c:ℂ) * ψ k
      unit := by
        have hh := hn.mul_left (c^2)
        rw [he] at hh
        simpa only [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow] using hh
      moment := by
        refine (hm.mul_left (c^2)).congr ?_
        intro k
        rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow]
        ring }
    have d : State.diagonal J μ v = c^2 * D := by
      rw [← (hd.mul_left (c^2)).tsum_eq, State.diagonal]
      apply tsum_congr
      intro k
      simp only [v, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow]
      ring
    have f : v.field = ((c^2:ℝ):ℂ) * F := by
      rw [← (hf.mul_left ((c^2:ℝ):ℂ)).tsum_eq, State.field]
      apply tsum_congr
      intro k
      simp only [v, pair, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    have hv := hl v
    rw [State.linear,d,f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hv
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hc)
    linarith [congrArg (fun x : ℝ => (J*p^2-e)*x) he]
  · have hz : ∀ k, ψ k = 0 := by
      intro k
      have hh := hn.summable.le_tsum k (fun i _ => sq_nonneg ‖ψ i‖)
      rw [hn.tsum_eq] at hh
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ k)])
    have hzN : N = 0 := by simpa [hz] using hn.tsum_eq.symm
    have hzD : D = 0 := by simpa [hz] using hd.tsum_eq.symm
    have hzF : F = 0 := by simpa [pair,hz] using hf.tsum_eq.symm
    simp [hzN,hzD,hzF]

/-- A perturbation in just the n-th occupation. -/
def bump (u : State) (n : ℕ) (z : ℂ) (k : ℕ) : ℂ :=
  if k = n then u.ψ k + z else u.ψ k

def increment (u : State) (n : ℕ) (z : ℂ) : ℝ :=
  ‖u.ψ n + z‖ ^ 2 - ‖u.ψ n‖ ^ 2

/-- Only one summand changes in any diagonal quadratic form. -/
theorem weighted (n : ℕ) (z : ℂ) (a : ℕ → ℝ) {S : ℝ}
    (h : HasSum (fun k => a k * ‖u.ψ k‖ ^ 2) S) :
    HasSum (fun k => a k * ‖bump u n z k‖ ^ 2) (S + a n * increment u n z) := by
  refine (h.add (hasSum_ite_eq n (a n * increment u n z))).congr_fun ?_
  intro k
  by_cases hk : k = n
  · subst k
    simp only [bump, if_true, increment]
    ring
  · simp [bump,hk]

def upper (u : State) (n : ℕ) (z : ℂ) : ℂ :=
  conj z * (Real.sqrt (n+1) : ℂ) * u.ψ (n+1)

def lower (u : State) (n : ℕ) (z : ℂ) : ℂ :=
  conj (u.ψ (n-1)) * (Real.sqrt (n:ℝ) : ℂ) * z

/-- The two neighboring bonds in the expectation of the annihilator.
The lower bond carries weight zero at n = 0. -/
theorem perturbed_field (u : State) (n : ℕ) (z : ℂ) :
    HasSum (pair (bump u n z)) (u.field + upper u n z + lower u n z) := by
  have hf : HasSum (pair u.ψ) u.field := u.summableField.hasSum
  refine ((hf.add (hasSum_ite_eq n (upper u n z))).add
    (hasSum_ite_eq (n-1) (lower u n z))).congr_fun ?_
  intro k
  cases n with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simp [pair,bump,upper,lower]
      ring
    · simp [pair,bump,hk]
  | succ m =>
    by_cases hk : k = m+1
    · subst k
      simp [pair,bump,upper]
      ring
    by_cases hk' : k = m
    · subst k
      simp [pair,bump,lower]
      ring
    · simp [pair,bump,hk,hk']

/-- The component of (h(p) − e)u. -/
def residual (J μ p e : ℝ) (u : State) (n : ℕ) : ℂ :=
  ((V J μ n + J * p^2 - e : ℝ) : ℂ) * u.ψ n -
    ((J * p * √(n:ℝ) : ℝ) : ℂ) * u.ψ (n - 1) -
    ((J * p * √(n+1) : ℝ) : ℂ) * u.ψ (n + 1)

/-- The normalization correction cancels the original energy and gives
a real quadratic inequality in the complex test coefficient. -/
theorem variation (hl : ∀ v, State.linear J μ v p ≥ e)
    (hu : State.linear J μ u p = e) (n : ℕ) (z : ℂ) :
    0 ≤ (V J μ n + J*p^2 - e) * ‖z‖^2 + 2 * (conj z * residual J μ p e u n).re := by
  have hn : HasSum (fun k => ‖bump u n z k‖ ^ 2) (1 + increment u n z) := by
    simpa only [one_mul] using weighted (u := u) n z (fun _ => 1)
      (S := 1) (by simpa only [one_mul] using u.unit)
  have hm := (weighted (u := u) n z (fun k => (k:ℝ)^2) u.moment.hasSum).summable
  have hd := weighted (u := u) n z (V J μ) (u.summableDiagonal J μ).hasSum
  have h := rayleigh hl hn hm hd (perturbed_field u n z)
  unfold State.linear State.diagonal at hu
  simp only [increment,upper,lower,residual,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] at h hu ⊢
  linarith

/-- A nonzero residual gives a strictly decreasing perturbation. -/
theorem stationary (a : ℝ) (w : ℂ)
    (h : ∀ z : ℂ, 0 ≤ a * ‖z‖^2 + 2 * (conj z * w).re) : w = 0 := by
  by_contra hw
  let t := (|a| + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hta : t * a < 1 := by
    apply (inv_mul_lt_iff₀ (show 0 < |a| + 1 by positivity)).mpr
    linarith [le_abs_self a]
  have htest := h (-(t:ℂ) * w)
  rw [norm_mul, norm_neg, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
      map_mul, map_neg, Complex.conj_ofReal, mul_assoc,Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      Complex.ofReal_re] at htest
  have hn := mul_neg_of_neg_of_pos (show t*a - 2 < 0 by linarith)
    (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hw)))
  linarith

/-- Equation eq:EL-ground-state in the full complex occupation basis,
derived solely from the normalized variational inequalities. -/
theorem component (hl : ∀ v, State.linear J μ v p ≥ e)
    (hu : State.linear J μ u p = e) : State.Jacobi J μ p e u := by
  intro n
  exact (sub_eq_zero.mp (stationary _ _ (variation hl hu n))).symm

end Gutzwiller.Euler
