import Theorem1ABCD.Correlation.Beam
import Theorem1ABCD.Correlation.Correlation
import Theorem1ABCD.LinearProblem.Phase

/-!
# Signed rotation of the two occupation modes

For an untwisted Hadamard change of modes, this file proves the source
and pair-transfer formula of eq:ground-rotated-hamiltonian-zero and
constructs Tensor.Rotation. All operator identities on coefficients are
proved for arbitrary real sequences before passing to square-summable pairs.
-/

namespace Gutzwiller.Signed
noncomputable section

open Real Tensor

open Beam (first second symmetric)

/-- The real sum and difference modes, before introducing the signs.
The fields are independent of all Hamiltonian parameters. -/
structure BeamData where
  V : Modes →ₗ[ℝ] Modes
  B : Double →ₗᵢ[ℝ] Double
  B_apply : ∀ u : Double, (B u : Modes) = V u
  vacuum : ∀ u : Modes, V u (0,0) = u (0,0)
  number : ∀ u : Modes, V (total u) = total (V u)
  parity : ∀ (u : Modes) (n m : ℕ), V (fun i => u (i.2,i.1)) (n,m) =
    (-1:ℝ)^m * V u (n,m)
  sum_low : ∀ u : Modes, V (symmetric lower u) = first lower (V u)
  sum_high : ∀ u : Modes, V (symmetric raiseOp u) = first raiseOp (V u)
  diff_low : ∀ u : Modes, V (relative lower u) = second lower (V u)
  diff_high : ∀ u : Modes, V (relative raiseOp u) = second raiseOp (V u)

/-- Multiplication by (-1)^(m(m+1)/2) in the relative occupation m. -/
def phase : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | n+2 => -phase n

theorem phase_sq (m : ℕ) : phase m ^ 2 = 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [phase]
  | one => simp [phase]
  | more m h _ => simpa [phase] using h

theorem phase_succ (m : ℕ) : phase (m+1) = (-1:ℝ)^(m+1) * phase m := by
  induction m with
  | zero => simp [phase]
  | succ m ih =>
    rw [phase, ih, pow_succ (-1 : ℝ) (m+1)]
    have hs : ((-1 : ℝ) ^ (m+1)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      simp
    linear_combination phase m * hs

def sign (u : Modes) (i : ℕ × ℕ) : ℝ := phase i.2 * u i

theorem sign_sq (u : Modes) (i : ℕ × ℕ) : sign u i ^ 2 = u i ^ 2 := by
  rw [sign, mul_pow, phase_sq, one_mul]

theorem sign_twice (u : Modes) : sign (sign u) = u := by
  funext i
  rw [sign, sign, ← mul_assoc, ← sq, phase_sq, one_mul]

def signed (u : Double) : Double :=
  ⟨sign u, mem_two ((summable_sq u).congr fun i => (sign_sq u i).symm)⟩

/-- On the completed Hilbert space the sign convention is an isometry. -/
def signIso : Double →ₗᵢ[ℝ] Double where
  toFun := signed
  map_add' u v := by
    apply lp.ext
    funext i
    change phase i.2 * (u i + v i) = phase i.2 * u i + phase i.2 * v i
    ring
  map_smul' c u := by
    apply lp.ext
    funext i
    change phase i.2 * (c * u i) = c * (phase i.2 * u i)
    ring
  norm_map' u := by
    have e : inner ℝ (signed u) (signed u) = inner ℝ u u := by
      apply (hasSum_dot (signed u) (signed u)).unique
      apply (hasSum_dot u u).congr_fun
      intro i
      exact (sq _).symm.trans ((sign_sq u i).trans (sq _))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
    change ‖signed u‖ = ‖u‖
    nlinarith [norm_nonneg u, norm_nonneg (signed u)]

theorem BeamData.even (b : BeamData) (u : Modes)
    (hu : ∀ n m, u (n,m) = u (m,n)) (n m : ℕ) :
    (-1 : ℝ)^m * b.V u (n,m) = b.V u (n,m) := by
  rw [← b.parity]
  have e : (fun i : ℕ × ℕ => u (i.2,i.1)) = u := funext fun i => hu i.2 i.1
  rw [e]

theorem BeamData.down (b : BeamData) (u : Modes) (hu : ∀ n m, u (n,m) = u (m,n)) :
    Correlation.destroy (sign (b.V u)) = sign (b.V (relative lower u)) := by
  rw [b.diff_low]
  funext i
  obtain ⟨n,m⟩ := i
  change √((m:ℝ)+1) * (phase (m+1) * b.V u (n,m+1)) =
    phase m * (√((m:ℝ)+1) * b.V u (n,m+1))
  rw [phase_succ]
  linear_combination √((m:ℝ)+1) * phase m * b.even u hu n (m+1)

theorem BeamData.up (b : BeamData) (u : Modes) (hu : ∀ n m, u (n,m) = u (m,n)) :
    Correlation.create (sign (b.V u)) = -sign (b.V (relative raiseOp u)) := by
  rw [b.diff_high]
  funext i
  obtain ⟨n,m⟩ := i
  cases m with
  | zero => simp [Correlation.create, sign, second, raiseOp]
  | succ m =>
    change √((m+1:ℕ):ℝ) * (phase m * b.V u (n,m)) =
      -(phase (m+1) * (√((m+1:ℕ):ℝ) * b.V u (n,m)))
    rw [phase_succ, pow_succ]
    linear_combination -√((m+1:ℕ):ℝ) * phase m * b.even u hu n m

/-- The sum and difference of the original occupation numbers. -/
def count (u : Modes) (i : ℕ × ℕ) := ((i.1 : ℝ) + i.2) * u i
def imbalance (u : Modes) (i : ℕ × ℕ) := ((i.1 : ℝ) - i.2) * u i

theorem BeamData.count_map (b : BeamData) (u : Modes) :
    b.V (count u) = count (b.V u) := by
  have e (z : Modes) : count z = total z - z := by
    funext i
    simp only [count, total, Pi.sub_apply]
    ring
  rw [e, e, map_sub, b.number]

private theorem weighted_prev (f : ℕ → ℝ) (n : ℕ) :
    √(n:ℝ) * (√(((n-1 : ℕ):ℝ)+1) * f (n-1+1)) = n * f n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, Nat.cast_succ, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

theorem imbalance_eq (u : Modes) :
    imbalance u = symmetric raiseOp (relative lower u) +
                  relative raiseOp (symmetric lower u) := by
  funext i
  obtain ⟨n,m⟩ := i
  simp only [imbalance, symmetric, relative, first, second, lower, raiseOp, Pi.add_apply]
  have h₁ := weighted_prev (fun k => u (k,m)) n
  have h₂ := weighted_prev (fun k => u (n,k)) m
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf at h₁ h₂ ⊢
  rw [h]
  linear_combination h₂ - h₁

/-- A single exchange between the two real modes. -/
def exchange (u : Modes) (i : ℕ × ℕ) :=
  √(i.1:ℝ) * √((i.2:ℝ)+1) * u (i.1-1,i.2+1) +
  √(i.2:ℝ) * √((i.1:ℝ)+1) * u (i.1+1,i.2-1)

theorem BeamData.imbalance_map (b : BeamData) (u : Modes) :
    b.V (imbalance u) = exchange (b.V u) := by
  rw [imbalance_eq, map_add, b.sum_high, b.diff_high, b.diff_low, b.sum_low]
  funext i
  simp only [Pi.add_apply, first, second, raiseOp, lower, exchange]
  ring

def pair (n m : ℕ) : ℝ := √((n:ℝ)*(n-1:ℝ)*(m+1)*(m+2))

private theorem double_up (n m : ℕ) :
    √(n:ℝ) * √((m:ℝ)+1) * (√((n-1:ℕ):ℝ) * √(((m+1:ℕ):ℝ)+1)) = pair n m := by
  cases n with
  | zero => simp [pair]
  | succ k =>
    simp only [pair, Nat.succ_sub_one, Nat.cast_succ,
      add_sub_cancel_right]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    rw [show (m:ℝ)+1+1=m+2 by ring]
    ring

private theorem up_down (n m : ℕ) (u : Modes) :
    √(n:ℝ) * √((m:ℝ)+1) *
        (√((m+1:ℕ):ℝ) * √(((n-1:ℕ):ℝ)+1) * u (n-1+1,m+1-1)) =
      (n:ℝ) * (m+1:ℝ) * u (n,m) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    ring_nf
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1+(m:ℝ)), Real.sq_sqrt (by positivity : 0 ≤ 1+(k:ℝ))]
    ring

theorem exchange_sq (u : Modes) (n m : ℕ) :
    exchange (exchange u) (n,m) =
      pair n m * u (n-2,m+2) + pair m n * u (n+2,m-2) +
      (2*(n:ℝ)*m + n + m) * u (n,m) := by
  simp only [exchange, mul_add, ← mul_assoc, Nat.sub_sub]
  have h₁ := up_down n m u
  have h₂ := up_down m n (fun i => u (i.2,i.1))
  have p := double_up n m
  have q := double_up m n
  linear_combination h₁ + h₂ + u (n-2,m+2) * p + u (n+2,m-2) * q

/-- The diagonal of the one-site Jacobi operator shifted by E. -/
def siteDiagonal (J μ α E : ℝ) (n : ℕ) := Phase.V J μ n + J*α^2 - E

theorem twoK_eq (J μ α E : ℝ) (u : Modes) :
    twoK (siteDiagonal J μ α E) (J*α) u =
      (1/4:ℝ) • (count (count u) + imbalance (imbalance u)) +
      (J-μ-1/2) • count u + (2*J*α^2-2*E) • u -
      (J*α*√2) • (symmetric lower u + symmetric raiseOp u) := by
  funext i
  simp only [twoK, siteK, siteDiagonal, Phase.V, count, imbalance,
    symmetric, first, second, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h : (√2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h]
  ring

/-- In the real sum and difference modes, pair transfer has positive sign. -/
def unsigned (J μ α E : ℝ) (u : Modes) (i : ℕ × ℕ) :=
  Correlation.diagonal J μ α E i * u i -
    J*α*√2 * (first lower u i + first raiseOp u i) +
    (pair i.1 i.2 * u (i.1-2,i.2+2) + pair i.2 i.1 * u (i.1+2,i.2-2)) / 4

theorem BeamData.hadamard (b : BeamData) (J μ α E : ℝ) (u : Modes) :
    b.V (twoK (siteDiagonal J μ α E) (J*α) u) = unsigned J μ α E (b.V u) := by
  rw [twoK_eq]
  simp only [map_add, map_sub, map_smul, b.imbalance_map, b.count_map,
    b.sum_high, b.sum_low]
  funext i
  obtain ⟨n,m⟩ := i
  simp only [unsigned, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    count, exchange_sq, Correlation.diagonal]
  ring

private theorem flip_left (m n : ℕ) (u : Modes) :
    pair m n * sign u (n+2,m-2) =
      -(phase m * (pair m n * u (n+2,m-2))) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [pair]
  | one => simp [pair]
  | more m _ _ =>
    simp only [sign, Nat.add_sub_cancel, phase]
    ring

private theorem flip_right (n m : ℕ) (u : Modes) :
    pair n m * sign u (n-2,m+2) =
      -(phase m * (pair n m * u (n-2,m+2))) := by
  simp only [sign, phase]
  ring

/-- A relative jump by two reverses the sign. Source terms leave the
relative occupation unchanged. Both boundary rows are included. -/
theorem signed_operator (J μ α E : ℝ) (u : Modes) :
    sign (unsigned J μ α E u) =
      Correlation.K (Correlation.diagonal J μ α E) (J*α) (sign u) := by
  funext i
  obtain ⟨n,m⟩ := i
  have p := flip_left m n u
  have q := flip_right n m u
  simp only [sign, unsigned, Correlation.K, Correlation.transfer, pair, first, lower, raiseOp,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at p q ⊢
  linear_combination p / 4 + q / 4

theorem BeamData.operator (b : BeamData) (J μ α E : ℝ) (u : Modes) :
    sign (b.V (twoK (siteDiagonal J μ α E) (J*α) u)) =
      Correlation.K (Correlation.diagonal J μ α E) (J*α) (sign (b.V u)) := by
  rw [b.hadamard, signed_operator]

/-- The signed transform on the Hilbert space of two-mode coefficients. -/
def BeamData.U (b : BeamData) : Double →ₗᵢ[ℝ] Double := signIso.comp b.B

theorem BeamData.U_apply (b : BeamData) (u : Double) :
    (b.U u : Modes) = sign (b.V u) := by
  change sign (b.B u) = _
  rw [b.B_apply]

/-- The real sum/difference change of basis is the sole input. The
interaction, source, vacuum, number and both ladder intertwiners are
verified in this construction. -/
def BeamData.toRotation (b : BeamData) (J μ α E : ℝ) :
    Tensor.Rotation (siteDiagonal J μ α E) (J*α)
      (Correlation.K (Correlation.diagonal J μ α E) (J*α))
      Correlation.destroy Correlation.create where
  U := b.U
  vacuum u := by
    rw [b.U_apply]
    change phase 0 * b.V u (0,0) = u (0,0)
    rw [phase, one_mul, b.vacuum]
  number u v h := by
    rw [b.U_apply, b.U_apply, ← h, b.number]
    funext i
    simp only [total, sign]
    ring
  operator u v h := by
    rw [b.U_apply, b.U_apply, ← h, b.operator]
  down u v hu h := by
    rw [b.U_apply, b.U_apply, ← h, b.down u hu]
  up u v hu h := by
    rw [lp.coeFn_neg, b.U_apply, b.U_apply, ← h, b.up u hu]

/-- Instantiation by the Hadamard transform on each fixed-number sector. -/
def hadamard : BeamData where
  V := Beam.V
  B := Beam.B
  B_apply := Beam.B_apply
  vacuum := Beam.vacuum
  number := Beam.number
  parity := Beam.parity
  sum_low := Beam.sum_low
  sum_high := Beam.sum_high
  diff_low := Beam.diff_low
  diff_high := Beam.diff_high

/-- Explicit rotation with the signs of the paper, without any spectral
or ground-state hypothesis. -/
def rotation (J μ α E : ℝ) :
    Tensor.Rotation (siteDiagonal J μ α E) (J*α)
      (Correlation.K (Correlation.diagonal J μ α E) (J*α))
      Correlation.destroy Correlation.create :=
  hadamard.toRotation J μ α E

theorem rotation_apply (J μ α E : ℝ) (u : Double) :
    ((rotation J μ α E).U u : Modes) = sign (Beam.V u) :=
  hadamard.U_apply u

/-- The signed transform has a Hilbert-space right inverse as well. -/
theorem rotation_onto (J μ α E : ℝ) :
    Function.Surjective (rotation J μ α E).U := by
  intro u
  refine ⟨Beam.B (signed u), ?_⟩
  apply lp.ext
  rw [rotation_apply, Beam.B_apply, Beam.involution]
  exact sign_twice u

theorem rotation_operator (J μ α E : ℝ) (u : Modes) :
    sign (Beam.V (twoK (siteDiagonal J μ α E) (J*α) u)) =
      Correlation.K (Correlation.diagonal J μ α E) (J*α) (sign (Beam.V u)) :=
  hadamard.operator J μ α E u

end
end Gutzwiller.Signed
