import Theorem1ABCD.LinearProblem.Attainment
import Theorem1ABCD.LinearProblem.Euler
import Theorem1ABCD.LinearProblem.Envelope

/-!
# Simple atomic response at zero source

This is the simple case of the lemma "Response at α = 0" in Content/2_Proofs.tex.

* `isolation`, `cost_bound` and `limits` give concentration at the atomic level.
* `row` removes the arbitrary phase of a normalized complex eigenvector.
  `particle_limit` and `hole_limit` compute the two contributions in
  eq:particle-hole, with zero downward contribution at the vacuum.
* `energy_shift` derives the second-order coefficient from three Jacobi rows.
* `simple_limit` recovers the susceptibility by squeezing it between secants,
  using only variational comparisons with the actual linear minimizers.
-/

open Filter Set Topology ComplexConjugate
noncomputable section
namespace Gutzwiller.Zero
open Phase Attainment

variable {J μ r : ℝ} {u : State} {f : ℝ → ℝ} {v : ℝ → State}

def shift (J μ r : ℝ) : ℝ := V J μ (n₀ J μ) + J*r^2 - L J μ r

def normalized (J μ r : ℝ) : ℝ := shift J μ r / (J*r^2)

/-- A positive gap separates the simple atomic minimizer from all other levels. -/
theorem isolation (hd : ¬ Degenerate J μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, k ≠ n₀ J μ → δ ≤ V J μ k - V J μ (n₀ J μ) := by
  let n := n₀ J μ
  have hp : 0 < (n:ℝ) + J - μ := by
    rw [← particle_gap]
    exact sub_pos.mpr (atomic_strict (show n+1 ≠ n by omega) (fun h => hd h.1))
  have hm : 0 < (if n = 0 then 1 else μ - J - (n:ℝ) + 1) := by
    split
    · norm_num
    · rename_i hn
      rw [← hole_gap J μ (show 0 < n by omega)]
      exact sub_pos.mpr (atomic_strict (show n-1 ≠ n by omega) (fun h => hd h.1))
  refine ⟨_,lt_min hp hm,?_⟩
  intro k hk
  change k ≠ n at hk
  rw [atomic_difference]
  change _ ≤ ((k:ℝ)-n)*((k:ℝ)+n-1-2*(μ-J))/2
  rcases hk.lt_or_gt with h|h
  · have hn : n ≠ 0 := by omega
    rw [if_neg hn] at hm
    apply min_le_of_right_le
    rw [if_neg hn]
    have he : (k:ℝ)+1 ≤ n := by exact_mod_cast h
    have hg : 0 ≤ (n:ℝ)-k-1 := by linarith
    linarith [mul_nonneg hg hm.le, mul_nonneg hg (show 0 ≤ (n:ℝ)-k by linarith)]
  · apply min_le_of_left_le
    have he : (n:ℝ)+1 ≤ k := by exact_mod_cast h
    have hg : 0 ≤ (k:ℝ)-n-1 := by linarith
    linarith [mul_nonneg hg hp.le, mul_nonneg hg (show 0 ≤ (k:ℝ)-n by linarith)]

def outside (u : State) (n : ℕ) := 1 - ‖u.ψ n‖^2

theorem outside_nonneg (u : State) (n : ℕ) : 0 ≤ outside u n := by
  have h := u.unit.summable.le_tsum n (fun i _ => sq_nonneg ‖u.ψ i‖)
  rw [u.unit.tsum_eq] at h
  exact sub_nonneg.mpr h

theorem coordinate_bound (u : State) {k n : ℕ} (hk : k ≠ n) :
    ‖u.ψ k‖^2 ≤ outside u n := by
  have h := u.unit.sub (hasSum_ite_eq n (‖u.ψ n‖^2))
  have h' := h.summable.le_tsum k (fun i _ => by
    by_cases hi : i = n <;> simp [hi])
  rw [h.tsum_eq] at h'
  simpa only [if_neg hk,sub_zero] using h'

theorem cost_bound (u : State) {δ : ℝ}
    (hgap : ∀ k : ℕ, k ≠ n₀ J μ → δ ≤ V J μ k - V J μ (n₀ J μ)) :
    δ * outside u (n₀ J μ) ≤ State.diagonal J μ u - V J μ (n₀ J μ) := by
  let n := n₀ J μ
  have h := u.unit.sub (hasSum_ite_eq n (‖u.ψ n‖^2))
  have hd := (u.summableDiagonal J μ).hasSum.sub (u.unit.mul_left (V J μ n))
  rw [mul_one] at hd
  refine hasSum_le ?_ (h.mul_left δ) hd
  intro k
  by_cases hk : k = n
  · subst k
    simp
  · rw [if_neg hk, sub_zero, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (hgap k hk) (sq_nonneg _)

/-- Test the perturbed energy on the atomic ground state. -/
theorem shift_nonneg (hJ : 0 < J) (μ : ℝ) (hr : 0 < r) : 0 ≤ shift J μ r := by
  let n := n₀ J μ
  have hf : (State.number n).field = 0 := by
    unfold State.field
    have hz : (∑' _ : ℕ, (0:ℂ)) = 0 := tsum_zero
    refine Eq.trans ?_ hz
    apply tsum_congr
    intro k
    by_cases hk : k = n
    · subst k
      simp [State.number]
    · simp [State.number,hk]
  have h := lower (μ := μ) hJ.le (State.number n) r hr.le
  rw [State.linear, State.diagonal_number, hf, Complex.zero_re, mul_zero, sub_zero] at h
  exact sub_nonneg.mpr h

/-- No regularity is assumed of the chosen eigenvector, even in its phase. -/
def Branch (J μ : ℝ) (f : ℝ → ℝ) (v : ℝ → State) : Prop :=
  ∀ r, 0 < r → State.linear J μ (v r) r = L J μ r ∧ (v r).field.re = f r

theorem limits (hJ : 0 < J) (hd : ¬ Degenerate J μ)
    (H : Envelope.Family J μ (L J μ) f) (hv : Branch J μ f v) :
    Tendsto (shift J μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => outside (v r) (n₀ J μ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ,hδ,hgap⟩ := isolation hd
  have hboth : ∀ᶠ r in 𝓝[>] (0:ℝ),
      shift J μ r ≤ 2*J*r*f 1 ∧ δ * outside (v r) (n₀ J μ) ≤ 2*J*r*f 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with r hr h1
    change 0 < r at hr
    have hm := H.monotone hJ (mem_Ici.mpr hr.le) (mem_Ici.mpr zero_le_one) (le_of_lt h1)
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*J*r by positivity)
    obtain ⟨he,hf⟩ := hv r hr
    rw [State.linear, hf] at he
    have hg := cost_bound (v r) hgap
    have ho := mul_nonneg hδ.le (outside_nonneg (v r) (n₀ J μ))
    have hn := shift_nonneg hJ μ hr
    unfold shift at hn ⊢
    constructor <;> linarith
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun r => 2*J*r*f 1) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hid.const_mul (2*J)).mul_const (f 1)
  have ht' := ht.div_const δ
  rw [zero_div] at ht'
  constructor
  · apply tendsto_const_nhds.squeeze' ht _ (hboth.mono fun _ h => h.1)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact shift_nonneg hJ μ hr
  · apply tendsto_const_nhds.squeeze' ht' (Eventually.of_forall fun _ => outside_nonneg _ _)
    filter_upwards [hboth] with r h
    rw [le_div_iff₀ hδ, mul_comm]
    exact h.2

/-- Relative coordinates remove the arbitrary phase of a minimizing state. -/
def overlap (u : State) (n k : ℕ) : ℝ := (u.ψ k * conj (u.ψ n)).re

theorem central_limit {n : ℕ}
    (ho : Tendsto (fun r => outside (v r) n) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => overlap (v r) n n) (𝓝[>] 0) (𝓝 1) := by
  have h := ho.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun r => by
    simp [outside, overlap,Complex.mul_conj',← Complex.ofReal_pow]

theorem remote_limit {n k : ℕ}
    (ho : Tendsto (fun r => outside (v r) n) (𝓝[>] 0) (𝓝 0)) (hk : k ≠ n) :
    Tendsto (fun r => overlap (v r) n k) (𝓝[>] 0) (𝓝 0) := by
  have ht := ho.sqrt
  rw [Real.sqrt_zero] at ht
  have hl := ht.neg
  rw [neg_zero] at hl
  have hb (r : ℝ) : |overlap (v r) n k| ≤ √(outside (v r) n) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    have hn := outside_nonneg (v r) n
    unfold outside at hn
    have hu : ‖(v r).ψ n‖ ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans
      (Real.le_sqrt_of_sq_le (coordinate_bound (v r) hk))
  exact hl.squeeze' ht (Eventually.of_forall fun r => (abs_le.mp (hb r)).1)
    (Eventually.of_forall fun r => (abs_le.mp (hb r)).2)

/-- Multiply the Jacobi equation by the conjugate central coefficient. -/
theorem row (hJ : 0 < J) (hv : Branch J μ f v) (hr : 0 < r) (k : ℕ) :
    (V J μ k - V J μ (n₀ J μ) + shift J μ r) * overlap (v r) (n₀ J μ) k =
      J*r * (√(k+1) * overlap (v r) (n₀ J μ) (k+1) +
        √(k:ℝ) * overlap (v r) (n₀ J μ) (k-1)) := by
  have he := Euler.component (fun w => lower hJ.le w r hr.le) (hv r hr).1 k
  have h := congrArg (fun z : ℂ => (z * conj ((v r).ψ (n₀ J μ))).re) he
  simp only [overlap,shift,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero] at h ⊢
  linarith

/-- First-order response in an arbitrary off-ground row k. The right
side sees only the atomic central component in the limit. -/
theorem off_row (hJ : 0 < J) (hd : ¬ Degenerate J μ)
    (H : Envelope.Family J μ (L J μ) f) (hv : Branch J μ f v)
    {k : ℕ} (hk : k ≠ n₀ J μ) :
    Tendsto (fun r => overlap (v r) (n₀ J μ) k / r) (𝓝[>] 0)
      (𝓝 (J * (√(k+1) * (if k+1 = n₀ J μ then 1 else 0) +
            √(k:ℝ) * (if k-1 = n₀ J μ then 1 else 0)) /
        (V J μ k - V J μ (n₀ J μ)))) := by
  obtain ⟨hs,ho⟩ := limits hJ hd H hv
  have ha (m : ℕ) : Tendsto (fun r => overlap (v r) (n₀ J μ) m) (𝓝[>] 0)
      (𝓝 (if m = n₀ J μ then 1 else 0)) := by
    by_cases hm : m = n₀ J μ
    · subst m
      simpa only [if_true] using central_limit ho
    · simpa only [if_neg hm] using remote_limit ho hm
  have ht := (((ha (k+1)).const_mul (√(k+1))).add
    ((ha (k-1)).const_mul (√(k:ℝ)))).const_mul J
  have hg := hs.const_add (V J μ k - V J μ (n₀ J μ))
  rw [add_zero] at hg
  have hp := sub_pos.mpr (atomic_strict hk (fun h => hd h.1))
  apply (ht.div hg hp.ne').congr'
  filter_upwards [self_mem_nhdsWithin, hg.eventually_ne hp.ne'] with r hr hne
  change 0 < r at hr
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hne hr.ne']
  linarith only [row hJ hv hr k]

/-- Particle contribution. -/
theorem particle_limit (hJ : 0 < J) (hd : ¬ Degenerate J μ)
    (H : Envelope.Family J μ (L J μ) f) (hv : Branch J μ f v) :
    Tendsto (fun r => √((n₀ J μ:ℝ)+1) * (overlap (v r) (n₀ J μ) (n₀ J μ+1) / r))
      (𝓝[>] 0) (𝓝 (J * ((n₀ J μ:ℝ)+1) / (V J μ (n₀ J μ+1) - V J μ (n₀ J μ)))) := by
  let n := n₀ J μ
  have h := (off_row hJ hd H hv (show n+1 ≠ n by omega)).const_mul (√((n:ℝ)+1))
  convert h using 2
  simp only [← show n = n₀ J μ from rfl, if_neg (show n+1+1 ≠ n by omega),
    Nat.add_sub_cancel, if_true, mul_zero, zero_add, mul_one, Nat.cast_add, Nat.cast_one]
  rw [← mul_div_assoc, mul_left_comm, ← sq, Real.sq_sqrt (by positivity)]

/-- Hole contribution, identically zero for n₀ = 0. -/
theorem hole_limit (hJ : 0 < J) (hd : ¬ Degenerate J μ)
    (H : Envelope.Family J μ (L J μ) f) (hv : Branch J μ f v) :
    Tendsto (fun r => √(n₀ J μ:ℝ) * (overlap (v r) (n₀ J μ) (n₀ J μ-1) / r))
      (𝓝[>] 0) (𝓝 (if n₀ J μ = 0 then 0 else
        J * (n₀ J μ:ℝ) / (V J μ (n₀ J μ-1) - V J μ (n₀ J μ)))) := by
  by_cases hn : n₀ J μ = 0
  · simp only [hn, Nat.cast_zero, Real.sqrt_zero, zero_mul, if_true]
    exact tendsto_const_nhds
  let n := n₀ J μ
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have h := (off_row hJ hd H hv (show n-1 ≠ n by omega)).const_mul (√(n:ℝ))
  rw [if_neg hn]
  convert h using 2
  simp only [← show n = n₀ J μ from rfl, if_neg (show n-1-1 ≠ n by omega),
    Nat.sub_add_cancel hn', if_true, mul_zero, add_zero, mul_one, Nat.cast_sub hn',
    Nat.cast_one,sub_add_cancel]
  rw [← mul_div_assoc, mul_left_comm, ← sq, Real.sq_sqrt (by positivity)]

/-- The order-two perturbative coefficient follows from the central
Jacobi row and its two neighbors. No Taylor expansion is required. -/
theorem energy_shift (hJ : 0 < J) (hd : ¬ Degenerate J μ)
    (H : Envelope.Family J μ (L J μ) f) (hv : Branch J μ f v) :
    Tendsto (normalized J μ) (𝓝[>] 0) (𝓝 (simpleResponse J μ (n₀ J μ))) := by
  have hc := central_limit (limits hJ hd H hv).2
  have ht := ((particle_limit hJ hd H hv).add (hole_limit hJ hd H hv)).div hc one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hc.eventually_ne one_ne_zero] with r hr hne
  change 0 < r at hr
  have he := row hJ hv hr (n₀ J μ)
  rw [sub_self,zero_add] at he
  simp only [Pi.div_apply, normalized]
  field_simp
  linarith only [he]

/-- At the comparison point qr, use the actual minimizer at r. -/
theorem comparison (hJ : 0 < J) (H : Envelope.Family J μ (L J μ) f)
    (hr : 0 < r) {q : ℝ} (hq : 0 < q) :
    2*(q-1) * (f r / r) ≤ q^2 * normalized J μ (q*r) - normalized J μ r := by
  have h := H.upper hr.le (mul_pos hq hr).le
  unfold normalized shift
  field_simp
  linarith only [h]

/-- Limit of a secant at a fixed dilation q. -/
theorem secant {a : ℝ} (ha : Tendsto (normalized J μ) (𝓝[>] 0) (𝓝 a))
    {q : ℝ} (hq : 0 < q) (hne : q ≠ 1) :
    Tendsto (fun r => (q^2 * normalized J μ (q*r) - normalized J μ r) / (2*(q-1)))
      (𝓝[>] 0) (𝓝 ((q+1) * a / 2)) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun r => q*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using hid.const_mul q
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hq hr
  have hl := (((ha.comp ht).const_mul (q^2)).sub ha).div_const (2*(q-1))
  have eq : (q^2*a-a) / (2*(q-1)) = (q+1)*a / 2 := by
    have := sub_ne_zero.mpr hne
    field_simp
    ring
  rw [eq] at hl
  exact hl

/-- Two-sided secants squeeze the response without differentiating a
little-o remainder or exchanging the limit with an infinite sum. -/
theorem response_of_shift {a : ℝ} (hJ : 0 < J)
    (H : Envelope.Family J μ (L J μ) f)
    (ha : Tendsto (normalized J μ) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => f r / r) (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun q : ℝ => (q+1)*a/2) (𝓝 1) (𝓝 a) := by
    have ht := ((tendsto_id (x := 𝓝 (1:ℝ))).add_const 1).mul_const a
    have hh := ht.div_const 2
    rw [show ((1:ℝ)+1)*a/2 = a by ring] at hh
    exact hh
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hm := ht.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    have hp : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q := mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    obtain ⟨q,hq',hq,hb'⟩ := ((show ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 from self_mem_nhdsWithin).and
      (hp.and (hm.eventually_const_lt hb))).exists
    have hs := secant ha hq hq'.ne
    filter_upwards [self_mem_nhdsWithin,hs.eventually_const_lt hb'] with r hr hh
    exact hh.trans_le ((div_le_iff_of_neg (show 2*(q-1) < 0 by linarith)).mpr
      (by rw [mul_comm]; exact comparison hJ H hr hq))
  · intro b hb
    have hp := ht.mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    obtain ⟨q,hq',hb'⟩ := ((show ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q from self_mem_nhdsWithin).and
      (hp.eventually_lt_const hb)).exists
    have hq : 0 < q := by linarith
    have hs := secant ha hq hq'.ne'
    filter_upwards [self_mem_nhdsWithin,hs.eventually_lt_const hb'] with r hr hh
    exact lt_of_le_of_lt ((le_div_iff₀ (show 0 < 2*(q-1) by linarith)).mpr
      (by rw [mul_comm]; exact comparison hJ H hr hq)) hh

/-- Response at a simple atomic ground state, combining both contributions.
The response may be selected from arbitrary complex minimizing vectors. -/
theorem simple_limit (hJ : 0 < J) (hd : ¬ Degenerate J μ)
    (H : Envelope.Family J μ (L J μ) f) :
    Tendsto (fun r => f r / r) (𝓝[>] (0:ℝ)) (𝓝 (simpleResponse J μ (n₀ J μ))) := by
  have h : ∀ r : ℝ, ∃ u : State, 0 < r →
      State.linear J μ u r = L J μ r ∧ u.field.re = f r := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨u,hu⟩ := H.source r hr.le
      exact ⟨u,fun _ => hu⟩
    · exact ⟨State.number 0, fun h => (hr h).elim⟩
  choose v hv using h
  exact response_of_shift hJ H (energy_shift hJ hd H (v := v) hv)

end Gutzwiller.Zero
