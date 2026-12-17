import Theorem1ABCD.LinearProblem.Attainment
import Theorem1ABCD.LinearProblem.Euler
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The bottom of the spectrum of the linearized Hamiltonian

We use the Jacobi matrix on complex ℓ². Its maximal domain is exactly D(N²).
For a real energy below the Rayleigh minimum the shifted matrix is bounded
below. Its range is closed, and testing orthogonality against the number
vectors proves surjectivity. At the minimum Euler's equation supplies an
eigenvector. No spectral assumption on the minimizing branch is needed.
-/

open Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Gutzwiller.Spectral
open Phase Attainment

abbrev H := ℓ²(ℕ, ℂ)

/-- Membership in the operator domain D(N²). -/
def Domain (x : H) := Summable (fun n : ℕ => (n:ℝ)^4 * ‖x n‖^2)

def action (J μ r e : ℝ) (x : H) (n : ℕ) : ℂ :=
  ((V J μ n + J*r^2 - e : ℝ) : ℂ) * x n -
    ((J*r*Real.sqrt (n+1) : ℝ) : ℂ) * x (n+1) -
    ((J*r*Real.sqrt (n:ℝ) : ℝ) : ℂ) * x (n-1)

variable {J μ r e : ℝ} {x y : H}

/-- The maximal graph of h̃(r) − e. -/
def Graph (J μ r e : ℝ) (x y : H) : Prop := ∀ n, action J μ r e x n = y n

theorem squares (x : H) : HasSum (fun n => ‖x n‖^2) (‖x‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x

private theorem two {x : ℕ → ℂ} (h : Summable (fun n => ‖x n‖^2)) : Memℓp x 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

/-- A single estimate used for both regularity steps. -/
private theorem graph_bound (h : Graph J μ r e x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n:ℝ)+1)^2 * ‖x n‖ ≤
      C * ((n+1:ℝ) * (‖x n‖ + ‖x (n+1)‖ + ‖x (n-1)‖) + ‖y n‖) := by
  -- Separate the leading n²/2 from the linear and constant terms.
  let a := J-μ-1/2
  let b := J*r^2-e
  let c := |a| + |b| + |J*r| + 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2*c, by positivity, fun n => ?_⟩
  have h1 := norm_add_le (y n) (((J*r*Real.sqrt (n:ℝ) : ℝ) : ℂ) * x (n-1))
  have hs : |V J μ n + J*r^2 - e| * ‖x n‖ ≤ ‖y n‖ +
      |J*r| * Real.sqrt (n:ℝ) * ‖x (n-1)‖ + |J*r| * Real.sqrt (n+1) * ‖x (n+1)‖ := by
    have H := (norm_add_le (y n + (((J*r*Real.sqrt (n:ℝ) : ℝ) : ℂ) * x (n-1)))
        (((J*r*Real.sqrt (n+1) : ℝ) : ℂ) * x (n+1))).trans (add_le_add_right h1 _)
    conv at H => lhs; rw [← h n, action, sub_add_cancel, sub_add_cancel]
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)] using H
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have ha : ((n:ℝ)+1)^2 ≤ 2*|V J μ n + J*r^2 - e| + 2*c*(n+1) := by
    have hv := le_abs_self (V J μ n + J*r^2 - e)
    have h' : -a ≤ |a| := neg_le_abs _
    unfold c
    change - (J-μ-1/2) ≤ |a| at h'
    unfold V at hv ⊢
    have hb : -(J*r^2-e) ≤ |b| := neg_le_abs _
    nlinarith only [hv, mul_le_mul_of_nonneg_right h' hn, hb, hn,
      abs_nonneg a, abs_nonneg b, abs_nonneg (J*r), mul_nonneg (abs_nonneg b) hn,
      mul_nonneg (abs_nonneg (J*r)) hn]
  have hc1 : 1 ≤ c := by unfold c; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg (J*r)]
  have hc2 : |J*r| ≤ c := by unfold c; linarith [abs_nonneg a, abs_nonneg b]
  have hl : Real.sqrt (n:ℝ) ≤ n+1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hu : Real.sqrt (n+1) ≤ n+1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hy := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (y n))
  have hL := mul_le_mul_of_nonneg_right (mul_le_mul hc2 hl (by positivity) hc.le)
    (norm_nonneg (x (n-1)))
  have hU := mul_le_mul_of_nonneg_right (mul_le_mul hc2 hu (by positivity) hc.le)
    (norm_nonneg (x (n+1)))
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg (x n)),hs,hy,hL,hU]

/-! ## Recovering the operator domain -/

private def Sq (u : ℕ → ℝ) := Summable (fun n => u n ^ 2)

private theorem Sq.add {u v : ℕ → ℝ} (hu : Sq u) (hv : Sq v) :
    Sq (fun n => u n + v n) := by
  apply ((Summable.add hu hv).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  nlinarith only [sq_nonneg (u n - v n)]

private theorem Sq.scale {u : ℕ → ℝ} (hu : Sq u) (c : ℝ) : Sq (fun n => c * u n) :=
  (Summable.mul_left (c^2) hu).congr fun _ => (mul_pow _ _ 2).symm

private theorem Sq.bound {u v : ℕ → ℝ} (hu : Sq u) (hp : ∀ i, 0 ≤ v i)
    (h : ∀ i, v i ≤ u i) : Sq v :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => pow_le_pow_left₀ (hp n) (h n) 2) hu

private theorem Sq.neighbours {u : ℕ → ℝ} (hu : Sq u) :
    Sq (fun n => u n + u (n+1) + u (n-1)) := by
  have hp : Sq (fun n => u (n-1)) := (summable_nat_add_iff 1).mp (by simpa using hu)
  exact (hu.add (v := fun n => u (n+1)) ((summable_nat_add_iff 1).mpr hu)).add hp

/-- Apply the graph estimate first divided by n+1 and then without a
weight. This gains one number moment at each step. -/
theorem Graph.regular (h : Graph J μ r e x y) : Domain x := by
  obtain ⟨C,hC,hb⟩ := graph_bound h
  have hx : Sq (fun n => ‖x n‖) := (squares x).summable
  have hy : Sq (fun n => ‖y n‖) := (squares y).summable
  have h1 : Sq (fun n => ((n:ℝ)+1) * ‖x n‖) := by
    refine ((hx.neighbours.add hy).scale C).bound (fun n => by positivity) ?_
    intro n
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
    linarith only [hb n, mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) n))
      (norm_nonneg (y n))]
  have h2 : Sq (fun n => (n:ℝ)^2 * ‖x n‖) := by
    refine (((h1.neighbours.scale 2).add hy).scale C).bound (fun n => by positivity) ?_
    intro n
    refine le_trans ?_ ((hb n).trans ?_)
    · gcongr; linarith
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine add_le_add ?_ le_rfl
    rw [mul_add, mul_add, mul_add 2, mul_add 2]
    push_cast
    have q : (n:ℝ)+1 ≤ 2*((↑(n-1:ℕ):ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 2*(n-1+1) by omega)
    refine add_le_add (add_le_add ?_ ?_) ?_
    all_goals rw [← mul_assoc]; gcongr <;> linarith
  exact Summable.congr h2 fun n => by ring

private theorem Domain.moment (h : Domain x) :
    Summable (fun n : ℕ => (n:ℝ)^2 * ‖x n‖^2) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h
  intro n
  cases n with
  | zero => simp
  | succ n =>
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 4)

/-- The maximal Jacobi graph uses precisely the domain of the paper. -/
theorem domain_iff : Domain x ↔ ∃ y, Graph J μ r e x y := by
  refine ⟨fun h => ?_, fun ⟨_,hg⟩ => hg.regular⟩
  have hx : Sq (fun n => ‖x n‖) := (squares x).summable
  have h1 : Sq (fun n => (n:ℝ) * ‖x n‖) :=
    Summable.congr h.moment fun n => (mul_pow _ _ 2).symm
  have h2 : Sq (fun n => (n:ℝ)^2 * ‖x n‖) :=
    Summable.congr h fun n => by ring
  have hd : Sq (fun n => |V J μ n + J*r^2-e| * ‖x n‖) := by
    refine (((h2.scale (1/2)).add (h1.scale |J-μ-1/2|)).add
      (hx.scale |J*r^2-e|)).bound (fun n => by positivity) ?_
    intro n
    have H := abs_add_le ((n:ℝ)^2/2 + (J-μ-1/2)*n) (J*r^2-e)
    have H' := abs_add_le ((n:ℝ)^2/2) ((J-μ-1/2)*n)
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^2/2),abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at H'
    rw [show V J μ n + J*r^2-e = (n:ℝ)^2/2 + (J-μ-1/2)*n + (J*r^2-e) by unfold V; ring]
    linarith only [mul_le_mul_of_nonneg_right (H.trans (add_le_add_right H' _)) (norm_nonneg (x n))]
  have ha : Sq (fun n => Real.sqrt (n+1)*‖x (n+1)‖) := by
    refine (Sq.bound (u:=fun n => (n+1:ℝ)*‖x (n+1)‖) ?_ (fun _ => by positivity) ?_)
    · simpa [Sq] using (summable_nat_add_iff 1).mpr h1
    intro n
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have hb : Sq (fun n => Real.sqrt (n:ℝ)*‖x (n-1)‖) := by
    apply (summable_nat_add_iff 1).mp
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    refine (h1.add hx).bound (fun _ => by positivity) ?_
    intro n
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  refine ⟨⟨action J μ r e x,two ?_⟩,fun _ => rfl⟩
  refine ((hd.add (ha.scale |J*r|)).add (hb.scale |J*r|)).bound (fun _ => norm_nonneg _) ?_
  intro n
  unfold action
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc,le_refl]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc,le_refl]

/-! ## The quadratic form and the Rayleigh bound -/

private theorem Domain.pair (h : Domain x) : Summable (Euler.pair x) := by
  have hx := (squares x).summable
  have hm : Summable (fun n : ℕ => (n:ℝ) * ‖x n‖^2) := by
    apply h.moment.of_nonneg_of_le (fun _ => by positivity)
    intro n
    gcongr
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  apply Summable.of_norm_bounded (hx.add ((summable_nat_add_iff 1).mpr hm))
  intro n
  simp only [Euler.pair,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Nat.cast_add,Nat.cast_one]
  have hs := sq_nonneg (‖x n‖ - Real.sqrt (n+1) * ‖x (n+1)‖)
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at hs
  nlinarith only [hs, sq_nonneg ‖x n‖, mul_nonneg (show (0:ℝ) ≤ n+1 by positivity)
    (sq_nonneg ‖x (n+1)‖)]

private theorem Graph.diagonal (h : Graph J μ r e x y) :
    let F := ∑' n, Euler.pair x n
    HasSum (fun n => V J μ n * ‖x n‖^2)
      ((⟪x,y⟫_ℂ).re - (J*r^2-e) * ‖x‖^2 + J*r*(F.re+F.re)) := by
  have ht := h.regular
  let F := ∑' n, Euler.pair x n
  -- Moving the creation term up one occupation gives the same real sum.
  have hp := Complex.hasSum_re ht.pair.hasSum
  have hm : HasSum (fun n => if n = 0 then 0 else (Euler.pair x (n-1)).re) F.re := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [F] using hp
  have hs := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) x y)
  apply ((hs.sub ((squares x).mul_left (J*r^2-e))).add
    ((hp.add hm).mul_left (J*r))).congr_fun
  intro n
  simp only [RCLike.inner_apply, ← h n, action, Euler.pair]
  have hn (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  cases n <;> simp [Complex.mul_re,Complex.mul_im,hn,pow_two] <;> ring

/-- Rayleigh's lower bound, now on the full operator graph. -/
theorem Graph.gap (h : Graph J μ r e x y) (hj : 0 ≤ J) (hr : 0 ≤ r) :
    (L J μ r - e) * ‖x‖ ≤ ‖y‖ := by
  have ht := h.regular
  let F := ∑' n, Euler.pair x n
  let s := (⟪x,y⟫_ℂ).re
  have hray := Euler.rayleigh (fun u => lower (μ:=μ) hj u r hr) (squares x)
    ht.moment h.diagonal ht.pair.hasSum
  have hxy : s ≤ ‖x‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm x y)
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  change 0 ≤ s - (J*r^2-e) * ‖x‖^2 + J*r*(F.re+F.re) +
    (J*r^2 - L J μ r)*‖x‖^2 - 2*J*r*F.re at hray
  linarith only [hray,hxy]

/-! ## Closed range and surjectivity below the minimum -/

private theorem Graph.add {u v : H} (h : Graph J μ r e x y) (k : Graph J μ r e u v) :
    Graph J μ r e (x+u) (y+v) := by
  intro n
  change _ = y n + v n
  rw [← h n, ← k n]
  simp only [action, lp.coeFn_add, Pi.add_apply]
  ring

private theorem Graph.smul (h : Graph J μ r e x y) (a : ℂ) :
    Graph J μ r e (a • x) (a • y) := by
  intro n
  change _ = a * y n
  rw [← h n]
  simp only [action, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem Graph.sub {u v : H} (h : Graph J μ r e x y) (k : Graph J μ r e u v) :
    Graph J μ r e (x-u) (y-v) := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using h.add (k.smul (-1))

private def image (J μ r e : ℝ) : Submodule ℂ H where
  carrier := {y | ∃ x, Graph J μ r e x y}
  zero_mem' := ⟨0,fun n => by simp [action]⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_, hx.add hy⟩
  smul_mem' := by
    rintro a b ⟨x,hx⟩
    exact ⟨_, hx.smul a⟩

private theorem coordinate {u : ℕ → H} {v : H} (h : Tendsto u atTop (𝓝 v)) (n : ℕ) :
    Tendsto (fun i => u i n) atTop (𝓝 (v n)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (u i-v) n) h

/-- The gap estimate makes the inverse continuous on the range. -/
private theorem closed_image (hj : 0 ≤ J) (hr : 0 ≤ r) (he : e < L J μ r) :
    IsClosed (image J μ r e : Set H) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hf
  change ∀ i, ∃ x, Graph J μ r e x (y i) at hy
  choose x hx using hy
  have hc : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq
      ((L J μ r-e)*ε) (mul_pos (sub_pos.mpr he) hε)
    refine ⟨N,fun i hi j hj' => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (((hx i).sub (hx j)).gap hj hr |>.trans_lt
      (by simpa only [dist_eq_norm] using hN i hi j hj')) (sub_pos.mpr he).le
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, fun n => ?_⟩
  have hact : Tendsto (fun i => action J μ r e (x i) n) atTop (𝓝 (action J μ r e u n)) :=
    (((coordinate hu n).const_mul _).sub ((coordinate hu (n+1)).const_mul _)).sub
      ((coordinate hu (n-1)).const_mul _)
  exact tendsto_nhds_unique (hact.congr' (Eventually.of_forall fun i => hx i n)) (coordinate ht n)

private def ket (n : ℕ) : H := lp.single 2 n 1

private def column (J μ r e : ℝ) (n : ℕ) : H :=
  ((V J μ n + J*r^2 - e : ℝ) : ℂ) • ket n -
    ((J*r*Real.sqrt (n+1) : ℝ) : ℂ) • ket (n+1) -
    ((J*r*Real.sqrt (n:ℝ) : ℝ) : ℂ) • ket (n-1)

private theorem basis_graph (n : ℕ) : Graph J μ r e (ket n) (column J μ r e n) := by
  intro m
  simp only [action, column, ket, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
  by_cases h : m = n
  · subst m
    cases n <;> simp
  by_cases h₁ : m = n + 1
  · subst m
    simp [show n + 1 ≠ n - 1 by omega, show n + 1 + 1 ≠ n by omega]
  by_cases h₂ : n = m + 1
  · subst n
    simp [show m - 1 ≠ m + 1 by omega, h₁]
  cases n <;> cases m <;> split_ifs <;> first | omega | simp_all

private theorem Graph.kernel (h : Graph J μ r e x 0)
    (hj : 0 ≤ J) (hr : 0 ≤ r) (he : e < L J μ r) : x = 0 := by
  by_contra hx
  have := (mul_pos (sub_pos.mpr he) (norm_pos_iff.mpr hx)).trans_le (h.gap hj hr)
  simp at this

/-- A vector orthogonal to the range solves the same Jacobi recurrence. -/
private theorem onto (hj : 0 ≤ J) (hr : 0 ≤ r) (he : e < L J μ r) (f : H) :
    ∃ x, Graph J μ r e x f := by
  haveI := (closed_image hj hr he).completeSpace_coe
  change f ∈ image J μ r e
  rw [← (image J μ r e).orthogonal_orthogonal]
  intro w hw
  have h : Graph J μ r e w 0 := by
    intro n
    have hn := hw _ (show column J μ r e n ∈ image J μ r e from ⟨_,basis_graph n⟩)
    simpa [column, ket, inner_sub_left, inner_smul_left, lp.inner_single_left,
      RCLike.inner_apply, action] using hn
  rw [h.kernel hj hr he,inner_zero_left]

/-! ## The spectral characterization -/

/-- A real energy is in the resolvent set when the shifted graph has a
bounded, everywhere-defined inverse. -/
def Resolvent (J μ r e : ℝ) : Prop :=
  ∃ G : H →L[ℂ] H, ∀ x y, Graph J μ r e x y ↔ x = G y

theorem below (hj : 0 ≤ J) (hr : 0 ≤ r) (he : e < L J μ r) :
    Resolvent J μ r e := by
  choose g hg using onto hj hr he
  have uniq {u v z : H} (hu : Graph J μ r e u z) (hv : Graph J μ r e v z) : u = v := by
    have h := hu.sub hv
    rw [sub_self] at h
    exact sub_eq_zero.mp (h.kernel hj hr he)
  let A : H →ₗ[ℂ] H := {
    toFun := g
    map_add' := fun a b => uniq (hg _) ((hg a).add (hg b))
    map_smul' := fun c a => uniq (hg _) ((hg a).smul c) }
  have bound (y : H) : ‖A y‖ ≤ (L J μ r - e)⁻¹ * ‖y‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr he), mul_comm]
    exact (hg y).gap hj hr
  refine ⟨A.mkContinuous _ bound, fun u v => ⟨fun h => uniq h (hg _), ?_⟩⟩
  rintro rfl
  exact hg _

/-- Embed a normalized state into the ambient complex Hilbert space. -/
def vector (u : State) : H := ⟨u.ψ, two u.unit.summable⟩

/-- Linear minimizers are exactly the normalized ground eigenvectors. -/
theorem eigen_iff (hj : 0 ≤ J) (hr : 0 ≤ r) (u : State) :
    State.linear J μ u r = L J μ r ↔ Graph J μ r (L J μ r) (vector u) 0 := by
  constructor
  · intro hu
    have h := Euler.component (fun v => lower hj v r hr) hu
    intro n
    simp only [action, vector, lp.coeFn_zero, Pi.zero_apply]
    rw [h n]
    ring
  intro h
  have hn : ‖vector u‖^2 = 1 := (squares (vector u)).unique u.unit
  have hd := (u.summableDiagonal J μ).hasSum.unique h.diagonal
  change u.diagonal J μ = (⟪vector u, (0:H)⟫_ℂ).re - (J*r^2 - L J μ r) * ‖vector u‖^2 +
    J*r*(u.field.re + u.field.re) at hd
  rw [hn, inner_zero_right, Complex.zero_re] at hd
  rw [State.linear, hd]
  ring

/-- The variational infimum is attained as an eigenvalue and no smaller
real number belongs to the spectrum. -/
theorem bottom (hj : 0 ≤ J) (μ : ℝ) (hr : 0 ≤ r) :
    IsLeast {e | ¬Resolvent J μ r e} (L J μ r) := by
  refine ⟨?_, fun e he => le_of_not_gt fun h => he (below hj hr h)⟩
  rintro ⟨G,hG⟩
  obtain ⟨u,hu⟩ := attain (μ:=μ) hj r hr
  have hv := (eigen_iff hj hr u).mp hu
  have hv0 := (hG _ _).mp hv
  rw [map_zero] at hv0
  have hv1 : ‖vector u‖^2 = 1 := (squares (vector u)).unique u.unit
  simp [hv0] at hv1

theorem ground_eq (hj : 0 ≤ J) (μ : ℝ) (hr : 0 ≤ r) :
    L J μ r = sInf {e | ¬Resolvent J μ r e} := (bottom hj μ hr).csInf_eq.symm

end Gutzwiller.Spectral
end
