import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter Topology

/-!
## A scalar response on the positive half-line

The fixed point criterion in the ground-state paper. No value at zero is used.
The threshold can be tested using a finite or infinite limit of the susceptibility.
-/

namespace Gutzwiller

structure Response (f : ℝ → ℝ) : Prop where
  pos : ∀ x : ℝ, 0 < x → 0 < f x
  cont : ContinuousOn f (Ioi 0)
  mono : MonotoneOn f (Ioi 0)
  ratio : StrictAntiOn (fun x => f x / x) (Ioi 0)
  below : ∃ b : ℝ, 0 < b ∧ f b < b

def PositiveFixed (f : ℝ → ℝ) (p : ℝ) : Prop := 0 < p ∧ f p = p

/-- This formulation also covers susceptibility tending to positive infinity. -/
def AboveOne (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), c ≤ f x / x

variable {f : ℝ → ℝ} {p x : ℝ}

theorem finite_threshold {χ : ℝ}
    (h : Tendsto (fun x => f x / x) (𝓝[>] (0:ℝ)) (𝓝 χ)) :
    AboveOne f ↔ 1 < χ := by
  constructor
  · rintro ⟨c, hc, he⟩
    exact hc.trans_le (ge_of_tendsto h he)
  · intro hχ
    obtain ⟨c, hc, h'⟩ := exists_between hχ
    exact ⟨c, hc, (h.eventually (lt_mem_nhds h')).mono (fun _ hx => le_of_lt hx)⟩

theorem infinite_threshold
    (h : Tendsto (fun x => f x / x) (𝓝[>] (0:ℝ)) atTop) : AboveOne f :=
  ⟨2, by norm_num, h.eventually (eventually_ge_atTop 2)⟩

theorem Response.unique (h : Response f) {q : ℝ}
    (hp : PositiveFixed f p) (hq : PositiveFixed f q) : p = q := by
  apply h.ratio.injOn hp.1 hq.1
  change f p / p = f q / q
  rw [hp.2, hq.2, div_self hp.1.ne', div_self hq.1.ne']

theorem Response.rise (h : Response f) (hp : PositiveFixed f p)
    (hx : 0 < x) (hxp : x < p) : x < f x ∧ f x ≤ p := by
  have hr : f p / p < f x / x := h.ratio hx hp.1 hxp
  rw [hp.2, div_self hp.1.ne', one_lt_div hx] at hr
  exact ⟨hr, (h.mono hx hp.1 hxp.le).trans_eq hp.2⟩

theorem Response.fall (h : Response f) (hp : PositiveFixed f p)
    (hpx : p < x) : p ≤ f x ∧ f x < x := by
  have hx := hp.1.trans hpx
  have hr : f x / x < f p / p := h.ratio hp.1 hx hpx
  rw [hp.2, div_self hp.1.ne', div_lt_one hx] at hr
  exact ⟨hp.2.symm.trans_le (h.mono hp.1 hx hpx.le), hr⟩

theorem Response.crossing (h : Response f) (hx : 0 < x) (hr : x < f x) :
    ∃ p, PositiveFixed f p := by
  obtain ⟨b, hb, hfb⟩ := h.below
  have hxb : x ≤ b := by
    by_contra! hbx
    have r : f x / x < f b / b := h.ratio hb hx hbx
    exact (not_lt.mpr ((one_lt_div hx).mpr hr).le)
      (r.trans ((div_lt_one hb).mpr hfb))
  have sub : Icc x b ⊆ Ioi (0 : ℝ) := fun _ hy => hx.trans_le hy.1
  have hc : ContinuousOn (fun t => f t - t) (Icc x b) :=
    (h.cont.mono sub).sub continuousOn_id
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' hxb hc
    (show (0:ℝ) ∈ Icc (f b - b) (f x - x) from
      ⟨sub_nonpos.mpr hfb.le, sub_nonneg.mpr hr.le⟩)
  exact ⟨p, sub hp, sub_eq_zero.mp he⟩

theorem Response.criterion (h : Response f) :
    (∃! p, PositiveFixed f p) ↔ AboveOne f := by
  constructor
  · rintro ⟨q, hq, -⟩
    obtain ⟨a, ha, haq⟩ := exists_between hq.1
    refine ⟨f a / a, (one_lt_div ha).mpr (h.rise hq ha haq).1, ?_⟩
    exact (nhdsGT_basis (0:ℝ)).eventually_iff.mpr
      ⟨a, ha, fun _ hx => (h.ratio hx.1 ha hx.2).le⟩
  · rintro ⟨c, hc, he⟩
    obtain ⟨x, hx, hr⟩ := (eventually_mem_nhdsWithin.and he).exists
    obtain ⟨q,hq⟩ := h.crossing hx ((one_lt_div hx).mp (hc.trans_le hr))
    exact ⟨q,hq,fun _ hy => h.unique hy hq⟩

theorem Response.below_all (h : Response f) (no : ¬ AboveOne f) (hx : 0 < x) :
    f x < x := by
  have absent : ¬ ∃ p, PositiveFixed f p := by
    rintro ⟨q,hq⟩
    exact no (h.criterion.mp ⟨q,hq,fun _ hy => h.unique hy hq⟩)
  rcases lt_trichotomy (f x) x with hlt | heq | hgt
  · exact hlt
  · exact (absent ⟨x,hx,heq⟩).elim
  · exact (absent (h.crossing hx hgt)).elim

variable {u : ℕ → ℝ}

theorem Response.limit_fixed (h : Response f) (step : ∀ i, u (i+1) = f (u i))
    {l : ℝ} (hl : 0 < l) (hu : Tendsto u atTop (𝓝 l)) : PositiveFixed f l := by
  have hc := (h.cont.continuousAt (Ioi_mem_nhds hl)).tendsto.comp hu
  have ht : Tendsto (fun n => f (u n)) atTop (𝓝 l) := by
    simpa only [Function.comp_def, step] using hu.comp (tendsto_add_atTop_nat 1)
  exact ⟨hl, tendsto_nhds_unique hc ht⟩

/-- Start strictly above zero. The sequence may land on the fixed point in finite time. -/
theorem Response.iterations (h : Response f) (h0 : 0 < u 0)
    (step : ∀ i, u (i+1) = f (u i)) :
    ∃ p, (PositiveFixed f p ∨ (p = 0 ∧ ¬ AboveOne f)) ∧
      (Monotone u ∨ Antitone u) ∧ Tendsto u atTop (𝓝 p) := by
  have pos : ∀ n, 0 < u n := by
    intro n
    induction n with
    | zero => exact h0
    | succ i ih => rw [step]; exact h.pos _ ih
  by_cases ha : AboveOne f
  · obtain ⟨q,hq,-⟩ := h.criterion.mpr ha
    refine ⟨q, Or.inl hq, ?_⟩
    rcases le_total (u 0) q with hle | hge
    · have bound : ∀ n, u n ≤ q := by
        intro n
        induction n with
        | zero => exact hle
        | succ i ih => rw [step]; exact (h.mono (pos i) hq.1 ih).trans_eq hq.2
      have inc : Monotone u := by
        apply monotone_nat_of_le_succ
        intro n
        rw [step]
        rcases (bound n).eq_or_lt with he | hl
        · rw [he,hq.2]
        · exact (h.rise hq (pos n) hl).1.le
      have hu := tendsto_atTop_ciSup inc
        (show BddAbove (range u) from ⟨q, by rintro _ ⟨n,rfl⟩; exact bound n⟩)
      have hl := h0.trans_le (ge_of_tendsto hu (Eventually.of_forall fun i => inc (Nat.zero_le i)))
      exact ⟨Or.inl inc, (h.unique (h.limit_fixed step hl hu) hq) ▸ hu⟩
    · have bound : ∀ n, q ≤ u n := by
        intro n
        induction n with
        | zero => exact hge
        | succ i ih => rw [step]; exact hq.2.symm.trans_le (h.mono hq.1 (pos i) ih)
      have dec : Antitone u := by
        apply antitone_nat_of_succ_le
        intro n
        rw [step]
        rcases (bound n).eq_or_lt with he | hl
        · rw [← he,hq.2]
        · exact (h.fall hq hl).2.le
      have hu := tendsto_atTop_ciInf dec
        (show BddBelow (range u) from ⟨q, by rintro _ ⟨n,rfl⟩; exact bound n⟩)
      have hl := hq.1.trans_le (ge_of_tendsto hu (Eventually.of_forall bound))
      exact ⟨Or.inr dec, (h.unique (h.limit_fixed step hl hu) hq) ▸ hu⟩
  · have dec := antitone_nat_of_succ_le (f := u) fun n => by
      rw [step]; exact (h.below_all ha (pos n)).le
    have hu := tendsto_atTop_ciInf dec
      (show BddBelow (range u) from ⟨0, by rintro _ ⟨n,rfl⟩; exact (pos n).le⟩)
    have hl := ge_of_tendsto hu (Eventually.of_forall fun i => (pos i).le)
    have he : (⨅ i, u i) = 0 := by
      rcases hl.eq_or_lt with he | hp
      · exact he.symm
      · exact ((h.below_all ha hp).ne (h.limit_fixed step hp hu).2).elim
    exact ⟨0,Or.inr ⟨rfl,ha⟩,Or.inr dec,he ▸ hu⟩

/-- The selected scalar is zero precisely in the absence of a positive fixed point. -/
def Selected (f : ℝ → ℝ) (p : ℝ) : Prop :=
  PositiveFixed f p ∨ (p = 0 ∧ ¬ AboveOne f)

theorem Response.select (h : Response f) : ∃! q, Selected f q := by
  by_cases ha : AboveOne f
  · obtain ⟨q,hq,-⟩ := h.criterion.mpr ha
    refine ⟨q, Or.inl hq, ?_⟩
    rintro y (hy | ⟨-,hn⟩)
    · exact h.unique hy hq
    · exact (hn ha).elim
  · refine ⟨0,Or.inr ⟨rfl,ha⟩,?_⟩
    rintro y (hy | ⟨hy,-⟩)
    · exact ((h.below_all ha hy.1).ne hy.2).elim
    · exact hy

theorem Selected.nonneg (s : Selected f p) : 0 ≤ p := by
  rcases s with s | ⟨rfl,-⟩
  · exact s.1.le
  · exact le_rfl

theorem Response.selected_pos (h : Response f) (s : Selected f p) :
    0 < p ↔ AboveOne f := by
  rcases s with s | ⟨rfl,hn⟩
  · exact iff_of_true s.1 (h.criterion.mp ⟨p,s,fun _ hy => h.unique hy s⟩)
  · exact iff_of_false (lt_irrefl _) hn

/-- Hellmann–Feynman turns the scalar criterion into a global minimum,
including the borderline case of unit susceptibility. -/
theorem Response.strict_minimum (h : Response f) (s : Selected f p)
    {E : ℝ → ℝ} {J : ℝ} (hJ : 0 < J) (hc : ContinuousOn E (Ici 0))
    (hf : ∀ t : ℝ, 0 < t → HasDerivAt E (2 * J * (t - f t)) t)
    (hx : 0 ≤ x) (hne : x ≠ p) : E p < E x := by
  have hp := s.nonneg
  rcases lt_or_gt_of_ne hne with hx' | hx'
  · have hdec : StrictAntiOn E (Icc 0 p) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 p) (hc.mono fun _ hy => hy.1)
      rw [interior_Icc]
      intro t ht
      rw [(hf t ht.1).deriv]
      have hpos : PositiveFixed f p := s.resolve_right fun he =>
        (ht.1.trans ht.2).ne he.1.symm
      exact mul_neg_of_pos_of_neg (by positivity)
        (sub_neg.mpr (h.rise hpos ht.1 ht.2).1)
    exact hdec ⟨hx,hx'.le⟩ ⟨hp,le_rfl⟩ hx'
  · have hinc : StrictMonoOn E (Ici p) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici p) (hc.mono fun _ hy => hp.trans hy)
      rw [interior_Ici]
      intro t ht
      have ht0 := hp.trans_lt ht
      rw [(hf t ht0).deriv]
      apply mul_pos (by positivity)
      apply sub_pos.mpr
      rcases s with hq | ⟨-,hn⟩
      · exact (h.fall hq ht).2
      · exact h.below_all hn ht0
    exact hinc (le_refl p) hx'.le hx'

/-- The variational step works on any space of normalized states. For
the paper, A is the absolute amplitude, L is the shifted linear ground
energy and B is expectation of the aligned Hamiltonian. -/
structure Reduction (S : Type) (E A : S → ℝ) (L : ℝ → ℝ) (B : S → ℝ → ℝ) (J : ℝ) : Prop where
  radius : ∀ v, 0 ≤ A v
  square : ∀ v r, 0 ≤ r → B v r = E v + J * (A v - r)^2
  lower : ∀ v r, 0 ≤ r → L r ≤ B v r
  attain : ∀ r, 0 ≤ r → ∃ v, B v r = L r

theorem Response.ground {S : Type} {E A : S → ℝ} {L : ℝ → ℝ} {B : S → ℝ → ℝ}
    {J : ℝ} (h : Response f) (s : Selected f p)
    (hJ : 0 < J) (hc : ContinuousOn L (Ici 0))
    (hf : ∀ t : ℝ, 0 < t → HasDerivAt L (2 * J * (t - f t)) t)
    (R : Reduction S E A L B J) :
    (∃ v, E v = L p) ∧ (∀ v, L p ≤ E v) ∧
    ∀ v, (∀ w, E v ≤ E w) ↔ A v = p ∧ B v p = L p := by
  have diag (v : S) : L (A v) ≤ E v := by
    simpa [R.square v (A v) (R.radius v)] using R.lower v (A v) (R.radius v)
  have bound (v : S) : L p ≤ E v := by
    by_cases he : A v = p
    · rw [← he]; exact diag v
    exact (h.strict_minimum s hJ hc hf (R.radius v) he).le.trans (diag v)
  obtain ⟨u,hu⟩ := R.attain p s.nonneg
  have hu' : E u = L p := by
    apply le_antisymm _ (bound u)
    rw [← hu,R.square _ _ s.nonneg]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨⟨u,hu'⟩,bound,fun v => ⟨?_,?_⟩⟩
  · intro hm
    have hv := (hm u).trans_eq hu'
    have hA : A v = p := by
      by_contra hn
      exact (h.strict_minimum s hJ hc hf (R.radius v) hn).not_ge ((diag v).trans hv)
    exact ⟨hA,by rw [R.square _ _ s.nonneg,hA]; simpa using le_antisymm hv (bound v)⟩
  · rintro ⟨hA,hv⟩ w
    rw [R.square _ _ s.nonneg,hA] at hv
    have he : E v = L p := by simpa using hv
    exact he.trans_le (bound w)

end Gutzwiller
