import Theorem1E.SignedBranch
import Theorem1E.Crossing
import Theorem1E.SmoothRoot
import Theorem1E.Peano

/-!
# The ordinary fourth derivative of the variational energy

Divide the off-centre Jacobi rows by the gaps before differentiating.
The resulting equation is polynomial on real ℓ², and at zero source
its derivative in the sequence variable is the identity.
-/

noncomputable section
namespace Gutzwiller.SmoothEnergy
open Filter Topology Asymptotics LinearData Quartic Phase Attainment Cubic Regularity Correlation
variable {n : ℕ} {J s r : ℝ}

/-- Multiplication by the reduced gap inverse times the number weight. -/
theorem inverse_bound (h : Local n J s) (k : ℕ) :
    |invGap n J s k * ((k:ℝ)+1)| ≤ J * ((n:ℝ)+2) / bound n J s := by
  have hb := bound_pos h
  have hj := h.1
  by_cases hk : k = n
  · subst k
    rw [inv_center, zero_mul, abs_zero]
    positivity
  have hgap : bound n J s ≤ gap J s n k := lower_gap h hk
  have hg := lt_of_lt_of_le hb hgap
  rw [invGap, weight_eq, abs_of_pos (by positivity)]
  have hlarge : ((k:ℝ) + 1) * bound n J s ≤ ((n:ℝ) + 2) * gap J s n k := by
    rcases lt_or_gt_of_ne hk with hl|hu
    · have hkn : (k:ℝ) < n := by exact_mod_cast hl
      exact mul_le_mul (by linarith) hgap hb.le (by positivity)
    have hkn : (n:ℝ)+1 ≤ k := by exact_mod_cast hu
    have hu' : bound n J s ≤ ((k:ℝ)+n-1-2*(s-J))/2 := by
      exact min_le_of_left_le (by linarith)
    have hf : ((k:ℝ)-n) * bound n J s ≤ gap J s n k := by
      change _ ≤ Phase.V J s k - Phase.V J s n
      rw [atomic_difference, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hu' (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (show 0 ≤ (n:ℝ)+2 by positivity))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hb.le
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity)
      (show 0 ≤ (k:ℝ)-n-1 by linarith)]
  field_simp
  linarith only [hlarge]

def multiplier (h : Local n J s) : H →L[ℝ] H :=
  let c := J * ((n:ℝ)+2) / bound n J s
  c • contract 0 (fun k => invGap n J s k * ((k:ℝ)+1) / c) (by
    intro k
    have hc : 0 < c := by have := h.1; have := bound_pos h; unfold c; positivity
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
    exact inverse_bound h k)

theorem multiplier_apply (h : Local n J s) (u : H) (k : ℕ) :
    multiplier h u k = invGap n J s k * ((k:ℝ)+1) * u k := by
  let c := J * ((n:ℝ)+2) / bound n J s
  have hc : 0 < c := by have := h.1; have := bound_pos h; unfold c; positivity
  change c * (invGap n J s k * ((k:ℝ)+1) / c * u k) = _
  field_simp

def evalRow (k : ℕ) : H →L[ℝ] ℝ :=
  let e : H →ₗ[ℝ] ℝ :=
    { toFun := fun u => u k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.mkContinuous 1 (by
    intro u
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) u k)

def traceRow (k : ℕ) : H →L[ℝ] ℝ :=
  Real.sqrt (k+1) • evalRow (k+1) + Real.sqrt k • evalRow (k-1)

theorem trace_apply (k : ℕ) (u : H) : traceRow k u = field u k := rfl

theorem ladder (u : H) (k : ℕ) :
    (lo u + hi u) k = field u k / ((k:ℝ)+1) := by
  change √(k+1) / ((k:ℝ)+1) * u (k+1) +
    √(k:ℝ) / ((k:ℝ)+1) * (if k = 0 then 0 else u (k-1)) = _
  by_cases hk : k = 0
  · simp [hk, field]
  rw [if_neg hk, field]
  ring

def mapF (h : Local n J s) (u : H) : H :=
  multiplier h (lo u + hi u - traceRow n u • unweight u)

theorem mapF_apply (h : Local n J s) (u : H) (k : ℕ) :
    mapF h u k = F n (invGap n J s) u k := by
  rw [mapF, multiplier_apply, lp.coeFn_sub, Pi.sub_apply, ladder, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, unweight_apply, trace_apply, F]
  field_simp

theorem reg (h : Local n J s) : ContDiff ℝ 4 (mapF h) := by
  exact (multiplier h).contDiff.comp ((lo.contDiff.add hi.contDiff).sub
    ((traceRow n).contDiff.smul unweight.contDiff))

/-- Removing the constant F(v(0)) from the nonlinear term puts the
derivative of the residual in the form of the second projection. -/
theorem branch_regular {v : ℝ → H} {f : H → H}
    (hv : ContinuousAt v 0) (hf : ContDiff ℝ 4 f)
    (he : ∀ t : ℝ, v t = v 0 + t • f (v t)) :
    ContDiffAt ℝ 4 v 0 := by
  let u := fun t => v t - v 0
  let d : ℝ × H → H := fun p => f (p.2 + v 0) - f (v 0)
  let F : ℝ × H → H := fun p => p.2 - p.1 • d p
  have hd : ContDiff ℝ 4 d :=
    (hf.comp (contDiff_snd.add contDiff_const)).sub contDiff_const
  have hF : ContDiff ℝ 4 F := contDiff_snd.sub (contDiff_fst.smul hd)
  have he' : HasFDerivAt F (ContinuousLinearMap.snd ℝ ℝ H) (0,0) := by
    have dd := (hd.differentiable (by norm_num) (0,0)).hasFDerivAt
    have dq : HasFDerivAt (@Prod.fst ℝ H) (ContinuousLinearMap.fst ℝ ℝ H) (0,0) :=
      hasFDerivAt_fst
    have dz : d (0,0) = 0 := by simp [d]
    have dd' := dq.smul dd
    have dz' : HasFDerivAt (fun p : ℝ × H => p.1 • d p) (0 : (ℝ × H) →L[ℝ] H) (0,0) := by
      have hm : (ContinuousLinearMap.fst ℝ ℝ H).smulRight (0 : H) = 0 := by
        apply ContinuousLinearMap.ext
        intro p
        change p.1 • (0 : H) = 0
        exact smul_zero _
      simpa [dz, hm] using dd'
    simpa only [sub_zero] using hasFDerivAt_snd.sub dz'
  have hu : ContDiffAt ℝ 4 u 0 := by
    refine SmoothRoot.smooth (hv.sub continuousAt_const) (sub_self _) hF he'
      (fun r : ℝ => r • f (v 0)) (contDiff_id.smul contDiff_const) ?_
    apply Eventually.of_forall
    intro t
    change (v t - v 0) - t • (f (v t - v 0 + v 0) - f (v 0)) = _
    rw [sub_add_cancel, smul_sub, sub_eq_iff_eq_add.mpr
      (show v t = t • f (v t) + v 0 by rw [add_comm]; exact he t)]
    simp
  simpa only [u, sub_add_cancel] using hu.add (contDiffAt_const (c := v 0))

/-- The gap at the atomic occupation makes the ground energy C⁴ in the
signed real source. The solution is the variational branch on both sides. -/
theorem regular (h : Local n J s) : ContDiffAt ℝ 4 (L J s) 0 := by
  let v := SignedBranch.vector n J s
  have he (r : ℝ) : v r = v 0 + r • mapF h (v r) := by
    apply lp.ext
    funext k
    change v r k = v 0 k + r * mapF h (v r) k
    rw [mapF_apply, show v 0 k = ket n k from congrFun (SignedBranch.at_zero n J s) k]
    exact (SignedBranch.equation h r).1 k
  have hv := branch_regular (SignedBranch.continuous_zero h) (reg h) he
  have hrow : ContDiffAt ℝ 4 (fun r => traceRow n (v r)) 0 :=
    (traceRow n).contDiff.contDiffAt.comp 0 hv
  have hL : L J s = fun r => Phase.V J s n + J*r^2 - J*r*traceRow n (v r) :=
    funext fun r => (SignedBranch.equation h r).2
  rw [hL]
  exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub
    ((contDiffAt_const.mul contDiffAt_id).mul hrow)

variable {μ : ℝ}

/-- The fourth ordinary derivative is the explicit perturbative expression. -/
theorem fourth_eq (hp : 0 < μ) (hi : Critical.NotInteger μ) :
    iteratedDeriv 4 (L (Jc μ) μ) 0 = Critical.fourthAt μ :=
  Peano.fourth (regular (local_boundary hp hi)) (energy_boundary hp hi)

/-- Theorem 1(e) with the actual iterated derivative in the prefactor. -/
theorem critical_exponent {v : ℝ → State} (hp : 0 < μ) (hi : Critical.NotInteger μ)
    (hv : ∀ᶠ J in 𝓝[>] (Jc μ), Minimizes J μ (v J)) :
    0 < iteratedDeriv 4 (L (Jc μ) μ) 0 ∧
    (fun J => (v J).radius) ~[𝓝[>] (Jc μ)] (fun J =>
      Real.sqrt (12 * (2 * (⌈μ⌉₊:ℝ) - μ) /
        ((1 + μ - Jc μ) * iteratedDeriv 4 (L (Jc μ) μ) 0)) * Real.sqrt (J - Jc μ)) := by
  rw [fourth_eq hp hi]
  exact ⟨Critical.fourthAt_positive hp hi, horizontal hp hi hv⟩

/-- Theorem 1(e) at a transverse positive-hopping lobe crossing. The sign
of J′(0) − Jc′(μ(0)) μ′(0) selects the side with positive order parameter. -/
theorem transverse_exponent {j u : ℝ → ℝ} {v : ℝ → State}
    (hj : DifferentiableAt ℝ j 0) (hu : DifferentiableAt ℝ u 0)
    (h0 : j 0 = Jc (u 0)) (hp : 0 < u 0) (hi : Critical.NotInteger (u 0))
    (hw : Critical.speed j u ≠ 0)
    (hv : ∀ᶠ t in Critical.toward (Critical.speed j u), Minimizes (j t) (u t) (v t)) :
    0 < iteratedDeriv 4 (L (j 0) (u 0)) 0 ∧
    (fun t => (v t).radius) ~[Critical.toward (Critical.speed j u)] (fun t =>
      Real.sqrt (Critical.coefficientSq (u 0) (iteratedDeriv 4 (L (j 0) (u 0)) 0) *
        |Critical.speed j u|) * Real.sqrt |t|) := by
  rw [h0, fourth_eq hp hi]
  exact ⟨Critical.fourthAt_positive hp hi, crossing hj hu h0 hp hi hw hv⟩

end Gutzwiller.SmoothEnergy
end