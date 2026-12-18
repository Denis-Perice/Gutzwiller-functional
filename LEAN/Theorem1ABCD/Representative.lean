import Theorem1ABCD.Convexity

/-! The canonical representative and both directions of the orbit description. -/
open Filter Topology ComplexConjugate
namespace Gutzwiller
open State LinearData Phase Attainment

def Nonnegative (u : State) : Prop := ∀ n : ℕ, u.ψ n = (‖u.ψ n‖ : ℂ)

theorem modulus_nonneg (u : State) : Nonnegative u.modulus := by
  intro n
  simp [modulus]

theorem nonnegative_eq {u v : State} (hu : Nonnegative u) (hv : Nonnegative v)
    (he : ∀ n, ‖u.ψ n‖ = ‖v.ψ n‖) : u = v := by
  have hf : u.ψ = v.ψ := by
    funext n
    exact (hu n).trans ((congrArg Complex.ofReal (he n)).trans (hv n).symm)
  cases u; cases v
  congr

theorem LinearData.SameOrbit.norms {u v : State} (h : SameOrbit u v) (n : ℕ) :
    ‖u.ψ n‖ = ‖v.ψ n‖ := by
  obtain ⟨a,b,ha,hb,hv⟩ := h
  simp [hv,ha,hb]

theorem LinearData.SameOrbit.invariant {u v : State} (h : SameOrbit u v) (J μ : ℝ) :
    energy J μ u = energy J μ v := by
  have hh : State.diagonal J μ u = State.diagonal J μ v := by
    simp only [State.diagonal,h.norms]
  obtain ⟨a,b,ha,hb,hv⟩ := h
  have hp (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by rw [Complex.conj_mul',hz]; simp
  have hf : u.field = b * v.field := by
    unfold field
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hc := hp (a*b^n) (by simp [ha,hb])
    rw [hv,hv, map_mul, pow_succ b n]
    linear_combination (b*conj (v.ψ n) * (Real.sqrt (n+1) : ℂ) * v.ψ (n+1)) * hc
  simp only [energy,radius,hh,hf,norm_mul,hb,one_mul]

variable {J μ : ℝ}

/-- Taking occupation moduli can only increase the field magnitude. -/
theorem modulus_minimizes {u : State} (hJ : 0 ≤ J) (hu : Minimizes J μ u) :
    Minimizes J μ u.modulus := by
  intro v
  apply le_trans _ (hu v)
  have h : u.radius ≤ u.modulus.radius :=
    u.radius_le.trans (Complex.re_le_norm _)
  have he : State.diagonal J μ u.modulus = State.diagonal J μ u := by
    simp only [State.diagonal,modulus,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hn : 0 ≤ u.radius := norm_nonneg _
  rw [energy,energy,he]
  gcongr

theorem orbit_iff (hj : 0 < J) (hd : Decay J μ) {u : State} (hu : Minimizes J μ u)
    (v : State) : Minimizes J μ v ↔ SameOrbit v u := by
  have hp := Convexity.selected hj hd hu
  exact ⟨fun hv => (data hj hd).orbit hj hp hv hu,
    fun ho w => (ho.invariant J μ).trans_le (hu w)⟩

/-- Existence by attainment and uniqueness by the scalar selection and orbit
argument. The occupation tail and convergence of the iteration enter later. -/
theorem representative (hJ : 0 < J) (hd : Decay J μ) :
    ∃! u, Nonnegative u ∧ Minimizes J μ u := by
  obtain ⟨u, hu⟩ := Attainment.ground_state hJ.le μ
  have hm := modulus_minimizes (J := J) (μ := μ) (u := u) hJ.le hu
  refine ⟨u.modulus, ⟨modulus_nonneg _, hm⟩, fun v hv => ?_⟩
  exact nonnegative_eq hv.1 (modulus_nonneg u) ((orbit_iff hJ hd hm v).mp hv.2).norms

theorem number_rep {u : State} (hu : Nonnegative u)
    (k : ℕ) {a : ℂ} (ha : ‖a‖ = 1) (he : ∀ n, u.ψ n = a * (number k).ψ n) :
    u = number k := by
  apply nonnegative_eq hu
  · intro n
    by_cases hn : n = k <;> simp [number,hn]
  · intro n
    simp only [he,norm_mul,ha,one_mul]

theorem zero_phase (hj : 0 < J) (hd : Decay J μ)
    {u : State} (hn : Nonnegative u) (hm : Minimizes J μ u) :
    (μ ≤ 0 → u = number 0) ∧
    (0 < μ → J ≤ Jc μ → ¬ Degenerate J μ ∧ u = number (n₀ J μ) ∧ u.radius = 0) := by
  have h := data hj hd
  have hp := Convexity.selected hj hd hm
  have z (ht : ¬(0 < μ ∧ Jc μ < J)) : u = number (n₀ J μ) ∧ u.radius = 0 := by
    have hr := le_antisymm (le_of_not_gt (mt (h.selected_phase hj hp).mp ht)) (norm_nonneg _)
    obtain ⟨_,ha,he⟩ := h.insulator hj (hr ▸ hp) hm
    exact ⟨number_rep hn _ ha he,hr⟩
  constructor
  · intro hμ
    exact (z (fun a => hμ.not_gt a.1)).1.trans (congrArg number (vacuum hj hμ).1)
  · intro hμ hc
    exact ⟨(mott_occupation hj hμ hc).1,z (fun a => hc.not_gt a.2)⟩

theorem identification (hj : 0 < J) (hd : Decay J μ)
    {u : State} (hn : Nonnegative u) (hm : Minimizes J μ u) :
    u.field = (u.radius : ℂ) ∧ energy J μ u = L J μ u.radius ∧
    u = (branch J μ u.radius).modulus ∧
    (∀ x, 0 ≤ x → x ≠ u.radius → L J μ u.radius < L J μ x) ∧
    response J μ u.radius = u.radius := by
  have H := data hj hd
  have hp := Convexity.selected hj hd hm
  obtain ⟨⟨w, hw⟩, lower, _⟩ := H.scalar hj hp
  refine ⟨?_, le_antisymm ((hm w).trans_eq hw) (lower u), ?_,
    fun _ => Convexity.strict_minimum hj hd hm, Convexity.branch_self_consistent hj hd hm⟩
  · have he : u.modulus = u := by
      apply nonnegative_eq (modulus_nonneg _) hn
      intro n
      simp [modulus]
    have hre : u.field.re = ‖u.field‖ :=
      le_antisymm (Complex.re_le_norm _) (by simpa only [he] using u.radius_le)
    exact Complex.ext hre (Complex.abs_re_eq_norm.mp (by rw [hre,abs_norm]))
  · -- Every linear minimizer at the selected source also minimizes the nonlinear energy.
    let v := branch J μ u.radius
    have hv : Minimizes J μ v := by
      intro z
      calc
        energy J μ v ≤ aligned J μ v u.radius := by
          rw [(H.reduction hj).square _ _ hp.nonneg]
          exact le_add_of_nonneg_right (by positivity)
        _ ≤ linear J μ v u.radius :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
            (show 0 ≤ 2*J*u.radius from mul_nonneg (by positivity) hp.nonneg)) _
        _ = L J μ u.radius := branch_minimum hj μ u.radius hp.nonneg
        _ ≤ energy J μ z := lower z
    apply nonnegative_eq hn (modulus_nonneg v)
    intro n
    simpa only [modulus, Complex.norm_real, Real.norm_eq_abs, abs_norm] using
      (H.orbit hj hp hm hv).norms n

end Gutzwiller
