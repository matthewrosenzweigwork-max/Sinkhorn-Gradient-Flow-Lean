module
public import SinkhornGradientFlow.Scaling.JetTools
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The logarithmic cutoff

`χ_R` is a fixed smooth cutoff applied to `log |x| / log R` (l. 7541–7545): it is one for `|x| ≤ R`, zero for `|x| ≥ R²`, and its
derivatives of order `k ≥ 1` are at most `C_k |x|^{-k} / log R`. -/

@[expose] public section
open Filter Topology Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Scaling
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {R : ℝ}

/-- `χ_R` -/
def logCutoff (R : ℝ) (x : V) : ℝ := Real.smoothTransition (2 - Real.log ‖x‖ / Real.log R)

theorem logCutoff_mem (R : ℝ) (x : V) : logCutoff R x ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem logCutoff_eq_one (hR : 1 < R) {x : V} (hx : ‖x‖ ≤ R) : logCutoff R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : Real.log ‖x‖ / Real.log R ≤ 1 := by
    rw [div_le_one (Real.log_pos hR)]
    rcases (norm_nonneg x).eq_or_lt with h | h
    · rw [← h, Real.log_zero]; exact (Real.log_pos hR).le
    · exact Real.log_le_log h hx
  linarith

theorem logCutoff_eq_zero (hR : 1 < R) {x : V} (hx : R ^ 2 ≤ ‖x‖) : logCutoff R x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 2 ≤ Real.log ‖x‖ / Real.log R := by
    rw [le_div_iff₀ (Real.log_pos hR)]
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  linarith

theorem logCutoff_eventuallyEq_one (hR : 1 < R) {x : V} (hx : ‖x‖ < R) : logCutoff R =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy using logCutoff_eq_one hR (le_of_lt hy)

theorem contDiff_logCutoff (hR : 1 < R) : ContDiff ℝ ∞ (logCutoff R : V → ℝ) := contDiff_iff_contDiffAt.2 fun x => by
  by_cases hx : ‖x‖ < R
  · exact contDiffAt_const.congr_of_eventuallyEq (logCutoff_eventuallyEq_one hR hx)
  · have h0 : x ≠ 0 := fun h => hx (by rw [h, norm_zero]; linarith)
    exact Real.smoothTransition.contDiff.contDiffAt.comp x (contDiffAt_const.sub (((contDiffAt_norm ℝ h0).log (norm_ne_zero_iff.2 h0)).div_const _))

theorem hasCompactSupport_logCutoff [FiniteDimensional ℝ V] (hR : 1 < R) : HasCompactSupport (logCutoff R : V → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : V) (R ^ 2)) fun x hx => logCutoff_eq_zero hR (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)

/-! ### the profile -/

theorem deriv_smoothTransition_compact : ContDiff ℝ ∞ (deriv Real.smoothTransition) ∧ HasCompactSupport (deriv Real.smoothTransition) := by
  refine ⟨(contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2, HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_⟩
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu using Real.smoothTransition.zero_of_nonpos (mem_Iio.1 hu).le
    rw [this.deriv_eq, deriv_const]
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using Real.smoothTransition.one_of_one_le (mem_Ioi.1 hu).le
    rw [this.deriv_eq, deriv_const]

theorem exists_smoothTransition_lipschitz : ∃ C ≥ 0, ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ C * |a - b| := by
  obtain ⟨C, hC⟩ := deriv_smoothTransition_compact.2.exists_bound_of_continuous deriv_smoothTransition_compact.1.continuous
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun a b => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (fun t _ => (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t)
    (fun t _ => hC t) (mem_univ b) (mem_univ a)

/-- the values of the cutoff at `x` and `αx` differ by `O(1/log R)` -/
theorem exists_logCutoff_sub_le {α : ℝ} (hα : 0 < α) : ∃ C ≥ 0, ∀ R > 1, ∀ x : V, |logCutoff R (α • x) - logCutoff R x| ≤ C / Real.log R := by
  obtain ⟨C, hC, h⟩ := exists_smoothTransition_lipschitz
  refine ⟨C * |Real.log α|, by positivity, fun R hR x => ?_⟩
  have hL := Real.log_pos hR
  by_cases hx : x = 0
  · rw [hx, smul_zero, sub_self, abs_zero]; positivity
  · refine (h _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hα.le, Real.log_mul hα.ne' (norm_ne_zero_iff.2 hx)]
    have e : 2 - (Real.log α + Real.log ‖x‖) / Real.log R - (2 - Real.log ‖x‖ / Real.log R) = -(Real.log α / Real.log R) := by ring
    rw [e, abs_neg, abs_div, abs_of_pos hL, mul_div_assoc]

/-! ### derivatives -/

/-- a smooth function on the whole space that agrees with `log |x|` near the unit sphere -/
theorem exists_log_extension : ∃ l : V → ℝ, ContDiff ℝ ∞ l ∧ ∀ y : V, ‖y‖ = 1 → l =ᶠ[𝓝 y] fun x => Real.log ‖x‖ := by
  let ρ : ContDiffBump (0 : V) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x => (1 - ρ x) * Real.log ‖x‖, contDiff_iff_contDiffAt.2 fun x => ?_, fun y hy => ?_⟩
  · by_cases hx : ‖x‖ < 1 / 4
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
      have : ρ z = 1 := ρ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hz)
      rw [this, sub_self, zero_mul]
    · have h0 : x ≠ 0 := fun h => hx (by rw [h, norm_zero]; norm_num)
      exact (contDiffAt_const.sub ρ.contDiff.contDiffAt).mul ((contDiffAt_norm ℝ h0).log (norm_ne_zero_iff.2 h0))
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show (1 / 2 : ℝ) < ‖y‖ by rw [hy]; norm_num)] with z hz
    have : ρ z = 0 := ρ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)
    rw [this, sub_zero, one_mul]

/-- derivatives of `T(a - b l)` at a point where those of `l` are bounded -/
theorem exists_profile_bound {l : V → ℝ} (hl : ContDiff ℝ ∞ l) {S : Set V} (hS : ∀ k : ℕ, ∃ C, ∀ y ∈ S, ‖iteratedFDeriv ℝ k l y‖ ≤ C) (k : ℕ) :
    ∃ C ≥ 0, ∀ a b : ℝ, 0 ≤ b → b ≤ 1 → ∀ y ∈ S, ‖iteratedFDeriv ℝ (k + 1) (fun x => Real.smoothTransition (a - b * l x)) y‖ ≤ C * b := by
  obtain ⟨hT, hTc⟩ := deriv_smoothTransition_compact
  choose D hD using hS
  obtain ⟨E, -, hE⟩ := bddJets_of_hasCompactSupport (ι := Unit) (L := ⊤) hT hTc k
  have hE := fun t => (Filter.eventually_top.1 hE) () t
  set M := 1 + ∑ j ∈ Finset.range (k + 2), |D j| with hM
  have hM1 : 1 ≤ M := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 2)) => abs_nonneg (D j)]
  have hDM : ∀ j ≤ k + 1, ∀ y ∈ S, ‖iteratedFDeriv ℝ j l y‖ ≤ M := fun j hj y hy => by
    have h1 := Finset.single_le_sum (f := fun j => |D j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    linarith [hD j y hy, le_abs_self (D j)]
  have hE0 : 0 ≤ E := (hE 0).nonneg
  refine ⟨2 ^ k * ((k.factorial : ℝ) * E * M ^ k + 1) * M, by positivity, fun a b hb hb1 y hy => ?_⟩
  have hu : ContDiff ℝ ∞ fun x => a - b * l x := contDiff_const.sub (contDiff_const.mul hl)
  have hdu : fderiv ℝ (fun x => a - b * l x) = (-b) • fderiv ℝ l := funext fun x => by
    rw [fderiv_const_sub, fderiv_const_mul (hl.differentiable (by simp) x)]; simp
  have hj1 : JetLe k (fun x => deriv Real.smoothTransition (a - b * l x)) y ((k.factorial : ℝ) * E * M ^ k + 1) := fun j hj => by
    have h1 := norm_iteratedFDeriv_comp_le (n := j) hT hu (by exact_mod_cast le_top) y (C := E) (D := M) (fun i hi => hE _ i (hi.trans hj)) fun i hi1 hi => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      rw [← norm_iteratedFDeriv_fderiv, hdu, iteratedFDeriv_const_smul_apply ((hl.fderiv_right (m := ∞) (by simp)).of_le (by exact_mod_cast le_top)).contDiffAt,
        norm_smul, norm_neg, Real.norm_of_nonneg hb, norm_iteratedFDeriv_fderiv]
      refine (mul_le_of_le_one_left (norm_nonneg _) hb1).trans ((hDM _ (by omega) y hy).trans (le_self_pow₀ hM1 (by omega)))
    refine h1.trans ?_
    have h2 : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
    have h3 : M ^ j ≤ M ^ k := pow_le_pow_right₀ hM1 hj
    have : (j.factorial : ℝ) * E * M ^ j ≤ k.factorial * E * M ^ k := by gcongr
    linarith
  have hj2 : JetLe k (fderiv ℝ l) y M := fun j hj => by rw [norm_iteratedFDeriv_fderiv]; exact hDM _ (by omega) y hy
  have hTu : ContDiff ℝ ∞ fun x => deriv Real.smoothTransition (a - b * l x) := hT.comp hu
  have hdl : ContDiff ℝ ∞ (fderiv ℝ l) := hl.fderiv_right (by simp)
  have h3 := hj1.smul hj2 hTu hdl k le_rfl
  have e : fderiv ℝ (fun x => Real.smoothTransition (a - b * l x)) = (-b) • fun x => deriv Real.smoothTransition (a - b * l x) • fderiv ℝ l x := funext fun x => by
    have d1 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (a - b * l x)
    have d2 := d1.hasDerivAt.comp_hasFDerivAt x (hu.differentiable (by simp) x).hasFDerivAt
    rw [hdu] at d2
    refine d2.fderiv.trans ?_
    simp only [Pi.smul_apply]; rw [smul_comm]
  have hc : ContDiffAt ℝ k (fun x => deriv Real.smoothTransition (a - b * l x) • fderiv ℝ l x) y := ((hTu.smul hdl).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_const_smul_apply hc, norm_smul, norm_neg,
    Real.norm_of_nonneg hb, mul_comm]
  exact mul_le_mul_of_nonneg_right h3 hb

/-- **the derivatives of the cutoff**, l. 7543–7545: `|D^k χ_R(x)| ≤ C_k |x|^{-k} / log R` for `k ≥ 1` -/
theorem exists_logCutoff_bound [FiniteDimensional ℝ V] {k : ℕ} (hk : 1 ≤ k) : ∃ C ≥ 0, ∀ R, Real.exp 1 ≤ R → ∀ x : V,
    ‖iteratedFDeriv ℝ k (logCutoff R) x‖ * ‖x‖ ^ k ≤ C / Real.log R ∧ ‖iteratedFDeriv ℝ k (logCutoff R) x‖ ≤ C / Real.log R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨l, hl, hl1⟩ := exists_log_extension (V := V)
  obtain ⟨C, hC, h⟩ := exists_profile_bound hl (S := Metric.sphere 0 1) (fun k =>
    (isCompact_sphere 0 1).exists_bound_of_continuousOn (hl.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn) n
  refine ⟨C, hC, fun R hR x => ?_⟩
  have hR1 : 1 < R := (Real.one_lt_exp_iff.2 one_pos).trans_le hR
  have hL : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (by linarith)).2 hR
  have hL0 : 0 < Real.log R := by linarith
  by_cases hx : ‖x‖ < R
  · have : iteratedFDeriv ℝ (n + 1) (logCutoff R) x = 0 := by
      rw [((logCutoff_eventuallyEq_one hR1 hx).iteratedFDeriv ℝ (n + 1)).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]; rfl
    rw [this, norm_zero, zero_mul]
    exact ⟨by positivity, by positivity⟩
  · have hr1 : 1 ≤ ‖x‖ := hR1.le.trans (not_lt.1 hx)
    have hr : 0 < ‖x‖ := by linarith
    set r := ‖x‖ with hrdef
    set y := r⁻¹ • x with hy
    have hy1 : ‖y‖ = 1 := by rw [hy, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← hrdef, inv_mul_cancel₀ hr.ne']
    have hxy : r • y = x := by rw [hy, smul_inv_smul₀ hr.ne']
    have h1 := h (2 - Real.log r / Real.log R) (Real.log R)⁻¹ (by positivity) (inv_le_one_of_one_le₀ hL) y (by simpa using hy1)
    have e1 : (fun z => logCutoff R (r • z)) =ᶠ[𝓝 y] fun z => Real.smoothTransition (2 - Real.log r / Real.log R - (Real.log R)⁻¹ * l z) := by
      have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy1; exact zero_ne_one hy1
      filter_upwards [hl1 y hy1, isOpen_ne.mem_nhds hy0] with z hz hz0
      rw [hz, logCutoff, norm_smul, Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.2 hz0)]
      congr 1; field_simp; ring
    rw [← (e1.iteratedFDeriv ℝ (n + 1)).eq_of_nhds] at h1
    have e2 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n + 1) r ((contDiff_logCutoff (V := V) hR1).of_le (by exact_mod_cast le_top))) y
    beta_reduce at e2
    rw [e2, norm_smul, norm_pow, Real.norm_of_nonneg hr.le, hxy, mul_comm, ← div_eq_mul_inv] at h1
    refine ⟨h1, le_trans ?_ h1⟩
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr1)

end SGF.Scaling
