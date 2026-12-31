module
public import SinkhornGradientFlow.Flow.CharacteristicMap

/-! # The flow of a compactly supported field for short times

The flow `Φ_δ` of a smooth compactly supported field `H` differs from `x + δ H(x)` by `O(δ²)`, and it changes the density `e^{-U}` by the
factor `e^{-δ f + O(δ²)}` with `f = ⟨∇U, H⟩ - div H = -e^{U} div(e^{-U} H)`. Both errors are uniform. This replaces the change of variables
by `x + δ H(x)` in the proof of Theorem 2.5 (l. 5290–5300). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {U : V → ℝ} {H : V → V}

/-- `-e^{U} div(e^{-U} H)` -/
def score (U : V → ℝ) (H : V → V) (x : V) : ℝ := fderiv ℝ U x (H x) - divergence H x

theorem contDiff_divergence (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (divergence H) := by
  let T : (V →L[ℝ] V) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)
  have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ H x) := hH.fderiv_right (m := ∞) (by norm_num)
  exact (LinearMap.toContinuousLinearMap T).contDiff.comp h1

theorem contDiff_score (hU : ContDiff ℝ ∞ U) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (score U H) :=
  ((hU.fderiv_right (m := ∞) (by norm_num)).clm_apply hH).sub (contDiff_divergence hH)

theorem hasCompactSupport_score (U : V → ℝ) (hc : HasCompactSupport H) : HasCompactSupport (score U H) := by
  refine HasCompactSupport.intro hc fun x hx => ?_
  have h0 : fderiv ℝ H x = 0 := by
    have := (notMem_tsupport_iff_eventuallyEq.1 hx).fderiv_eq (𝕜 := ℝ)
    rw [this]; simp
  rw [score, image_eq_zero_of_notMem_tsupport hx, divergence, h0]
  simp

/-- **short times** -/
theorem exists_shortFlow (hU : ContDiff ℝ ∞ U) (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    ∃ (Φ : ℝ → V → V) (C : ℝ), 0 ≤ C ∧ ∀ δ, ContDiff ℝ 1 (Φ δ) ∧ Function.Bijective (Φ δ) ∧
      (∀ x, ‖Φ δ x - x - δ • H x‖ ≤ C * δ ^ 2) ∧ ∃ J : V → ℝ, Continuous J ∧ (∀ x, |J x + δ * score U H x| ≤ C * δ ^ 2) ∧
        ∀ x, Real.exp (-U (Φ δ x)) * (fderiv ℝ (Φ δ) x).det = Real.exp (-U x) * Real.exp (J x) := by
  have hs := contDiff_score hU hH
  have hsc := hasCompactSupport_score U hc
  obtain ⟨K₁, hK₁⟩ := hH.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨K₂, hK₂⟩ := hs.lipschitzWith_of_hasCompactSupport hsc (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hH.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hHd : Differentiable ℝ H := hH.differentiable (by simp)
  have hUd : Differentiable ℝ U := hU.differentiable (by simp)
  have hHc : Continuous fun x => fderiv ℝ H x := hH.continuous_fderiv (by simp)
  obtain ⟨Φ, h1, h2, h3, -, h5, -, h7⟩ := exists_characteristicMap (v := fun _ => H) (hH.continuous.comp continuous_snd) (fun _ => hHd)
    (hHc.comp continuous_snd) fun T => ⟨M, fun t _ x => (hM x).trans (le_mul_of_one_le_right hM0 (by linarith [norm_nonneg x]))⟩
  have cΦ : Continuous fun z : V × ℝ => Φ 0 z.2 z.1 := h5.continuous.comp (continuous_const.prodMk continuous_id)
  -- the displacement is of first order
  have d1 : ∀ t x, ‖Φ 0 t x - x‖ ≤ M * |t| := fun t x => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => Φ 0 τ x) (C := M) (x := 0) (y := t)
      (fun τ _ => (h2 0 τ x).hasDerivWithinAt) (fun τ _ => hM _) (mem_univ _) (mem_univ _)
    simpa [h1] using this
  have hin : ∀ {t τ : ℝ}, τ ∈ uIcc 0 t → |τ| ≤ |t| := fun {t τ} h => by
    simpa using abs_sub_left_of_mem_uIcc h
  refine ⟨Φ 0, max (K₁ * M) (K₂ * M), le_max_of_le_left (by positivity), fun δ => ⟨?_, ?_, fun x => ?_, fun x => -∫ τ in (0 : ℝ)..δ, score U H (Φ 0 τ x), ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact h5.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  · refine Function.bijective_iff_has_inverse.2 ⟨Φ δ 0, fun x => ?_, fun x => ?_⟩
    · rw [h3, h1]
    · rw [h3, h1]
  · have := (convex_uIcc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => Φ 0 τ x - τ • H x) (C := K₁ * M * |δ|) (x := 0) (y := δ)
      (fun τ _ => ((h2 0 τ x).sub ((hasDerivAt_id τ).smul_const (H x))).hasDerivWithinAt) (fun τ hτ => ?_) left_mem_uIcc right_mem_uIcc
    · simp only [h1, zero_smul, sub_zero, Real.norm_eq_abs] at this
      rw [sub_right_comm]
      refine this.trans ?_
      rw [mul_assoc, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg δ)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · rw [one_smul, ← dist_eq_norm]
      refine (hK₁.dist_le_mul _ _).trans ?_
      rw [dist_eq_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((d1 τ x).trans (mul_le_mul_of_nonneg_left (hin hτ) hM0)) K₁.2
  · have : Continuous fun z : V × ℝ => score U H (Φ 0 z.2 z.1) := hs.continuous.comp cΦ
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 δ).neg
  · have hi : IntervalIntegrable (fun τ => score U H (Φ 0 τ x)) volume 0 δ :=
      (hs.continuous.comp (cΦ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have e : -(∫ τ in (0 : ℝ)..δ, score U H (Φ 0 τ x)) + δ * score U H x = -∫ τ in (0 : ℝ)..δ, (score U H (Φ 0 τ x) - score U H x) := by
      rw [intervalIntegral.integral_sub hi (by simp)]; simp; ring
    rw [e, abs_neg, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K₂ * M * |δ|) fun τ hτ => ?_).trans ?_
    · rw [← dist_eq_norm]
      refine (hK₂.dist_le_mul _ _).trans ?_
      rw [dist_eq_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((d1 τ x).trans (mul_le_mul_of_nonneg_left (hin (uIoc_subset_uIcc hτ)) hM0)) K₂.2
    · rw [sub_zero, mul_assoc, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg δ)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · have c1 : Continuous fun τ => Φ 0 τ x := cΦ.comp (continuous_const.prodMk continuous_id)
    have e1 : ∫ τ in (0 : ℝ)..δ, fderiv ℝ U (Φ 0 τ x) (H (Φ 0 τ x)) = U (Φ 0 δ x) - U x := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => U (Φ 0 τ x)) (a := 0) (b := δ)
        (fun τ _ => ((hUd (Φ 0 τ x)).hasFDerivAt.comp_hasDerivAt τ (h2 0 τ x)))
        ((((hU.continuous_fderiv (by simp)).comp c1).clm_apply (hH.continuous.comp c1)).intervalIntegrable _ _)
      exact this.trans (by simp only [h1])
    have e2 : ∫ τ in (0 : ℝ)..δ, score U H (Φ 0 τ x) = U (Φ 0 δ x) - U x - ∫ τ in (0 : ℝ)..δ, divergence H (Φ 0 τ x) := by
      rw [← e1, ← intervalIntegral.integral_sub]
      · rfl
      · exact (((hU.continuous_fderiv (by simp)).comp c1).clm_apply (hH.continuous.comp c1)).intervalIntegrable _ _
      · exact ((contDiff_divergence hH).continuous.comp c1).intervalIntegrable _ _
    beta_reduce
    rw [h7, e2, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring

end SGF.Lin
