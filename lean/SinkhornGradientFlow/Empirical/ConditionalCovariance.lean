module
public import SinkhornGradientFlow.Plans.BasePoint
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # The derivative of the conditional mean is a conditional covariance

`ε D_x B_{q,r}(x) = ∫ y⊗y dπ(y|x) - B⊗B = Cov(Y | X = x)`; manuscript line 2662 (`rowcov`). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} {μ : Measure V} {b : ℝ}

/-- differentiation of a weighted Laplace transform at the origin -/
theorem hasFDerivAt_integral_exp_inner_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : V → E} (hb : 0 < b)
    (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) (hw : AEStronglyMeasurable w μ) (hM : ∀ y, ‖w y‖ ≤ ‖y‖ + 1) :
    HasFDerivAt (fun t : V => ∫ y, Real.exp ⟪t, y⟫ • w y ∂μ) (∫ y, (innerSL ℝ y).smulRight (w y) ∂μ) 0 := by
  have hB := integrable_exp_inner_add hb hμ 0 3
  have hs : AEStronglyMeasurable (fun y => (innerSL ℝ y).smulRight (w y)) μ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V E).continuous₂.comp_aestronglyMeasurable₂
      (innerSL ℝ).continuous.aestronglyMeasurable hw
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := (0 : V)) (s := Metric.ball 0 1)
    (F := fun t y => Real.exp ⟪t, y⟫ • w y) (F' := fun t y => Real.exp ⟪t, y⟫ • (innerSL ℝ y).smulRight (w y))
    (bound := fun y => Real.exp (⟪(0 : V), y⟫ + 3 * ‖y‖)) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => AEStronglyMeasurable.smul (by fun_prop) hw) ?_ ?_ ?_ hB ?_
  · simpa using h
  · refine hB.mono' (AEStronglyMeasurable.smul (by fun_prop) hw) (ae_of_all _ fun y => ?_)
    rw [inner_zero_left, Real.exp_zero, one_smul, zero_add]
    refine (hM y).trans ((Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_))
    linarith [norm_nonneg y]
  · exact AEStronglyMeasurable.smul (f := fun y => Real.exp ⟪(0 : V), y⟫) (by fun_prop) hs
  · refine ae_of_all _ fun y t ht => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
      inner_zero_left, zero_add, show 3 * ‖y‖ = ‖y‖ + (‖y‖ + ‖y‖) by ring, Real.exp_add, Real.exp_add]
    have h1 : ⟪t, y⟫ ≤ ‖y‖ := (real_inner_le_norm t y).trans
      (mul_le_of_le_one_left (norm_nonneg y) (by simpa using (Metric.mem_ball.1 ht).le))
    have h2 := Real.add_one_le_exp ‖y‖
    gcongr
    · linarith
    · exact (hM y).trans h2
  · refine ae_of_all _ fun y t _ => ?_
    have h1 : HasFDerivAt (fun t : V => ⟪t, y⟫) (innerSL ℝ y) t := by
      have h0 := (innerSL ℝ y).hasFDerivAt (x := t)
      rwa [show (⇑(innerSL ℝ y) : V → ℝ) = fun t => ⟪t, y⟫ from funext fun t => real_inner_comm t y] at h0
    refine (h1.exp.smul_const (w y)).congr_fderiv ?_
    ext v
    simp [mul_smul]

/-- the derivative at the origin of the mean of the exponential tilts of a probability measure is the covariance -/
theorem hasFDerivAt_tiltMean_zero [IsProbabilityMeasure μ] (hb : 0 < b)
    (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) :
    HasFDerivAt (tiltMean μ) (∫ y, (innerSL ℝ y).smulRight y ∂μ - (innerSL ℝ (∫ y, y ∂μ)).smulRight (∫ y, y ∂μ)) 0 := by
  have h1 := hasFDerivAt_integral_exp_inner_smul (w := fun y : V => y) hb hμ (by fun_prop) fun y => by linarith
  have h2 := hasFDerivAt_integral_exp_inner_smul (w := fun _ : V => (1 : ℝ)) hb hμ (by fun_prop) fun y => by
    simp
  simp only [smul_eq_mul, mul_one] at h2
  have hi : Integrable (fun y : V => y) μ := by
    have := integrable_norm_mul_exp_inner hb hμ 0
    simp only [inner_zero_left, Real.exp_zero, mul_one] at this
    exact (integrable_norm_iff (by fun_prop)).1 this
  have e2 : ∫ y, (innerSL ℝ y).smulRight (1 : ℝ) ∂μ = innerSL ℝ (∫ y, y ∂μ) := by
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ext v; rw [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one]
  rw [e2] at h2
  have e0 : ∫ y, Real.exp ⟪(0 : V), y⟫ ∂μ = 1 := by simp
  have e : tiltMean μ = fun t => (∫ y, Real.exp ⟪t, y⟫ ∂μ)⁻¹ • ∫ y, Real.exp ⟪t, y⟫ • y ∂μ := by
    funext t
    rw [tiltMean, integral_tilted, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [smul_smul]; rw [div_eq_inv_mul])
  rw [e]
  have h3 := (hasDerivAt_inv (x := ∫ y, Real.exp ⟪(0 : V), y⟫ ∂μ) (by rw [e0]; exact one_ne_zero)).comp_hasFDerivAt (0 : V) h2
  refine (h3.smul h1).congr_fderiv ?_
  ext v
  simp [sub_eq_add_neg]

/-- tilting keeps a Gaussian moment, with half of the exponent -/
theorem integrable_exp_sq_tilted (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) (t : V) :
    Integrable (fun y => Real.exp (b / 2 * ‖y‖ ^ 2)) (μ.tilted fun y => ⟪t, y⟫) := by
  refine (integrable_tilted_iff (integrable_exp_inner_of_gaussian hb hμ t) _).2 ?_
  refine (hμ.const_mul (Real.exp ((‖t‖ + 0) ^ 2 / (4 * (b / 2))))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  have h := exp_inner_add_le (half_pos hb) t y 0
  rw [zero_mul, add_zero] at h
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- every conditional law has a Gaussian moment -/
theorem IsDualPair.exists_gaussian_rowLaw (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    HasGaussianMoment (rowLaw ε ν g x) := by
  obtain ⟨b, hb, x₀, hx, hG⟩ := h.exists_base hν
  exact ⟨b / 2, half_pos hb, by rw [rowLaw_eq_tilted hx]; exact integrable_exp_sq_tilted hb hG _⟩

/-- **`rowcov`**, as operators: the derivative of the conditional mean is `ε⁻¹ (∫ y⊗y dπ(y|x) - B(x)⊗B(x))` -/
theorem IsDualPair.hasFDerivAt_condMean (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    HasFDerivAt (condMean ε q ν) ((ε.1)⁻¹ • (∫ y, (innerSL ℝ y).smulRight y ∂(rowLaw ε ν g x) -
      (innerSL ℝ (condMean ε q ν x)).smulRight (condMean ε q ν x))) x := by
  have hP : IsProbabilityMeasure (rowLaw ε ν g x) := isProbabilityMeasure_tilted (h.rowFinite hν x).1
  obtain ⟨b, hb, hG⟩ := h.exists_gaussian_rowLaw hν x
  have h1 := hasFDerivAt_tiltMean_zero hb hG
  rw [← h.condMean_eq] at h1
  have h2 : HasFDerivAt (fun x' : V => (ε.1)⁻¹ • (x' - x)) ((ε.1)⁻¹ • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).sub_const x).const_smul _
  have h3 : HasFDerivAt (tiltMean (rowLaw ε ν g x)) (∫ y, (innerSL ℝ y).smulRight y ∂(rowLaw ε ν g x) -
      (innerSL ℝ (condMean ε q ν x)).smulRight (condMean ε q ν x)) ((ε.1)⁻¹ • (x - x)) := by
    rw [sub_self, smul_zero]; exact h1
  have h4 := HasFDerivAt.comp (g := tiltMean (rowLaw ε ν g x)) x h3 h2
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h4
  exact h4.congr_of_eventuallyEq (Eventually.of_forall fun x' => h.condMean_eq_tiltMean (h.rowFinite hν x).1 x')

/-- **`rowcov`**, in coordinates: second moments minus products of means, and the conditional covariance -/
theorem IsDualPair.inner_fderiv_condMean_eq_covariance (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x v w : V) :
    ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ =
        ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(rowLaw ε ν g x) - ⟪condMean ε q ν x, v⟫ * ⟪condMean ε q ν x, w⟫ ∧
      ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ = cov[fun y => ⟪y, v⟫, fun y => ⟪y, w⟫; rowLaw ε ν g x] := by
  have hP : IsProbabilityMeasure (rowLaw ε ν g x) := isProbabilityMeasure_tilted (h.rowFinite hν x).1
  obtain ⟨b, hb, hG⟩ := h.exists_gaussian_rowLaw hν x
  have hm : MemLp (fun y : V => y) 2 (rowLaw ε ν g x) := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ((hG.const_mul b⁻¹).mono' (by fun_prop) (ae_of_all _ fun y => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hb]
    linarith [Real.add_one_le_exp (b * ‖y‖ ^ 2)]
  have hi := hm.integrable one_le_two
  have hc : ∀ v : V, MemLp (fun y => ⟪y, v⟫) 2 (rowLaw ε ν g x) := fun v => hm.inner_const v
  have hT : Integrable (fun y => (innerSL ℝ y).smulRight y) (rowLaw ε ν g x) := by
    refine ((memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hm).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ V V).continuous₂.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)).aestronglyMeasurable
    · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
  have h1 : ε.1 * ⟪fderiv ℝ (condMean ε q ν) x v, w⟫ =
      ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(rowLaw ε ν g x) - ⟪condMean ε q ν x, v⟫ * ⟪condMean ε q ν x, w⟫ := by
    rw [(h.hasFDerivAt_condMean hν x).fderiv, smul_apply, real_inner_smul_left, mul_inv_cancel_left₀ ε.2.ne',
      sub_apply, inner_sub_left, ContinuousLinearMap.integral_apply hT, real_inner_comm,
      ← integral_inner (hT.apply_continuousLinearMap v)]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
      real_inner_comm w]
  refine ⟨h1, ?_⟩
  rw [h1, covariance_eq_sub (hc v) (hc w), h.condMean_eq]
  congr 2
  · rw [real_inner_comm, ← integral_inner hi]; simp only [real_inner_comm]
  · rw [real_inner_comm, ← integral_inner hi]; simp only [real_inner_comm]

end SGF
