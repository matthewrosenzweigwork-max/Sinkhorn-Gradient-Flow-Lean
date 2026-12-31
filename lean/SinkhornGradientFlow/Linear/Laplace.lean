module
public import SinkhornGradientFlow.Plans.Tilt

/-! # Laplace transforms of weights with exponential moments

Differentiation under the integral, for weights in any normed space. Used for the averages of square-integrable functions over
the self plan (l. 5134–5149). -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

theorem norm_exp_inner_smul_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : V → E) (t y : V) {r : ℝ} (hr : ‖t‖ ≤ r) :
    ‖Real.exp ⟪t, y⟫ • w y‖ ≤ Real.exp (r * ‖y‖) * ‖w y‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  exact (real_inner_le_norm t y).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

theorem integrable_exp_inner_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : V → E} (hwm : AEStronglyMeasurable w μ)
    (hw : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w y‖) μ) (t : V) :
    Integrable (fun y => Real.exp ⟪t, y⟫ • w y) μ :=
  (hw ‖t‖).mono' (AEStronglyMeasurable.smul (by fun_prop) hwm) (ae_of_all _ fun y => norm_exp_inner_smul_le w t y le_rfl)

/-- the growth condition passes to the derivative -/
theorem exp_moments_smulRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : V → E} (hwm : AEStronglyMeasurable w μ)
    (hw : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w y‖) μ) :
    AEStronglyMeasurable (fun y => (innerSL ℝ y).smulRight (w y)) μ ∧
      ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖(innerSL ℝ y).smulRight (w y)‖) μ := by
  have hs : AEStronglyMeasurable (fun y => (innerSL ℝ y).smulRight (w y)) μ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V E).continuous₂.comp_aestronglyMeasurable₂
      (innerSL ℝ).continuous.aestronglyMeasurable hwm
  refine ⟨hs, fun r => (hw (r + 1)).mono' (AEStronglyMeasurable.mul (by fun_prop) hs.norm) (ae_of_all _ fun y => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [add_mul, one_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖y‖]) (Real.exp_pos _).le

theorem hasFDerivAt_exp_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : V → E} (hwm : AEStronglyMeasurable w μ)
    (hw : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w y‖) μ) (t₀ : V) :
    HasFDerivAt (fun t : V => ∫ y, Real.exp ⟪t, y⟫ • w y ∂μ) (∫ y, Real.exp ⟪t₀, y⟫ • (innerSL ℝ y).smulRight (w y) ∂μ) t₀ := by
  obtain ⟨hs, h1⟩ := exp_moments_smulRight hwm hw
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Metric.ball t₀ 1)
    (F' := fun t y => Real.exp ⟪t, y⟫ • (innerSL ℝ y).smulRight (w y))
    (bound := fun y => Real.exp ((‖t₀‖ + 1) * ‖y‖) * ‖(innerSL ℝ y).smulRight (w y)‖) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => AEStronglyMeasurable.smul (by fun_prop) hwm) (integrable_exp_inner_smul hwm hw t₀)
    (AEStronglyMeasurable.smul (f := fun y => Real.exp ⟪t₀, y⟫) (by fun_prop) hs) (ae_of_all _ fun y t ht => ?_) (h1 _) (ae_of_all _ fun y t _ => ?_)
  · refine norm_exp_inner_smul_le (fun y => (innerSL ℝ y).smulRight (w y)) t y ?_
    have := norm_le_norm_add_norm_sub' t t₀
    rw [mem_ball_iff_norm] at ht
    linarith
  · have h2 : HasFDerivAt (fun t : V => ⟪t, y⟫) (innerSL ℝ y) t := by
      have : (fun t : V => ⟪t, y⟫) = innerSL ℝ y := funext fun t => real_inner_comm y t
      rw [this]; exact (innerSL ℝ y).hasFDerivAt
    refine (h2.exp.smul_const (w y)).congr_fderiv ?_
    ext v; simp [smul_smul]

theorem contDiff_exp_weight_nat (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : V → E}
    (_ : AEStronglyMeasurable w μ) (_ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w y‖) μ),
    ContDiff ℝ n (fun t : V => ∫ y, Real.exp ⟪t, y⟫ • w y ∂μ) := by
  induction n with
  | zero =>
    intro E _ _ w hwm hw
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hasFDerivAt_exp_weight hwm hw t).continuousAt)
  | succ n ih =>
    intro E _ _ w hwm hw
    obtain ⟨hs, h1⟩ := exp_moments_smulRight hwm hw
    push_cast
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih hs h1, hasFDerivAt_exp_weight hwm hw⟩

/-- **smoothness of the Laplace transform** -/
theorem contDiff_exp_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : V → E} (hwm : AEStronglyMeasurable w μ)
    (hw : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w y‖) μ) :
    ContDiff ℝ ∞ (fun t : V => ∫ y, Real.exp ⟪t, y⟫ • w y ∂μ) :=
  contDiff_infty.2 fun n => contDiff_exp_weight_nat n hwm hw

end SGF.Lin
