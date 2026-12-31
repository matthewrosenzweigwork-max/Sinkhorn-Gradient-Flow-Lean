module
public import SinkhornGradientFlow.Background.Kernel
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Continuity of the gradient of the logarithm of a quotient of Laplace transforms

Support for Section 5.4 (manuscript, l. 6537-6538, N141) and Section 8.2 (l. 10214-10220, N218-N219). The densities lie below
one Gaussian and converge pointwise, the finitely many sites and masses converge. Then the gradients of `log (F/G)` converge
at converging points, by dominated convergence in the integral and in its derivative. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the common majorant -/
theorem integrable_gauss_exp {b : ℝ} (hb : 0 < b) (R : ℝ) : Integrable fun x : V => Real.exp (-(b * ‖x‖ ^ 2) + R * ‖x‖) := by
  have h1 : Integrable fun x : V => Real.exp (-(b / 2 * ‖x‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := ((b / 2 : ℝ) : ℂ)) (by simpa using hb) 0 0).norm
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Complex.norm_exp, zero_mul, add_zero]
    congr 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  refine (h1.const_mul (Real.exp (R ^ 2 / (2 * b)))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : R ^ 2 / (2 * b) + -(b / 2 * ‖x‖ ^ 2) - (-(b * ‖x‖ ^ 2) + R * ‖x‖) = (R - b * ‖x‖) ^ 2 / (2 * b) := by field_simp; ring
  have h3 : 0 ≤ (R - b * ‖x‖) ^ 2 / (2 * b) := by positivity
  linarith

section single
variable {β : V → ℝ} {C b : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem abs_weight_le (hbd : ∀ x, |β x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2))) {t : V} {R : ℝ} (ht : ‖t‖ ≤ R) (x : V) :
    |β x * Real.exp ⟪t, x⟫| ≤ C * Real.exp (-(b * ‖x‖ ^ 2) + (R + 1) * ‖x‖) ∧
      ‖(β x * Real.exp ⟪t, x⟫) • x‖ ≤ C * Real.exp (-(b * ‖x‖ ^ 2) + (R + 1) * ‖x‖) := by
  have h0 : 0 ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) := (abs_nonneg _).trans (hbd x)
  have h1 : ⟪t, x⟫ ≤ R * ‖x‖ := (real_inner_le_norm t x).trans (by gcongr)
  have h2 : |β x * Real.exp ⟪t, x⟫| ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) * Real.exp (R * ‖x‖) := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul (hbd x) (Real.exp_le_exp.2 h1) (Real.exp_pos _).le h0
  have e : C * Real.exp (-(b * ‖x‖ ^ 2) + (R + 1) * ‖x‖) = C * Real.exp (-(b * ‖x‖ ^ 2)) * Real.exp (R * ‖x‖) * Real.exp ‖x‖ := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have h3 : 0 ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) * Real.exp (R * ‖x‖) := mul_nonneg h0 (Real.exp_pos _).le
  have h4 := norm_nonneg x
  rw [e]
  constructor
  · exact h2.trans (le_mul_of_one_le_right h3 (Real.one_le_exp h4))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h2 (by linarith [Real.add_one_le_exp ‖x‖]) h4 h3

variable (hb : 0 < b) (hm : Measurable β) (hbd : ∀ x, |β x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2)))
include hb hm hbd
theorem integrable_weight (t : V) : Integrable (fun x => β x * Real.exp ⟪t, x⟫) ∧ Integrable fun x => (β x * Real.exp ⟪t, x⟫) • x := by
  have h := (integrable_gauss_exp (V := V) hb (‖t‖ + 1)).const_mul C
  exact ⟨h.mono' (by fun_prop) (ae_of_all _ fun x => (abs_weight_le hbd le_rfl x).1),
    h.mono' (by fun_prop) (ae_of_all _ fun x => (abs_weight_le hbd le_rfl x).2)⟩

/-- the gradient of the Laplace transform of a density below a Gaussian -/
theorem hasGradientAt_laplace (t : V) : HasGradientAt (fun t => ∫ x, β x * Real.exp ⟪t, x⟫) (∫ x, (β x * Real.exp ⟪t, x⟫) • x) t := by
  have h := (integrable_gauss_exp (V := V) hb (‖t‖ + 1 + 1)).const_mul C
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure V)) (F := fun t x => β x * Real.exp ⟪t, x⟫)
    (F' := fun t x => innerSL ℝ ((β x * Real.exp ⟪t, x⟫) • x)) (Metric.closedBall_mem_nhds t one_pos) (Eventually.of_forall fun t => (integrable_weight hb hm hbd t).1.1)
    (integrable_weight hb hm hbd t).1 ((innerSL ℝ).continuous.comp_aestronglyMeasurable (integrable_weight hb hm hbd t).2.1)
    (ae_of_all _ fun x t' ht' => ?_) h (ae_of_all _ fun x t' _ => ?_)
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine h1.congr_fderiv ?_
    exact (innerSL ℝ).integral_comp_comm (integrable_weight hb hm hbd t).2
  · rw [innerSL_apply_norm]
    refine (abs_weight_le hbd ?_ x).2
    have := norm_le_norm_add_norm_sub t t'
    have h2 : ‖t' - t‖ ≤ 1 := mem_closedBall_iff_norm.1 ht'
    linarith [norm_sub_rev t t']
  · have h2 : HasFDerivAt (fun t : V => ⟪t, x⟫) (innerSL ℝ x) t' :=
      (innerSL ℝ x).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun t => real_inner_comm _ _)
    refine (h2.exp.const_mul (β x)).congr_fderiv ?_
    rw [map_smul, smul_smul]
end single

/-- `∇ log (I/S) = I⁻¹ ∇I - S⁻¹ ∇S`, after a linear map -/
theorem gradient_log_quotient {I S : V → ℝ} {i s : V} (A : V →L[ℝ] V) {y : V} (hI : HasGradientAt I i (A y)) (hS : HasGradientAt S s (A y))
    (hI0 : I (A y) ≠ 0) (hS0 : S (A y) ≠ 0) :
    gradient (fun y => Real.log (I (A y) / S (A y))) y = A.adjoint ((I (A y))⁻¹ • i - (S (A y))⁻¹ • s) := by
  have h1 : HasFDerivAt (fun t => Real.log (I t / S t)) (innerSL ℝ ((I (A y))⁻¹ • i - (S (A y))⁻¹ • s)) (A y) := by
    have h2 := (hI.hasFDerivAt.log hI0).sub (hS.hasFDerivAt.log hS0)
    refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hI.continuousAt.eventually_ne hI0, hS.continuousAt.eventually_ne hS0] with t h3 h4 using Real.log_div h3 h4
    · rw [map_sub, map_smul, map_smul]; rfl
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.comp y A.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- dominated convergence for the transforms and their gradients at converging points -/
theorem tendsto_laplace_pair {β : ℕ → V → ℝ} {β' : V → ℝ} {C b : ℝ} (hb : 0 < b) (hm : ∀ n, Measurable (β n))
    (hbd : ∀ n x, |β n x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2))) (hlim : ∀ x, Tendsto (fun n => β n x) atTop (𝓝 (β' x))) {t : ℕ → V} {t' : V}
    (ht : Tendsto t atTop (𝓝 t')) : Tendsto (fun n => ∫ x, β n x * Real.exp ⟪t n, x⟫) atTop (𝓝 (∫ x, β' x * Real.exp ⟪t', x⟫)) ∧
      Tendsto (fun n => ∫ x, (β n x * Real.exp ⟪t n, x⟫) • x) atTop (𝓝 (∫ x, (β' x * Real.exp ⟪t', x⟫) • x)) := by
  obtain ⟨R, hR⟩ := ht.norm.bddAbove_range
  have hR' : ∀ n, ‖t n‖ ≤ R := fun n => hR ⟨n, rfl⟩
  have h := (integrable_gauss_exp (V := V) hb (R + 1)).const_mul C
  have hl : ∀ x, Tendsto (fun n => β n x * Real.exp ⟪t n, x⟫) atTop (𝓝 (β' x * Real.exp ⟪t', x⟫)) := fun x =>
    (hlim x).mul ((Real.continuous_exp.tendsto _).comp (ht.inner tendsto_const_nhds))
  exact ⟨tendsto_integral_of_dominated_convergence _ (fun n => (integrable_weight hb (hm n) (hbd n) _).1.1) h
      (fun n => ae_of_all _ fun x => (abs_weight_le (hbd n) (hR' n) x).1) (ae_of_all _ hl),
    tendsto_integral_of_dominated_convergence _ (fun n => (integrable_weight hb (hm n) (hbd n) _).2.1) h
      (fun n => ae_of_all _ fun x => (abs_weight_le (hbd n) (hR' n) x).2) (ae_of_all _ fun x => (hl x).smul tendsto_const_nhds)⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem hasGradientAt_expSum [CompleteSpace V] {κ : Type} (S : Finset κ) (c : κ → ℝ) (z : κ → V) (t : V) :
    HasGradientAt (fun t => ∑ i ∈ S, c i * Real.exp ⟪t, z i⟫) (∑ i ∈ S, (c i * Real.exp ⟪t, z i⟫) • z i) t := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h2 : HasFDerivAt (fun t : V => ⟪t, z i⟫) (innerSL ℝ (z i)) t :=
    (innerSL ℝ (z i)).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun t => real_inner_comm _ _)
  refine (h2.exp.const_mul (c i)).congr_fderiv ?_
  rw [map_smul, smul_smul]; rfl

/-- **the limit of the gradients of `log (F/G)`** -/
theorem tendsto_gradient_log_quotient {β : ℕ → V → ℝ} {β' : V → ℝ} {C b : ℝ} (hb : 0 < b) (hm : ∀ n, Measurable (β n))
    (hbd : ∀ n x, |β n x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2))) (hlim : ∀ x, Tendsto (fun n => β n x) atTop (𝓝 (β' x))) (h0 : ∀ x, 0 < β' x)
    {κ : Type} (S : Finset κ) {c : ℕ → κ → ℝ} {c' : κ → ℝ} (hc : ∀ i ∈ S, Tendsto (fun n => c n i) atTop (𝓝 (c' i))) (hc0 : ∀ i ∈ S, 0 ≤ c' i)
    (hc1 : ∃ i ∈ S, 0 < c' i) {z : ℕ → κ → V} {z' : κ → V} (hz : ∀ i ∈ S, Tendsto (fun n => z n i) atTop (𝓝 (z' i))) (A : V →L[ℝ] V)
    {y : ℕ → V} {y' : V} (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => gradient (fun y => Real.log ((∫ x, β n x * Real.exp ⟪A y, x⟫) / ∑ i ∈ S, c n i * Real.exp ⟪A y, z n i⟫)) (y n)) atTop
      (𝓝 (gradient (fun y => Real.log ((∫ x, β' x * Real.exp ⟪A y, x⟫) / ∑ i ∈ S, c' i * Real.exp ⟪A y, z' i⟫)) y')) := by
  have hm' : Measurable β' := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 hlim)
  have hbd' : ∀ x, |β' x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2)) := fun x => le_of_tendsto (hlim x).abs (Eventually.of_forall fun n => hbd n x)
  have hAy : Tendsto (fun n => A (y n)) atTop (𝓝 (A y')) := (A.continuous.tendsto _).comp hy
  obtain ⟨l1, l2⟩ := tendsto_laplace_pair hb hm hbd hlim hAy
  have l0 : ∀ i ∈ S, Tendsto (fun n => c n i * Real.exp ⟪A (y n), z n i⟫) atTop (𝓝 (c' i * Real.exp ⟪A y', z' i⟫)) := fun i hi =>
    (hc i hi).mul ((Real.continuous_exp.tendsto _).comp (hAy.inner (hz i hi)))
  have l3 : Tendsto (fun n => ∑ i ∈ S, c n i * Real.exp ⟪A (y n), z n i⟫) atTop (𝓝 (∑ i ∈ S, c' i * Real.exp ⟪A y', z' i⟫)) := tendsto_finsetSum _ l0
  have l4 : Tendsto (fun n => ∑ i ∈ S, (c n i * Real.exp ⟪A (y n), z n i⟫) • z n i) atTop (𝓝 (∑ i ∈ S, (c' i * Real.exp ⟪A y', z' i⟫) • z' i)) :=
    tendsto_finsetSum _ fun i hi => (l0 i hi).smul (hz i hi)
  have p1 : 0 < ∫ x, β' x * Real.exp ⟪A y', x⟫ := by
    have hp : ∀ x, 0 < β' x * Real.exp ⟪A y', x⟫ := fun x => mul_pos (h0 x) (Real.exp_pos _)
    refine (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (integrable_weight hb hm' hbd' _).1).2 ?_
    rw [show Function.support (fun x => β' x * Real.exp ⟪A y', x⟫) = univ from eq_univ_of_forall fun x => (hp x).ne']
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  have p2 : 0 < ∑ i ∈ S, c' i * Real.exp ⟪A y', z' i⟫ :=
    Finset.sum_pos' (fun i hi => mul_nonneg (hc0 i hi) (Real.exp_pos _).le) (hc1.imp fun i hi => ⟨hi.1, mul_pos hi.2 (Real.exp_pos _)⟩)
  rw [gradient_log_quotient (I := fun t => ∫ x, β' x * Real.exp ⟪t, x⟫) (S := fun t => ∑ i ∈ S, c' i * Real.exp ⟪t, z' i⟫) A
    (hasGradientAt_laplace hb hm' hbd' _) (hasGradientAt_expSum S c' z' _) p1.ne' p2.ne']
  have l5 := (A.adjoint.continuous.tendsto _).comp (((l1.inv₀ p1.ne').smul l2).sub ((l3.inv₀ p2.ne').smul l4))
  refine l5.congr' ?_
  filter_upwards [l1.eventually_ne p1.ne', l3.eventually_ne p2.ne'] with n h1 h2
  exact (gradient_log_quotient (I := fun t => ∫ x, β n x * Real.exp ⟪t, x⟫) (S := fun t => ∑ i ∈ S, c n i * Real.exp ⟪t, z n i⟫) A
    (hasGradientAt_laplace hb (hm n) (hbd n) _) (hasGradientAt_expSum S (c n) (z n) _) h1 h2).symm
end SGF.Cut
