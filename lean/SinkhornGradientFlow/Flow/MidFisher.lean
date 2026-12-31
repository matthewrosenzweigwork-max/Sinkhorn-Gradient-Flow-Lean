module
public import SinkhornGradientFlow.Flow.MidDensity
public import SinkhornGradientFlow.Flow.PlanSquares
import TauCeti.Statistics.ExponentialFamily.Moments
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # (sh:self), l. 9508–9532: `I(r_q) = (4/ε²) (d ε - E|X - X'|²)` for the self plan -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V} {f : V → ℝ}

section
variable (h : IsDualPair ε q q f f)
include h

theorem IsDualPair.integrable_id_midRow (z : V) : Integrable (fun x : V => x) (midRow ε q f z) := by
  have hε := ε.2
  have h1 := (memLp_exponentialFamilyMeasure (h.mem_interior_mid z) 1).integrable (by simp)
  rw [← h.midRow_eq] at h1
  have h2 := h1.smul (ε.1 / 2)
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_smul]
  rw [show ε.1 / 2 * (2 / ε.1) = 1 by field_simp, one_smul]

/-- `E[⟨X, e⟩ | Z]` through the rows -/
theorem IsDualPair.midMean_eq_midRow (e : V) :
    midMean ε q e =ᵐ[midSpace ε q] fun w => ⟪∫ x, x ∂midRow ε q f (smoothMidpoint ε w), e⟫ := by
  have h1 := condExp_ae_eq_integral_condDistrib (μ := midSpace ε q) (measurable_smoothMidpoint ε)
    (Y := fun w : (V × V) × V => w.1.1) (f := fun x => ⟪x, e⟫) (by fun_prop) (by fun_prop) ((memLp_midX q ε e).integrable (by norm_num))
  refine EventuallyEq.trans h1 ?_
  filter_upwards [ae_of_ae_map (measurable_smoothMidpoint ε).aemeasurable h.condDistrib_midpoint.1] with w hw
  rw [hw, real_inner_comm, ← integral_inner (h.integrable_id_midRow _)]
  simp only [real_inner_comm]

theorem IsDualPair.inner_gradient_midLog (e : V) : (fun w => ⟪∇ (midLog ε q f) (smoothMidpoint ε w), e⟫) =ᵐ[midSpace ε q]
    fun w => 2 / ε.1 * ((1 + 1) * midMean ε q e w - 2 * 1 * ⟪smoothMidpoint ε w, e⟫) := by
  filter_upwards [h.midMean_eq_midRow e] with w hw
  rw [hw, h.gradient_midLog, real_inner_smul_left, inner_sub_left]
  ring

/-- **(sh:self)** -/
theorem IsDualPair.fisher_mid : Integrable (fun z => ‖∇ (midLog ε q f) z‖ ^ 2) (midLaw ε q).meas ∧
    ∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas =
      4 / ε.1 ^ 2 * (Module.finrank ℝ V * ε.1 - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε q q) := by
  have hε := ε.2
  have hc := isCoupling_optimalPlan ε q q
  have hg : Continuous (∇ (midLog ε q f)) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (h.contDiff_midLog.continuous_fderiv (by simp))
  have hZ := measurable_smoothMidpoint (V := V) ε
  let b := stdOrthonormalBasis ℝ V
  have h1 (i) : MemLp (fun w => ⟪∇ (midLog ε q f) (smoothMidpoint ε w), b i⟫) 2 (midSpace ε q) :=
    MemLp.ae_eq (h.inner_gradient_midLog (b i)).symm
      ((((memLp_midMean q ε (b i)).const_mul (1 + 1)).sub ((memLp_midZ q ε (b i)).const_mul (2 * 1))).const_mul (2 / ε.1))
  have h2 : Integrable (fun w => ‖∇ (midLog ε q f) (smoothMidpoint ε w)‖ ^ 2) (midSpace ε q) := by
    simp only [norm_sq_eq_sum_inner]
    exact integrable_finsetSum _ fun i _ => (h1 i).integrable_sq
  have hsm : AEStronglyMeasurable (fun z => ‖∇ (midLog ε q f) z‖ ^ 2) ((midSpace ε q).map (smoothMidpoint ε)) :=
    (hg.norm.pow 2).aestronglyMeasurable
  rw [midLaw_meas]
  refine ⟨(integrable_map_measure hsm hZ.aemeasurable).2 h2, ?_⟩
  rw [integral_map hZ.aemeasurable hsm]
  have h3 (i) : ∫ w, ⟪∇ (midLog ε q f) (smoothMidpoint ε w), b i⟫ ^ 2 ∂midSpace ε q =
      4 / ε.1 ^ 2 * (ε.1 - ∫ z, ⟪z.1 - z.2, b i⟫ ^ 2 ∂optimalPlan ε q q) := by
    have h4 := self_square q ε (b i) (b.orthonormal.1 i) (one_ne_zero (α := ℝ))
    have h5 : ∫ w, ⟪∇ (midLog ε q f) (smoothMidpoint ε w), b i⟫ ^ 2 ∂midSpace ε q =
        ∫ w, (2 / ε.1) ^ 2 * ((1 + 1) * midMean ε q (b i) w - 2 * 1 * ⟪smoothMidpoint ε w, b i⟫) ^ 2 ∂midSpace ε q :=
      integral_congr_ae ((h.inner_gradient_midLog (b i)).mono fun w hw => by simp only at hw ⊢; rw [hw, mul_pow])
    rw [h5, integral_const_mul]
    have i1 := (memLp_plan_fst hc (b i)).integrable_sq
    have i2 := (memLp_plan_snd hc (b i)).integrable_sq
    have i3 : Integrable (fun z : V × V => 2 * (⟪z.1, b i⟫ * ⟪z.2, b i⟫)) (optimalPlan ε q q) :=
      ((memLp_plan_fst hc (b i)).integrable_mul (memLp_plan_snd hc (b i))).const_mul 2
    have e1 : ∫ z : V × V, ⟪z.1, b i⟫ ^ 2 ∂optimalPlan ε q q = ∫ x, ⟪x, b i⟫ ^ 2 ∂q.meas :=
      hc.integral_comp_fst (f := fun x => ⟪x, b i⟫ ^ 2) (by fun_prop)
    have e2 : ∫ z : V × V, ⟪z.2, b i⟫ ^ 2 ∂optimalPlan ε q q = ∫ x, ⟪x, b i⟫ ^ 2 ∂q.meas :=
      hc.integral_comp_snd (f := fun x => ⟪x, b i⟫ ^ 2) (by fun_prop)
    have e3 (z : V × V) : ⟪z.1 - z.2, b i⟫ ^ 2 = ⟪z.1, b i⟫ ^ 2 + ⟪z.2, b i⟫ ^ 2 - 2 * (⟪z.1, b i⟫ * ⟪z.2, b i⟫) := by
      rw [inner_sub_left]; ring
    simp only [e3]
    have i4 : Integrable (fun z : V × V => ⟪z.1, b i⟫ ^ 2 + ⟪z.2, b i⟫ ^ 2) (optimalPlan ε q q) := i1.add i2
    rw [integral_sub i4 i3, integral_add i1 i2, integral_const_mul, e1, e2]
    linear_combination (4 / ε.1 ^ 2) * h4
  have hs : MemLp (fun z : V × V => z.1 - z.2) 2 (optimalPlan ε q q) :=
    (q.memLp_id.comp_measurePreserving hc.measurePreserving_fst).sub (q.memLp_id.comp_measurePreserving hc.measurePreserving_snd)
  have h5 : ∫ w, ‖∇ (midLog ε q f) (smoothMidpoint ε w)‖ ^ 2 ∂midSpace ε q =
      ∑ i, ∫ w, ⟪∇ (midLog ε q f) (smoothMidpoint ε w), b i⟫ ^ 2 ∂midSpace ε q := by
    simp only [norm_sq_eq_sum_inner]
    exact integral_finsetSum _ fun i _ => (h1 i).integrable_sq
  rw [h5, integral_norm_sq_eq_sum_onb hs]
  simp only [h3]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [b]

end
end SGF
