module
public import SinkhornGradientFlow.Flow.StepDefs
import SinkhornGradientFlow.Plans.ConditionalMeanSpec
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Plans.Moments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # The error of the self plan (l. 1895–1896 and 8473–8480) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText

/-- the conditional form of Jensen's inequality: `E |E[X - Y | X]|² ≤ E |X - Y|²` for the optimal plan -/
theorem eLpNorm_sub_condMean_le (ε : Coeff) (q ν : PTwo ℝ) :
    eLpNorm (fun x => x - condMean ε q ν x) 2 q.meas ≤ eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) 2 (optimalPlan ε q ν) := by
  have hc := isCoupling_optimalPlan ε q ν
  have mf : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (optimalPlan ε q ν) q.meas := ⟨measurable_fst, hc.fst_eq⟩
  have ms : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (optimalPlan ε q ν) ν.meas := ⟨measurable_snd, hc.snd_eq⟩
  have : IsProbabilityMeasure (optimalPlan ε q ν) := hc.isProbabilityMeasure
  have i1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) (optimalPlan ε q ν) := mf.integrable_comp_of_integrable q.integrable_id
  have i2 : Integrable (Prod.snd : ℝ × ℝ → ℝ) (optimalPlan ε q ν) := ms.integrable_comp_of_integrable ν.integrable_id
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) := measurable_fst.comap_le
  have e : (optimalPlan ε q ν)[fun z : ℝ × ℝ => z.1 - z.2 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[optimalPlan ε q ν] fun z => z.1 - condMean ε q ν z.1 := by
    have h1 := condExp_sub i1 i2 (MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance)
    have h2 := condExp_of_stronglyMeasurable hm (comap_measurable (Prod.fst : ℝ × ℝ → ℝ)).stronglyMeasurable i1
    filter_upwards [h1, condExp_snd_optimalPlan ε q ν] with z h3 h4
    refine Eq.trans h3 ?_
    rw [Pi.sub_apply, h4, h2]
  have h := eLpNorm_condExp_le_eLpNorm (m := MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance) (μ := optimalPlan ε q ν) (fun z : ℝ × ℝ => z.1 - z.2) (p := 2) (by norm_num)
  rw [eLpNorm_congr_ae e] at h
  exact (eLpNorm_comp_measurePreserving (g := fun x => x - condMean ε q ν x) (measurable_id.sub (measurable_condMean ε q ν)).aestronglyMeasurable mf).symm.trans_le h

theorem memLp_sub_condMean (ε : Coeff) (q ν : PTwo ℝ) : MemLp (fun x => x - condMean ε q ν x) 2 q.meas := (q.memLp_id).sub (memLp_condMean ε q ν)

theorem memLp_plan_sub (ε : Coeff) (q ν : PTwo ℝ) : MemLp (fun z : ℝ × ℝ => z.1 - z.2) 2 (optimalPlan ε q ν) :=
  have hc := isCoupling_optimalPlan ε q ν
  ((q.memLp_id).comp_measurePreserving ⟨measurable_fst, hc.fst_eq⟩).sub ((ν.memLp_id).comp_measurePreserving ⟨measurable_snd, hc.snd_eq⟩)

/-- the square of the `L²` norm of a real function -/
theorem integral_sq_eq_toReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) : ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h := TauCeti.eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable
  rw [← ENNReal.toReal_pow, h, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) (hf.aestronglyMeasurable.pow 2)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow]

/-- **l. 1895–1896 and 8473–8480**: the error of the self plan, for every law -/
theorem self_rank_error (ε : Coeff) (q : PTwo ℝ) :
    Integrable (fun x => (x - condMean ε q q x) ^ 2) q.meas ∧
      ∫ u, (q.meas.quantile u - condMean ε q q (q.meas.quantile u)) ^ 2 ∂ranks = ∫ x, (x - condMean ε q q x) ^ 2 ∂q.meas ∧
      ∫ x, (x - condMean ε q q x) ^ 2 ∂q.meas ≤ ∫ z, (z.1 - z.2) ^ 2 ∂optimalPlan ε q q ∧ ∫ z, (z.1 - z.2) ^ 2 ∂optimalPlan ε q q ≤ ε.1 := by
  have m1 := memLp_sub_condMean ε q q
  have m2 := memLp_plan_sub ε q q
  refine ⟨m1.integrable_sq, ?_, ?_, ?_⟩
  · exact Measure.setIntegral_comp_quantile_eq_integral q.meas (f := fun x => (x - condMean ε q q x) ^ 2) m1.integrable_sq.aestronglyMeasurable
  · rw [integral_sq_eq_toReal m1, integral_sq_eq_toReal m2]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono m2.eLpNorm_ne_top (eLpNorm_sub_condMean_le ε q q)) 2
  · have h := integral_norm_sub_sq_self_le ε q
    simpa using h

/-- the self error in `L²(0,1)` -/
theorem eLpNorm_self_error_le (ε : Coeff) (q : PTwo ℝ) :
    eLpNorm (fun u => q.meas.quantile u - condMean ε q q (q.meas.quantile u)) 2 ranks ≤ ENNReal.ofReal √ε.1 := by
  obtain ⟨-, h1, h2, h3⟩ := self_rank_error ε q
  have m : MemLp (fun u => q.meas.quantile u - condMean ε q q (q.meas.quantile u)) 2 ranks := (memLp_sub_condMean ε q q).comp_measurePreserving (measurePreserving_ranks q)
  rw [integral_sq_eq_toReal m] at h1
  rw [← ENNReal.ofReal_toReal m.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (h1.trans_le (h2.trans h3)))

end SGF.StepText
