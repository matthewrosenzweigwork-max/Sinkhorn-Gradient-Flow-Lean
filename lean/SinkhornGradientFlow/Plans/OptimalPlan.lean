module
public import SinkhornGradientFlow.Plans.Moments

/-! # Existence and uniqueness of the entropic optimal plan

The unique minimiser `π_{q,ν}` of Section 3.1 of the manuscript (lines 2405–2428), for the quadratic cost and two
marginals of finite second moment. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem existsUnique_optimalPlan (ε : Coeff) (q ν : PTwo V) : ∃! π, IsOptimalPlan ε q ν π := by
  have hc : AEMeasurable (halfSqCost : V × V → ℝ≥0∞) (q.meas.prod ν.meas) := measurable_halfSqCost.aemeasurable
  have hct : ∀ᵐ z ∂q.meas.prod ν.meas, halfSqCost z ≠ ⊤ := ae_of_all _ halfSqCost_ne_top
  have key := fun π (hπ : IsCoupling π q.meas ν.meas) =>
    lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hπ hc hct ε.nn_ne_zero
  have hfin := entropicTransportCost_ne_top ε q ν
  rw [entropicTransportCost_eq_mul_schroedingerValue_add hc hct ε.nn_ne_zero] at hfin
  have hS := fun h : schroedingerValue ((q.meas.prod ν.meas).tilted fun z => -((halfSqCost z).toReal / Coeff.nn ε))
      q.meas ν.meas = ⊤ => (ENNReal.add_ne_top.1 hfin).1 (by rw [h, ENNReal.mul_top (by simpa using ε.nn_ne_zero)])
  have := isProbabilityMeasure_tilted (μ := q.meas.prod ν.meas) (f := fun z => -((halfSqCost z).toReal / Coeff.nn ε))
    (Integrable.of_bound (C := 1) (hc.ennreal_toReal.div_const _).neg.exp.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]; positivity))
  obtain ⟨π, hπ, huniq⟩ := existsUnique_isCoupling_klDiv_eq_schroedingerValue hS
  exact ⟨π, ⟨hπ.1, (key π hπ.1).2 hπ.2⟩, fun σ hσ => huniq σ ⟨hσ.1, (key σ hσ.1).1 hσ.2⟩⟩
def optimalPlan (ε : Coeff) (q ν : PTwo V) : Measure (V × V) :=
  (existsUnique_optimalPlan ε q ν).choose

end SGF
