module
public import SinkhornGradientFlow.Plans.DualPair

/-! # F2 and F3: the optimal plan and its dual potentials

`entropicCost_isLeast` identifies `C_ε(q,ν)` with the value at the optimal plan (manuscript lines 2405–2428);
`isDualPair_spec` is the representation (gibbs) (line 2430) with integrable potentials. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem isOptimalPlan_optimalPlan (ε : Coeff) (q ν : PTwo V) : IsOptimalPlan ε q ν (optimalPlan ε q ν) :=
  (existsUnique_optimalPlan ε q ν).choose_spec.1

theorem isCoupling_optimalPlan (ε : Coeff) (q ν : PTwo V) : IsCoupling (optimalPlan ε q ν) q.meas ν.meas :=
  (isOptimalPlan_optimalPlan ε q ν).1

instance (ε : Coeff) (q ν : PTwo V) : IsProbabilityMeasure (optimalPlan ε q ν) :=
  (isCoupling_optimalPlan ε q ν).isProbabilityMeasure

theorem entropicCost_isLeast (ε : Coeff) (q ν : PTwo V) :
    ENNReal.ofReal (entropicCost ε q ν) = ∫⁻ z, halfSqCost z ∂optimalPlan ε q ν +
        (Coeff.nn ε : ℝ≥0∞) * InformationTheory.klDiv (optimalPlan ε q ν) (q.meas.prod ν.meas) ∧
    IsCoupling (optimalPlan ε q ν) q.meas ν.meas ∧
    ∀ π, IsCoupling π q.meas ν.meas → ENNReal.ofReal (entropicCost ε q ν) ≤ ∫⁻ z, halfSqCost z ∂π +
        (Coeff.nn ε : ℝ≥0∞) * InformationTheory.klDiv π (q.meas.prod ν.meas) := by
  rw [ofReal_entropicCost]
  exact ⟨(isOptimalPlan_optimalPlan ε q ν).2.symm, isCoupling_optimalPlan ε q ν,
    fun π hπ => entropicTransportCost_le hπ _ _⟩

theorem isDualPair_spec (ε : Coeff) (q ν : PTwo V) :
    (∃ f g, IsDualPair ε q ν f g) ∧ (∃ f, IsDualPair ε q q f f) ∧
    ∀ f g, IsDualPair ε q ν f g → Integrable f q.meas ∧ Integrable g ν.meas ∧
      optimalPlan ε q ν = (q.meas.prod ν.meas).withDensity fun z =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) :=
  ⟨exists_isDualPair ε q ν, exists_isDualPair_self ε q, fun _ _ h => ⟨h.integrable.1, h.integrable.2, h.optimalPlan_eq⟩⟩

/-- the optimal plan has finite relative entropy -/
theorem klDiv_optimalPlan_ne_top (ε : Coeff) (q ν : PTwo V) :
    InformationTheory.klDiv (optimalPlan ε q ν) (q.meas.prod ν.meas) ≠ ⊤ := fun h => by
  have := (entropicCost_isLeast ε q ν).1
  rw [h, ENNReal.mul_top (by simpa using ε.nn_ne_zero), add_top] at this
  exact ENNReal.ofReal_ne_top this

end SGF
