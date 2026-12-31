module
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Flow.Support
public import SinkhornGradientFlow.Empirical.SelfSystem

/-! # Supporting inequalities of the payoffs at labelled points, for Proposition 3.5

The inequalities of Subsection 3.4 (sec:gradient-labels) for the uniform law on `Fin N`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

/-- the uniform law of labels -/
@[expose] def labelLaw (N : ℕ) : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac i

instance isProbabilityMeasure_labelLaw : IsProbabilityMeasure (labelLaw N) :=
  ⟨by simp [labelLaw, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne N))]⟩

theorem integral_labelLaw (F : Fin N → ℝ) : ∫ i, F i ∂labelLaw N = (N : ℝ)⁻¹ * ∑ i, F i := by
  rw [labelLaw, integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
  simp

theorem forall_of_ae_labelLaw {p : Fin N → Prop} (h : ∀ᵐ i ∂labelLaw N, p i) (i : Fin N) : p i := by
  have h1 : Measure.dirac i ≪ labelLaw N := by
    rw [labelLaw]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [smul_apply, smul_eq_mul, mul_eq_zero, sum_apply] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N))
    · exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
  simpa using h1.ae_le h

theorem memLp_label (X : Fin N → V) : MemLp X 2 (labelLaw N) := MemLp.of_discrete

/-- labelled points as an element of `L²` of the labels -/
def toLabel (X : Fin N → V) : Lp V 2 (labelLaw N) := (memLp_label X).toLp X

theorem toLabel_apply (X : Fin N → V) (i : Fin N) : toLabel X i = X i :=
  forall_of_ae_labelLaw (memLp_label X).coeFn_toLp i

theorem lawOf_toLabel (X : Fin N → V) : lawOf (toLabel X) = empirical X := by
  refine PTwo.ext_meas ?_
  rw [lawOf_meas, empirical_meas, empiricalMeasure, show (toLabel X : Fin N → V) = X from funext (toLabel_apply X),
    labelLaw, Measure.map_smul _ (measurable_of_finite X).aemeasurable, ← Measure.mapₗ_apply_of_measurable (measurable_of_finite X),
    map_sum]
  simp [Measure.mapₗ_apply_of_measurable (measurable_of_finite X), Measure.map_dirac' (measurable_of_finite X)]

theorem inner_toLabel_sub (ε : Coeff) (ν : PTwo V) (X Z : Fin N → V) :
    ⟪toLabel Z - toLabel X, condMeanLp ε ν (toLabel X)⟫ =
      (N : ℝ)⁻¹ * ∑ i, ⟪Z i - X i, condMean ε (empirical X) ν (X i)⟫ := by
  rw [inner_eq_integral, integral_labelLaw]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := forall_of_ae_labelLaw (Lp.coeFn_sub (toLabel Z) (toLabel X)) i
  have h2 := forall_of_ae_labelLaw (coeFn_condMeanLp ε ν (toLabel X)) i
  simp only [lawOf_toLabel, toLabel_apply] at h2
  rw [h1, h2, Pi.sub_apply, toLabel_apply, toLabel_apply]

/-- the supporting inequality of the cross payoff -/
theorem average_inner_le_payoff_sub (ε : Coeff) (ν : PTwo V) (X Z : Fin N → V) :
    (N : ℝ)⁻¹ * ∑ i, ⟪Z i - X i, condMean ε (empirical X) ν (X i)⟫ ≤
      payoff ε (empirical Z) ν - payoff ε (empirical X) ν := by
  have h := inner_condMeanLp_le_payoff_sub ε ν (toLabel X) (toLabel Z)
  rwa [inner_toLabel_sub, lawOf_toLabel, lawOf_toLabel] at h

/-- the supporting inequality of the self payoff -/
theorem average_inner_self_le_payoff_sub (ε : Coeff) (X Z : Fin N → V) :
    (N : ℝ)⁻¹ * ∑ i, ⟪Z i - X i, condMean ε (empirical X) (empirical X) (X i)⟫ ≤
      payoff ε (empirical Z) (empirical Z) / 2 - payoff ε (empirical X) (empirical X) / 2 := by
  have h := inner_selfMean_le_payoff_sub ε (toLabel X) (toLabel Z)
  rwa [inner_toLabel_sub, lawOf_toLabel, lawOf_toLabel] at h

end SGF
