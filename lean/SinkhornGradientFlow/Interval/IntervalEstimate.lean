module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.Interval.IntervalReal

/-! Lemma A.3 of the manuscript (`sc:lem:det-local`, lines 11702–11925). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace unitInterval
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Lemma A.3**: the estimate for a finite interval -/
theorem interval_estimate {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs →
      ∀ R ≥ (2 : ℝ), (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
        ∀ x ∈ Icc (-R) R, ENNReal.ofReal |heatZ U s f fs x| ≤
          ∫⁻ y in (Icc (-R) R)ᶜ, ENNReal.ofReal (Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|))))
            ∂(selfA s fs) := by
  obtain ⟨C, hC⟩ := interval_estimate_real h
  refine ⟨C, fun f g fs hd hs R hR hV x hx => ?_⟩
  have hm : Measurable (outerWeight C R) := by unfold outerWeight; fun_prop
  have h0 : 0 ≤ᵐ[(selfA s fs).restrict (Icc (-R) R)ᶜ] outerWeight C R := .of_forall fun y => (Real.exp_pos _).le
  by_cases hfin : ∫⁻ y in (Icc (-R) R)ᶜ, ENNReal.ofReal (outerWeight C R y) ∂(selfA s fs) = (⊤ : ℝ≥0∞)
  · exact le_top.trans_eq hfin.symm
  · have hi : IntegrableOn (outerWeight C R) (Icc (-R) R)ᶜ (selfA s fs) :=
      (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0).1 hfin
    refine (ENNReal.ofReal_le_ofReal (hC f g fs hd hs R hR hV hi x hx)).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal hi h0

end SGF
