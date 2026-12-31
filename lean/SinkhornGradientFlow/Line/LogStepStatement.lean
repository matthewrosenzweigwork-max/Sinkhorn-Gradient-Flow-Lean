module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Line.LogStep

/-! # Proposition 3.6, `logstep` (line 3516) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem log_step_necessary (ε : Coeff) (hN : ℕ → ℝ)
    (hlog : (6 : EReal) < liminf (fun N : ℕ => ((hN N * Real.log N : ℝ) : EReal)) atTop)
    {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∃ X : Fin N → ℝ,
      sinkhornDiv ε (empirical X) γ < sinkhornDiv ε (empirical (particleStep ε γ (hN N) X)) γ ∧
      ∃ ρ > 0, ∀ ν : PTwo ℝ, ν.meas.support.Finite → dist ν γ < ρ →
        sinkhornDiv ε (empirical X) ν < sinkhornDiv ε (empirical (particleStep ε ν (hN N) X)) ν := SGF.Line.log_step_necessary_aux ε hN hlog hγ

end SGF
