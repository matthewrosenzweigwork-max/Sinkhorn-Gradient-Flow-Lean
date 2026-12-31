module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Independent.NonAnalytic

/-! # Remark 6.2 (`sc:nonanalytic`, line 8217) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem cross_payoff_not_analytic (ε : Coeff) {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) :
    let A (x : ℝ) : ℝ := payoff ε (empirical ![x, -x]) γ
    (∀ x, A x = ε.1 * ∫ y, Real.log (Real.cosh (x * y / ε.1)) ∂γ.meas) ∧ ContDiff ℝ ∞ A ∧
      (∀ r > 0, ¬ Summable fun n : ℕ => |iteratedDeriv n A 0 / n.factorial| * r ^ n) ∧ ¬ AnalyticAt ℝ A 0 := SGF.LCosh.cross_payoff_not_analytic_aux ε hγ

end SGF
