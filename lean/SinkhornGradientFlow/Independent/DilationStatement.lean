module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.Dilation

/-! # F11, the dilation rule -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem dilation {l : ℝ} (hl : 0 < l) {ε ε' : Coeff} (hε : ε'.1 = l ^ 2 * ε.1) :
    (∀ q : PTwo V, ∃ q' : PTwo V, q'.meas = q.meas.map fun x => l • x) ∧
    ∀ q ν q' ν' : PTwo V, (q'.meas = q.meas.map fun x => l • x) → (ν'.meas = ν.meas.map fun x => l • x) →
      dist q' ν' = l * dist q ν ∧ sinkhornDiv ε' q' ν' = l ^ 2 * sinkhornDiv ε q ν ∧
      (optimalPlan ε' q' ν' = (optimalPlan ε q ν).map fun z => (l • z.1, l • z.2)) ∧
      (∀ x, condMean ε' q' ν' (l • x) = l • condMean ε q ν x) ∧
      (∀ x, velocity ε' q' ν' (l • x) = l • velocity ε q ν x) ∧
      (IsStationary ε' q' ν' ↔ IsStationary ε q ν) := SGF.Dil.dilation_aux hl hε

end SGF
