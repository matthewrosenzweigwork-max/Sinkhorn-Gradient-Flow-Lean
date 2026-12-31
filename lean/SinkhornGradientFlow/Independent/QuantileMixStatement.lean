module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Independent.QuantileMix

/-! # F10, `quantileMix_mem` -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem quantileMix_mem {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (q p : PTwo ℝ) : ∃ r : PTwo ℝ, r.meas = quantileMix a q p := SGF.quantileMix_mem_aux q p

end SGF
