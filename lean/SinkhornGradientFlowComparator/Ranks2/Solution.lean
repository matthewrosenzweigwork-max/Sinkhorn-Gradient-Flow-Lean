module

public import SinkhornGradientFlow.Admissible.Big
public import SinkhornGradientFlow.Admissible.Cross
public import SinkhornGradientFlow.Admissible.Dense
public import SinkhornGradientFlow.Admissible.DenseRight
public import SinkhornGradientFlow.Admissible.Gaussian
public import SinkhornGradientFlow.Admissible.Initial
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Admissible.Rescale
public import SinkhornGradientFlow.Admissible.Terminal
public import SinkhornGradientFlow.Admissible.UnitIntervals
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.Independent.CoarseScales
public import SinkhornGradientFlow.Independent.EndErrors
public import SinkhornGradientFlow.Independent.EndRankShift
public import SinkhornGradientFlow.Independent.EndRanks
public import SinkhornGradientFlow.Independent.InitialSteps
public import SinkhornGradientFlow.Modulus.EndFormula
public import SinkhornGradientFlow.Modulus.EndMean
public import SinkhornGradientFlow.Modulus.Modulus
public import SinkhornGradientFlow.Modulus.RankIncrement
public import SinkhornGradientFlow.Nested.EndThirds
public import SinkhornGradientFlow.Nested.UnitRanks
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Quantizer.Balanced
public import SinkhornGradientFlow.Quantizer.CellError
public import SinkhornGradientFlow.Quantizer.CellMean
public import SinkhornGradientFlow.Quantizer.Coordinate
public import SinkhornGradientFlow.Quantizer.Lloyd
public import SinkhornGradientFlow.Quantizer.Reflection
public import SinkhornGradientFlow.Scales.CellOrders
public import SinkhornGradientFlow.Scales.CellOsc
public import SinkhornGradientFlow.Scales.EndOrders
public import SinkhornGradientFlow.Scales.Level
public import SinkhornGradientFlow.Scales.LocalDensity
public import SinkhornGradientFlow.Scales.LocalScales
public import SinkhornGradientFlow.Scales.Neighbours
public import SinkhornGradientFlow.Scales.Potential
public import SinkhornGradientFlow.Violation.BackwardTime
public import SinkhornGradientFlow.Violation.BranchMap
public import SinkhornGradientFlow.Violation.Packet
public import SinkhornGradientFlow.Violation.Population
public import SinkhornGradientFlow.Violation.RankSwap
public import SinkhornGradientFlow.Violation.RanksPropagate
public import SinkhornGradientFlow.Violation.RanksUniform
public import SinkhornGradientFlow.Violation.SampleAdmissible
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.Violation.TargetStats

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
