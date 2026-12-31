module

public import SinkhornGradientFlow.Admissible.FactorIntervals
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Admissible.Rescale
public import SinkhornGradientFlow.Admissible.SelfFactor
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.GaussianIteration
public import SinkhornGradientFlow.Flow.GridErrors
public import SinkhornGradientFlow.Flow.GridRounding
public import SinkhornGradientFlow.Flow.IterMoments
public import SinkhornGradientFlow.Flow.SampleDistance
public import SinkhornGradientFlow.Flow.SampleExcess
public import SinkhornGradientFlow.Flow.SampleMean
public import SinkhornGradientFlow.Flow.SampleTailBoth
public import SinkhornGradientFlow.Flow.SamplingEvent
public import SinkhornGradientFlow.Flow.StepContinuous
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.Flow.StepPath
public import SinkhornGradientFlow.Flow.StepVariance
public import SinkhornGradientFlow.Flow.TailLevels
public import SinkhornGradientFlow.Flow.UnitStepMain
public import SinkhornGradientFlow.Flow.UpdateLimit
public import SinkhornGradientFlow.Independent.CoarseEvents
public import SinkhornGradientFlow.Independent.EndErrorsB
public import SinkhornGradientFlow.Independent.EndRanks
public import SinkhornGradientFlow.Independent.InitialSteps
public import SinkhornGradientFlow.Independent.OrbitLimit
public import SinkhornGradientFlow.Independent.QuantileMixStatement
public import SinkhornGradientFlow.Independent.RankEstimate
public import SinkhornGradientFlow.Independent.SupportAtoms
public import SinkhornGradientFlow.Independent.UpdateAnalytic
public import SinkhornGradientFlow.Nested.RankWidth
public import SinkhornGradientFlow.Nested.RankWidthEnds
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Quantizer.CellMean
public import SinkhornGradientFlow.RankEstimate.CrossMean
public import SinkhornGradientFlow.RankEstimate.RowMoments
public import SinkhornGradientFlow.RankEstimate.RowTilt
public import SinkhornGradientFlow.RankEstimate.Rows
public import SinkhornGradientFlow.Scales.Excess
public import SinkhornGradientFlow.Scales.QuantileOrders
public import SinkhornGradientFlow.Scales.Translation
public import SinkhornGradientFlow.Terminal.Samples
public import SinkhornGradientFlow.Violation.EmpOuter
public import SinkhornGradientFlow.Violation.Out
public import SinkhornGradientFlow.Violation.RankSwap
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.Span

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
