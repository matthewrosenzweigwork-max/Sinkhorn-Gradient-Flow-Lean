module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.TinyDistance
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Independent.StartBounds
public import SinkhornGradientFlow.Independent.StartEarly
public import SinkhornGradientFlow.Independent.StartInt
public import SinkhornGradientFlow.Independent.StartLimit
public import SinkhornGradientFlow.Independent.StartProp
public import SinkhornGradientFlow.Independent.StartRatio
public import SinkhornGradientFlow.Independent.StartScalar
public import SinkhornGradientFlow.Independent.StartSelf
public import SinkhornGradientFlow.Independent.StartSpeed
public import SinkhornGradientFlow.Independent.StartTextDefs
public import SinkhornGradientFlow.Independent.StartTruncB
public import SinkhornGradientFlow.Iteration.CrossRow
public import SinkhornGradientFlow.Iteration.DefectAverage
public import SinkhornGradientFlow.Iteration.DefectSum
public import SinkhornGradientFlow.Iteration.FactorCoord
public import SinkhornGradientFlow.Iteration.FactorStep
public import SinkhornGradientFlow.Iteration.Factors
public import SinkhornGradientFlow.Iteration.FisherBound
public import SinkhornGradientFlow.Iteration.IterMap
public import SinkhornGradientFlow.Iteration.IterationDefect
public import SinkhornGradientFlow.Iteration.LocalBounds
public import SinkhornGradientFlow.Iteration.LogDet
public import SinkhornGradientFlow.Iteration.Order
public import SinkhornGradientFlow.Iteration.Retained
public import SinkhornGradientFlow.Iteration.RetainedSet
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Strict.MomentCompact

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
