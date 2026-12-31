module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Flow.EndHypotheses
public import SinkhornGradientFlow.Flow.FlowStage
public import SinkhornGradientFlow.Flow.PerturbedDefs
public import SinkhornGradientFlow.Flow.StartFailureProved
public import SinkhornGradientFlow.Flow.StartStage
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
