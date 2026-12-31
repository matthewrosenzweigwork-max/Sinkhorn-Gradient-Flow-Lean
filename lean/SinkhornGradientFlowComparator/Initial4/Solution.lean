module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Independent.ArrayCodeArray
public import SinkhornGradientFlow.Independent.CodeTarget
public import SinkhornGradientFlow.Independent.FastOrbit
public import SinkhornGradientFlow.Independent.MomentExpansionThm
public import SinkhornGradientFlow.Independent.StartApprox
public import SinkhornGradientFlow.Independent.StartEnd
public import SinkhornGradientFlow.Independent.StartPerturb
public import SinkhornGradientFlow.Independent.StartPlanC
public import SinkhornGradientFlow.Independent.StartPlanD
public import SinkhornGradientFlow.Independent.StartResidual
public import SinkhornGradientFlow.Independent.StartResponse
public import SinkhornGradientFlow.Independent.StartRows
public import SinkhornGradientFlow.Independent.StartTextDefs
public import SinkhornGradientFlow.Independent.StartTilted
public import SinkhornGradientFlow.Independent.StartupFinal
public import SinkhornGradientFlow.Independent.TargetCond
public import SinkhornGradientFlow.Iteration.Order
public import SinkhornGradientFlow.Plans.ConditionalMean

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
