module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Flow.StartFailureProved
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Slow.Approach
public import SinkhornGradientFlow.Slow.Constraint
public import SinkhornGradientFlow.Slow.CurveField
public import SinkhornGradientFlow.Slow.DampedField
public import SinkhornGradientFlow.Slow.DampedMain
public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.FirstContact
public import SinkhornGradientFlow.Slow.Initial
public import SinkhornGradientFlow.Slow.IntegralEq
public import SinkhornGradientFlow.Slow.LabelDecay
public import SinkhornGradientFlow.Slow.LateMain
public import SinkhornGradientFlow.Slow.LinearDecay
public import SinkhornGradientFlow.Slow.MakeRun
public import SinkhornGradientFlow.Slow.NoContact
public import SinkhornGradientFlow.Slow.SignalSplit
public import SinkhornGradientFlow.Slow.Tracking
public import SinkhornGradientFlow.Slow.ZeroMean

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
