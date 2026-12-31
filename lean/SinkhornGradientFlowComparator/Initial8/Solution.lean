module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Flow.StartFailureProved
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Independent.FormalEnergy
public import SinkhornGradientFlow.Independent.FormalSeries
public import SinkhornGradientFlow.Independent.FormalSinkhorn
public import SinkhornGradientFlow.Independent.MomentExpansion
public import SinkhornGradientFlow.Independent.MomentExpansionAlg
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Slow.Bregman
public import SinkhornGradientFlow.Slow.Decay
public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.Energy
public import SinkhornGradientFlow.Slow.Expansion
public import SinkhornGradientFlow.Slow.GradFlow
public import SinkhornGradientFlow.Slow.Initial
public import SinkhornGradientFlow.Slow.Rough
public import SinkhornGradientFlow.Slow.Sharp
public import SinkhornGradientFlow.Slow.Speed

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
