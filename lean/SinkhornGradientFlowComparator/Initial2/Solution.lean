module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.AnisoRatio
public import SinkhornGradientFlow.Flow.ClipVelocity
public import SinkhornGradientFlow.Flow.CurveTube
public import SinkhornGradientFlow.Flow.EndClip
public import SinkhornGradientFlow.Flow.EntropyFlow
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.RawGap
public import SinkhornGradientFlow.Flow.StartDefs
public import SinkhornGradientFlow.Flow.StartFailure
public import SinkhornGradientFlow.Flow.StartFailureProved
public import SinkhornGradientFlow.Flow.StartSingle
public import SinkhornGradientFlow.Flow.Tracking
public import SinkhornGradientFlow.Flow.TubeMass
public import SinkhornGradientFlow.GaussianTarget.Midpoint
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Independent.StartComparison
public import SinkhornGradientFlow.Independent.StartTextDefs
public import SinkhornGradientFlow.Independent.ValueFormula
public import SinkhornGradientFlow.Independent.ValueVariation
public import SinkhornGradientFlow.Iteration.CrossRow
public import SinkhornGradientFlow.Iteration.Descent
public import SinkhornGradientFlow.Iteration.Discard
public import SinkhornGradientFlow.Iteration.DivAverage
public import SinkhornGradientFlow.Iteration.DivProduct
public import SinkhornGradientFlow.Iteration.IterMap
public import SinkhornGradientFlow.Iteration.LogDet
public import SinkhornGradientFlow.Iteration.MidRow
public import SinkhornGradientFlow.Iteration.RestrictedEntropy
public import SinkhornGradientFlow.Iteration.RestrictedEntropyFinite
public import SinkhornGradientFlow.Iteration.Retained
public import SinkhornGradientFlow.Iteration.RowBounds
public import SinkhornGradientFlow.Iteration.SelfChange
public import SinkhornGradientFlow.Iteration.SelfMean
public import SinkhornGradientFlow.Iteration.Speed
public import SinkhornGradientFlow.Linear.SelfKernel
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.SelfPlan
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Strict.RowPotential

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
