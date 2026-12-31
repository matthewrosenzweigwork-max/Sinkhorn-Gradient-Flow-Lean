module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Flow.EntropyFlow
public import SinkhornGradientFlow.Flow.GaussianMain
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.Flow.ProductFlow
public import SinkhornGradientFlow.Flow.ProductOptimalPlan
public import SinkhornGradientFlow.Flow.ProductPlan
public import SinkhornGradientFlow.Flow.ProductTarget
public import SinkhornGradientFlow.Flow.TimeIntegralBounds
public import SinkhornGradientFlow.Flow.TimeIntegralFunctional
public import SinkhornGradientFlow.GaussianTarget.Bridge
public import SinkhornGradientFlow.GaussianTarget.BridgeDensity
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy
public import SinkhornGradientFlow.GaussianTarget.CrossSobolev
public import SinkhornGradientFlow.GaussianTarget.Midpoint
public import SinkhornGradientFlow.GaussianTarget.PlanMoments
public import SinkhornGradientFlow.GaussianTarget.Reference
public import SinkhornGradientFlow.GaussianTarget.RowDensity
public import SinkhornGradientFlow.GaussianTarget.SelfEntropy
public import SinkhornGradientFlow.GaussianTarget.SelfSquare
public import SinkhornGradientFlow.Nested.DelayDensityBounds
public import SinkhornGradientFlow.Nested.DelayPerturbation
public import SinkhornGradientFlow.Nested.GaussianMidpoint
public import SinkhornGradientFlow.Nested.MiddleRows
public import SinkhornGradientFlow.Nested.ScalarDelayDensity
public import SinkhornGradientFlow.Nested.TargetComparison
public import SinkhornGradientFlow.Nested.TargetScore
public import SinkhornGradientFlow.Nested.TargetTime
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Moments
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
