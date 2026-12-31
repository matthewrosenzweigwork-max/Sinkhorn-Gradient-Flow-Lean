module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Flow.Delay
public import SinkhornGradientFlow.Flow.Duhamel
public import SinkhornGradientFlow.Flow.EntropyFlow
public import SinkhornGradientFlow.Flow.FactorTravel
public import SinkhornGradientFlow.Flow.GaussianConvergence
public import SinkhornGradientFlow.Flow.GaussianEntropy
public import SinkhornGradientFlow.Flow.GaussianMain
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.MaximalVariance
public import SinkhornGradientFlow.Flow.MeanDivergence
public import SinkhornGradientFlow.Flow.ScalarDelay
public import SinkhornGradientFlow.Flow.TimeIntegral
public import SinkhornGradientFlow.Flow.TimeIntegralBounds
public import SinkhornGradientFlow.Flow.TimeIntegralFunctional
public import SinkhornGradientFlow.Flow.Travel
public import SinkhornGradientFlow.Flow.UpperRate
public import SinkhornGradientFlow.Functional.Gaussian
public import SinkhornGradientFlow.GaussianTarget.Bridge
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy
public import SinkhornGradientFlow.GaussianTarget.CrossMean
public import SinkhornGradientFlow.GaussianTarget.CrossSobolev
public import SinkhornGradientFlow.GaussianTarget.CrossSquare
public import SinkhornGradientFlow.GaussianTarget.DistanceIncrease
public import SinkhornGradientFlow.GaussianTarget.GaussianComparison
public import SinkhornGradientFlow.GaussianTarget.Midpoint
public import SinkhornGradientFlow.GaussianTarget.Optimality
public import SinkhornGradientFlow.GaussianTarget.Reference
public import SinkhornGradientFlow.GaussianTarget.RowDensity
public import SinkhornGradientFlow.GaussianTarget.SelfSquare
public import SinkhornGradientFlow.Inverse.FourierInverse
public import SinkhornGradientFlow.Nested.EntropyEscape
public import SinkhornGradientFlow.Nested.FactorCubes
public import SinkhornGradientFlow.Nested.FiniteSupport
public import SinkhornGradientFlow.Nested.FourierEnergy
public import SinkhornGradientFlow.Nested.GaussianMidpoint
public import SinkhornGradientFlow.Nested.HalvingTime
public import SinkhornGradientFlow.Nested.OscDensity
public import SinkhornGradientFlow.Nested.OscEstimates
public import SinkhornGradientFlow.Nested.StationaryCovariance
public import SinkhornGradientFlow.Nested.TargetComparison
public import SinkhornGradientFlow.Nested.TargetScore
public import SinkhornGradientFlow.Nested.UpperBoundSteps
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.GaussianKernel
public import SinkhornGradientFlow.Plans.OptimalPlan

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
