module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Empirical.AnalyticEnergy
public import SinkhornGradientFlow.Empirical.AnalyticPotentials
public import SinkhornGradientFlow.Empirical.FiniteSystem
public import SinkhornGradientFlow.Empirical.OptimalTable
public import SinkhornGradientFlow.Empirical.SelfSystem
public import SinkhornGradientFlow.Empirical.SubGaussian
public import SinkhornGradientFlow.Empirical.WeightedPoints
public import SinkhornGradientFlow.Flow.Characteristic
public import SinkhornGradientFlow.Flow.Consistency
public import SinkhornGradientFlow.Flow.Duhamel
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Flow.Energy
public import SinkhornGradientFlow.Flow.ExpPlan
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.SelfHessian
public import SinkhornGradientFlow.Flow.Support
public import SinkhornGradientFlow.Flow.Tracking
public import SinkhornGradientFlow.Flow.TrackingMain
public import SinkhornGradientFlow.Line.CrossShift
public import SinkhornGradientFlow.Line.GaussianLine
public import SinkhornGradientFlow.Line.Separation
public import SinkhornGradientFlow.Line.Slope
public import SinkhornGradientFlow.Line.Tilted
public import SinkhornGradientFlow.Line.TwoSite
public import SinkhornGradientFlow.Line.TwoSiteEnergy
public import SinkhornGradientFlow.Nested.IntroGaps
public import SinkhornGradientFlow.Nested.LabelPlans
public import SinkhornGradientFlow.Nested.Observation
public import SinkhornGradientFlow.Nested.SampleRows
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.MeansConverge
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.Step

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
