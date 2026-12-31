module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Empirical.ConditionalCovariance
public import SinkhornGradientFlow.Empirical.Descent
public import SinkhornGradientFlow.Flow.ChangeTarget
public import SinkhornGradientFlow.Flow.Characteristic
public import SinkhornGradientFlow.Flow.CharacteristicFlow
public import SinkhornGradientFlow.Flow.ConditionalMeanL2
public import SinkhornGradientFlow.Flow.CrossRow
public import SinkhornGradientFlow.Flow.Duhamel
public import SinkhornGradientFlow.Flow.Energy
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.Flow.MaximalVariance
public import SinkhornGradientFlow.Flow.MeanDivergence
public import SinkhornGradientFlow.Flow.MeanMotion
public import SinkhornGradientFlow.Flow.PlanLimit
public import SinkhornGradientFlow.Flow.RowCov
public import SinkhornGradientFlow.Flow.RowIntegrals
public import SinkhornGradientFlow.Flow.Selection
public import SinkhornGradientFlow.Flow.StationaryDensity
public import SinkhornGradientFlow.Flow.TestTracking
public import SinkhornGradientFlow.Flow.TransferredCoupling
public import SinkhornGradientFlow.Flow.Wellposed
public import SinkhornGradientFlow.Foundation.WassersteinDistance
public import SinkhornGradientFlow.Functional.Moments
public import SinkhornGradientFlow.Line.LogStepSpace
public import SinkhornGradientFlow.Line.LogStepStatement
public import SinkhornGradientFlow.Line.NecessaryLog
public import SinkhornGradientFlow.Nested.CostRows
public import SinkhornGradientFlow.Nested.Factor
public import SinkhornGradientFlow.Nested.FactorCubes
public import SinkhornGradientFlow.Nested.IntroGaps
public import SinkhornGradientFlow.Nested.KernelBound
public import SinkhornGradientFlow.Nested.LabelPlans
public import SinkhornGradientFlow.Nested.LocalRow
public import SinkhornGradientFlow.Nested.MeanRows
public import SinkhornGradientFlow.Nested.ParticleEnergy
public import SinkhornGradientFlow.Nested.RowEstimates
public import SinkhornGradientFlow.Nested.Samples
public import SinkhornGradientFlow.Nested.TargetMinimiser
public import SinkhornGradientFlow.Nested.Trim
public import SinkhornGradientFlow.Plans.BasePoint
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.GaussianKernel
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import SinkhornGradientFlow.Plans.Payoff
public import SinkhornGradientFlow.Plans.SelfFactor
public import SinkhornGradientFlow.Plans.SelfPlan
public import SinkhornGradientFlow.Plans.Step

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
