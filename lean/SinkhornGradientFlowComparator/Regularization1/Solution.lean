module

public import SinkhornGradientFlow.Background.BandFactor
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.Background.MeshMain
public import SinkhornGradientFlow.Cooling.AverageDistance
public import SinkhornGradientFlow.Cooling.BlockPlan
public import SinkhornGradientFlow.Cooling.Cooling
public import SinkhornGradientFlow.Cooling.CrossMonotone
public import SinkhornGradientFlow.Cooling.Difference
public import SinkhornGradientFlow.Cooling.DistanceSplit
public import SinkhornGradientFlow.Cooling.LogUniqueness
public import SinkhornGradientFlow.Cooling.Moment
public import SinkhornGradientFlow.Cooling.Prescribed
public import SinkhornGradientFlow.Cooling.TruncatedEntropy
public import SinkhornGradientFlow.Cooling.Wellposed
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.AverageLimit
public import SinkhornGradientFlow.Flow.CrossIdentity
public import SinkhornGradientFlow.Flow.CrossTransport
public import SinkhornGradientFlow.Flow.EnergyRows
public import SinkhornGradientFlow.Flow.EnergyTexts
public import SinkhornGradientFlow.Flow.ExpPlan
public import SinkhornGradientFlow.Flow.FactorBounds
public import SinkhornGradientFlow.Flow.HeatDensity
public import SinkhornGradientFlow.Flow.HeatLaw
public import SinkhornGradientFlow.Flow.HeatPlans
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.MidDensity
public import SinkhornGradientFlow.Flow.MidTransport
public import SinkhornGradientFlow.Flow.MollifyClass
public import SinkhornGradientFlow.Flow.PotentialSpace
public import SinkhornGradientFlow.Flow.RowCurvature
public import SinkhornGradientFlow.Flow.RowMixtures
public import SinkhornGradientFlow.Flow.SeparatingTest
public import SinkhornGradientFlow.Flow.SharpRegularization
public import SinkhornGradientFlow.Flow.SingleTarget
public import SinkhornGradientFlow.Flow.SingleTexts
public import SinkhornGradientFlow.Flow.SiteMass
public import SinkhornGradientFlow.Flow.SmoothDistance
public import SinkhornGradientFlow.Flow.SmoothingScale
public import SinkhornGradientFlow.Flow.StationaryEnergy
public import SinkhornGradientFlow.Functional.Gaussian
public import SinkhornGradientFlow.GaussianTarget.CrossMean
public import SinkhornGradientFlow.Independent.CouplingCancellation
public import SinkhornGradientFlow.Independent.SincDefs
public import SinkhornGradientFlow.Independent.SincKernel
public import SinkhornGradientFlow.Independent.SincProduct
public import SinkhornGradientFlow.Independent.SmoothingInverse
public import SinkhornGradientFlow.Nested.BoundedOrbit
public import SinkhornGradientFlow.Nested.Factor
public import SinkhornGradientFlow.Nested.FixedThenDecreasing
public import SinkhornGradientFlow.Nested.IntroGaps
public import SinkhornGradientFlow.Nested.KeptMore
public import SinkhornGradientFlow.Nested.MeshAlong
public import SinkhornGradientFlow.Nested.MeshBasic
public import SinkhornGradientFlow.Nested.MeshTruncate
public import SinkhornGradientFlow.Nested.SupLimsup
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Scaling.LogCutoff
public import SinkhornGradientFlow.Strict.Cutoff

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
