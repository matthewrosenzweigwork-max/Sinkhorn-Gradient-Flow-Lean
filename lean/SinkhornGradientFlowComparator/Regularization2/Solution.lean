module

public import SinkhornGradientFlow.Background.BandFactor
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.Kernel
public import SinkhornGradientFlow.Background.Mesh
public import SinkhornGradientFlow.Background.MeshLinear
public import SinkhornGradientFlow.Background.Poisson
public import SinkhornGradientFlow.Background.UniformExterior
public import SinkhornGradientFlow.Cooling.Action
public import SinkhornGradientFlow.Cooling.CostMonotone
public import SinkhornGradientFlow.Cooling.Delayed
public import SinkhornGradientFlow.Cooling.Envelope
public import SinkhornGradientFlow.Cooling.Grid
public import SinkhornGradientFlow.Cooling.LimitCurve
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Flow.CrossIdentity
public import SinkhornGradientFlow.Flow.CrossTransport
public import SinkhornGradientFlow.Flow.DenseTargets
public import SinkhornGradientFlow.Flow.EnergyRows
public import SinkhornGradientFlow.Flow.EnergyTexts
public import SinkhornGradientFlow.Flow.FactorBounds
public import SinkhornGradientFlow.Flow.HeatLaw
public import SinkhornGradientFlow.Flow.HeatPlans
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.LimitEnergy
public import SinkhornGradientFlow.Flow.MeshRate
public import SinkhornGradientFlow.Flow.MidDensity
public import SinkhornGradientFlow.Flow.MidFisher
public import SinkhornGradientFlow.Flow.MidTransport
public import SinkhornGradientFlow.Flow.MollifyClass
public import SinkhornGradientFlow.Flow.PlanSquares
public import SinkhornGradientFlow.Flow.PotentialSpace
public import SinkhornGradientFlow.Flow.RowEntropy
public import SinkhornGradientFlow.Flow.SmoothBound
public import SinkhornGradientFlow.Flow.StationaryEnergy
public import SinkhornGradientFlow.GaussianTarget.CrossMean
public import SinkhornGradientFlow.GaussianTarget.Midpoint
public import SinkhornGradientFlow.Independent.SmoothingKernel
public import SinkhornGradientFlow.Independent.SmoothingProduct
public import SinkhornGradientFlow.Nested.CostRows
public import SinkhornGradientFlow.Nested.MeshArray
public import SinkhornGradientFlow.Nested.MeshBasic
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import SinkhornGradientFlow.Plans.RowLaw
public import SinkhornGradientFlow.Plans.Step

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
