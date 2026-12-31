module

public import SinkhornGradientFlow.Background.BackgroundDensity
public import SinkhornGradientFlow.Background.BackgroundExists
public import SinkhornGradientFlow.Background.BackgroundFactors
public import SinkhornGradientFlow.Background.BackgroundMain
public import SinkhornGradientFlow.Background.ComplexDensity
public import SinkhornGradientFlow.Background.ComplexMain
public import SinkhornGradientFlow.Background.ComplexWave
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.CutEntire
public import SinkhornGradientFlow.Background.CutLawC
public import SinkhornGradientFlow.Background.CutRowArray
public import SinkhornGradientFlow.Background.FactorPair
public import SinkhornGradientFlow.Background.FactorVelocity
public import SinkhornGradientFlow.Background.FirstDisplacement
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.Background.OrderAttained
public import SinkhornGradientFlow.Background.Poisson
public import SinkhornGradientFlow.Background.Residual
public import SinkhornGradientFlow.Background.ResidualBound
public import SinkhornGradientFlow.Background.ResidualFamily
public import SinkhornGradientFlow.Background.SiteSum
public import SinkhornGradientFlow.Background.SpecExists
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Dense.Approx
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Dense.Concentration
public import SinkhornGradientFlow.Dense.GenericFailure
public import SinkhornGradientFlow.Dense.OpenFamily
public import SinkhornGradientFlow.Generic.FailBall
public import SinkhornGradientFlow.Generic.FailureNearGaussian
public import SinkhornGradientFlow.Generic.LogRatio
public import SinkhornGradientFlow.Independent.InterpSites
public import SinkhornGradientFlow.Independent.InterpolationAssembly
public import SinkhornGradientFlow.Independent.TorusCubature
public import SinkhornGradientFlow.Nested.FactorPlans
public import SinkhornGradientFlow.Nested.TransferSteps
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Plans.Tilt
public import SinkhornGradientFlow.Ranges.Choice
public import SinkhornGradientFlow.Ranges.CubatureProd
public import SinkhornGradientFlow.Ranges.ProductCubature
public import SinkhornGradientFlow.Scaling.BandLimitedApprox
public import SinkhornGradientFlow.Scaling.SelfLocalization
public import SinkhornGradientFlow.Scaling.Smoothing
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Strip.Boxes
public import SinkhornGradientFlow.Strip.OneTarget

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
