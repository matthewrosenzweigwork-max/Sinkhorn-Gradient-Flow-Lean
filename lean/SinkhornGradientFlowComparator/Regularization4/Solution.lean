module

public import SinkhornGradientFlow.Background.ArrayBounds
public import SinkhornGradientFlow.Background.ArrayFactors
public import SinkhornGradientFlow.Background.ArrayFamily
public import SinkhornGradientFlow.Background.ArrayFourier
public import SinkhornGradientFlow.Background.ArrayLaws
public import SinkhornGradientFlow.Background.ArrayNodes
public import SinkhornGradientFlow.Background.ArrayScale
public import SinkhornGradientFlow.Background.BackgroundDensity
public import SinkhornGradientFlow.Background.BandFactor
public import SinkhornGradientFlow.Background.CorrFamily
public import SinkhornGradientFlow.Background.Correction
public import SinkhornGradientFlow.Background.GoodScale
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.Background.LogFactor
public import SinkhornGradientFlow.Background.LogRatio
public import SinkhornGradientFlow.Background.MeshMain
public import SinkhornGradientFlow.Background.MeshSpec
public import SinkhornGradientFlow.Background.Poisson
public import SinkhornGradientFlow.Background.RateJets
public import SinkhornGradientFlow.Background.Rates
public import SinkhornGradientFlow.Background.Residual
public import SinkhornGradientFlow.Background.ResidualBound
public import SinkhornGradientFlow.Background.ResidualFamily
public import SinkhornGradientFlow.Background.SiteSum
public import SinkhornGradientFlow.Background.Spec
public import SinkhornGradientFlow.Background.SpecExists
public import SinkhornGradientFlow.Background.VarFactors
public import SinkhornGradientFlow.Background.VarGood
public import SinkhornGradientFlow.Background.VarLog
public import SinkhornGradientFlow.Background.VarResidual
public import SinkhornGradientFlow.Background.VarSpec
public import SinkhornGradientFlow.Background.Wave
public import SinkhornGradientFlow.Background.WaveHeat
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.SharpRegularization
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
