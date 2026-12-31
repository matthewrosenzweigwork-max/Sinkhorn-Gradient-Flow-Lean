module

public import SinkhornGradientFlow.Background.ComplexDensity
public import SinkhornGradientFlow.Background.ComplexWave
public import SinkhornGradientFlow.Background.CutData
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.CutEntire
public import SinkhornGradientFlow.Background.CutLawC
public import SinkhornGradientFlow.Background.CutMarginals
public import SinkhornGradientFlow.Background.CutQuotientC
public import SinkhornGradientFlow.Background.CutRateC
public import SinkhornGradientFlow.Background.CutRowTrunc
public import SinkhornGradientFlow.Background.CutScale
public import SinkhornGradientFlow.Background.CutSumsC
public import SinkhornGradientFlow.Background.CutTargetC
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Independent.CubatureCertificate
public import SinkhornGradientFlow.Independent.CubatureData5
public import SinkhornGradientFlow.Independent.CubatureFive
public import SinkhornGradientFlow.Independent.CutRatio
public import SinkhornGradientFlow.Independent.CutRatioSites
public import SinkhornGradientFlow.Independent.CutTarget
public import SinkhornGradientFlow.Independent.CutTargetLog
public import SinkhornGradientFlow.Linear.Average
public import SinkhornGradientFlow.Linear.Diagonal
public import SinkhornGradientFlow.Linear.Directional
public import SinkhornGradientFlow.Linear.LabelField
public import SinkhornGradientFlow.Linear.MarginalEquations
public import SinkhornGradientFlow.Linear.SelfKernel
public import SinkhornGradientFlow.Linear.ShortFlow
public import SinkhornGradientFlow.Linear.TestGradients
public import SinkhornGradientFlow.Nested.LimitIdentification
public import SinkhornGradientFlow.Nested.LinearizedComparison
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Strict.RowPotential
public import SinkhornGradientFlow.Strip.Boxes

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
