module

public import SinkhornGradientFlow.Background.ComplexWave
public import SinkhornGradientFlow.Background.CutEntire
public import SinkhornGradientFlow.Background.CutRowArray
public import SinkhornGradientFlow.Background.CutRowHigh
public import SinkhornGradientFlow.Background.FactorPair
public import SinkhornGradientFlow.Background.InwardZero
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.Background.TwoFactors
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Dense.Baire
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Dense.Concentration
public import SinkhornGradientFlow.Dense.EntropyTarget
public import SinkhornGradientFlow.Dense.Perturb
public import SinkhornGradientFlow.Flow.DisplacedCurvature
public import SinkhornGradientFlow.Flow.DisplacementInverse
public import SinkhornGradientFlow.Flow.StationaryDensity
public import SinkhornGradientFlow.Independent.CutRecursion
public import SinkhornGradientFlow.Independent.CutSecond
public import SinkhornGradientFlow.Linear.Diagonal
public import SinkhornGradientFlow.Linear.HilbertSchmidt
public import SinkhornGradientFlow.Linear.Linearization
public import SinkhornGradientFlow.Linear.LinearizationReal
public import SinkhornGradientFlow.Linear.Operators
public import SinkhornGradientFlow.Linear.ScoreParts
public import SinkhornGradientFlow.Linear.Semigroup
public import SinkhornGradientFlow.Linear.ShortFlow
public import SinkhornGradientFlow.Linear.Stability
public import SinkhornGradientFlow.Linear.TestGradients
public import SinkhornGradientFlow.Linear.ZeroMeans
public import SinkhornGradientFlow.Nested.CompressionSteps
public import SinkhornGradientFlow.Nested.FiniteSupport
public import SinkhornGradientFlow.Nested.FirstVariation
public import SinkhornGradientFlow.Nested.IntroGaps
public import SinkhornGradientFlow.Nested.LinearizedComparison
public import SinkhornGradientFlow.Nested.LinearizedEigenbasis
public import SinkhornGradientFlow.Nested.LinearizedInjective
public import SinkhornGradientFlow.Nested.LinearizedUnique
public import SinkhornGradientFlow.Nested.PlanGain
public import SinkhornGradientFlow.Nested.RowEntropy
public import SinkhornGradientFlow.Nested.SiteCount
public import SinkhornGradientFlow.Nested.StationaryCovariance
public import SinkhornGradientFlow.Nested.TargetMinimiser
public import SinkhornGradientFlow.Nested.TransferSteps
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Tilt
public import SinkhornGradientFlow.Ranges.Choice
public import SinkhornGradientFlow.Scaling.CutoffLimit
public import SinkhornGradientFlow.Scaling.CutoffOutside
public import SinkhornGradientFlow.Scaling.Existence
public import SinkhornGradientFlow.Scaling.LogCutoff
public import SinkhornGradientFlow.Scaling.Smoothing
public import SinkhornGradientFlow.Scaling.Solution
public import SinkhornGradientFlow.Strict.Closeness
public import SinkhornGradientFlow.Strict.RowPotential
public import SinkhornGradientFlow.Strict.TargetBounds
public import SinkhornGradientFlow.Strict.UnboundedSupport
public import SinkhornGradientFlow.Strip.Boxes
public import SinkhornGradientFlow.Strip.CutoffStep

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
