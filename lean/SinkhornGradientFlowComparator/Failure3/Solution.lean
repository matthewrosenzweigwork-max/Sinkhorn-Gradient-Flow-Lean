module

public import SinkhornGradientFlow.Background.ComplexWave
public import SinkhornGradientFlow.Background.FactorPair
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Dense.EntropyTarget
public import SinkhornGradientFlow.Dense.MixtureInitial
public import SinkhornGradientFlow.Empirical.WeightedPoints
public import SinkhornGradientFlow.Flow.DisplacedMeanEntropy
public import SinkhornGradientFlow.Independent.DilationStatement
public import SinkhornGradientFlow.Linear.Average
public import SinkhornGradientFlow.Linear.Clauses
public import SinkhornGradientFlow.Linear.Diagonal
public import SinkhornGradientFlow.Linear.Directional
public import SinkhornGradientFlow.Linear.DirectionalLimit
public import SinkhornGradientFlow.Linear.Generator
public import SinkhornGradientFlow.Linear.HilbertSchmidt
public import SinkhornGradientFlow.Linear.LabelField
public import SinkhornGradientFlow.Linear.Parts
public import SinkhornGradientFlow.Linear.SelfKernel
public import SinkhornGradientFlow.Linear.ShortFlow
public import SinkhornGradientFlow.Linear.Sign
public import SinkhornGradientFlow.Linear.TestGradients
public import SinkhornGradientFlow.Linear.ZeroMeans
public import SinkhornGradientFlow.Linear.ZeroMeansDense
public import SinkhornGradientFlow.Nested.CenterVelocitySmooth
public import SinkhornGradientFlow.Nested.DisplacedPlan
public import SinkhornGradientFlow.Nested.FactorPlans
public import SinkhornGradientFlow.Nested.LimitIdentification
public import SinkhornGradientFlow.Nested.LinearizedComparison
public import SinkhornGradientFlow.Nested.LinearizedInverse
public import SinkhornGradientFlow.Nested.LinearizedUnique
public import SinkhornGradientFlow.Nested.PlanExpansion
public import SinkhornGradientFlow.Nested.PlanGain
public import SinkhornGradientFlow.Nested.PlanGainUpper
public import SinkhornGradientFlow.Nested.RowPotential
public import SinkhornGradientFlow.Nested.StrictCenters
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.Tilt
public import SinkhornGradientFlow.Scaling.Smoothing
public import SinkhornGradientFlow.Strict.BallCounterexample
public import SinkhornGradientFlow.Strict.CenterOperator
public import SinkhornGradientFlow.Strict.Compression
public import SinkhornGradientFlow.Strict.Labels
public import SinkhornGradientFlow.Strict.RowPotential
public import SinkhornGradientFlow.Strict.StabilityUnderForcing
public import SinkhornGradientFlow.Strip.Boxes

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
