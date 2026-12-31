module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.BlockDensity
public import SinkhornGradientFlow.Flow.CurveTube
public import SinkhornGradientFlow.Flow.DistLogRatio
public import SinkhornGradientFlow.Flow.EntropyFlow
public import SinkhornGradientFlow.Flow.FlowDilation
public import SinkhornGradientFlow.Flow.FourthMoment
public import SinkhornGradientFlow.Flow.IterateBefore
public import SinkhornGradientFlow.Flow.IterateTail
public import SinkhornGradientFlow.Flow.NearTarget
public import SinkhornGradientFlow.Flow.OneIndexSteps
public import SinkhornGradientFlow.Flow.OrbitCurve
public import SinkhornGradientFlow.Flow.PositionsContinuous
public import SinkhornGradientFlow.Flow.StartFailureProved
public import SinkhornGradientFlow.Flow.StartTests
public import SinkhornGradientFlow.Flow.TestTracking
public import SinkhornGradientFlow.Flow.VelocityLaw
public import SinkhornGradientFlow.Independent.CodeQuadratureStatement
public import SinkhornGradientFlow.Independent.FastProdLaw
public import SinkhornGradientFlow.Independent.StartField
public import SinkhornGradientFlow.Independent.StartGain
public import SinkhornGradientFlow.Independent.StartGauss
public import SinkhornGradientFlow.Independent.StartGaussTrunc
public import SinkhornGradientFlow.Independent.StartHerm
public import SinkhornGradientFlow.Independent.StartProductLaw
public import SinkhornGradientFlow.Independent.StartRowMeans
public import SinkhornGradientFlow.Independent.StartSmooth
public import SinkhornGradientFlow.Independent.StartTextDefs
public import SinkhornGradientFlow.Independent.TransferRows
public import SinkhornGradientFlow.Iteration.CommonMoment
public import SinkhornGradientFlow.Iteration.DefectAverage
public import SinkhornGradientFlow.Iteration.Discard
public import SinkhornGradientFlow.Iteration.Exclusion
public import SinkhornGradientFlow.Iteration.FactorCoord
public import SinkhornGradientFlow.Iteration.FactorStep
public import SinkhornGradientFlow.Iteration.Growth
public import SinkhornGradientFlow.Iteration.Indices
public import SinkhornGradientFlow.Iteration.InitialRank
public import SinkhornGradientFlow.Iteration.IterMap
public import SinkhornGradientFlow.Iteration.LateIndex
public import SinkhornGradientFlow.Iteration.LogDet
public import SinkhornGradientFlow.Iteration.Order
public import SinkhornGradientFlow.Iteration.RestrictedEntropyFinite
public import SinkhornGradientFlow.Nested.DelayMatched
public import SinkhornGradientFlow.Nested.LineMatched
public import SinkhornGradientFlow.Nested.LocalExistence
public import SinkhornGradientFlow.Nested.TargetScore
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Slow.DecayKernel
public import SinkhornGradientFlow.Slow.PowerMoments
public import SinkhornGradientFlow.Strict.MomentCompact

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
