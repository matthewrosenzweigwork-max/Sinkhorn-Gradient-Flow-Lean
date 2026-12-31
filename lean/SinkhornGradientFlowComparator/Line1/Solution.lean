module

public import SinkhornGradientFlow.Comparison.HeatSemigroup
public import SinkhornGradientFlow.Comparison.RepeatedLimit
public import SinkhornGradientFlow.Comparison.StepTail
public import SinkhornGradientFlow.Comparison.StrictLists
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.Determinants.DividedDifference
public import SinkhornGradientFlow.Determinants.RepeatedEntries
public import SinkhornGradientFlow.Determinants.RepeatedExponential
public import SinkhornGradientFlow.Determinants.ZeroCount
public import SinkhornGradientFlow.Empirical.EnergyGradient
public import SinkhornGradientFlow.Flow.Field
public import SinkhornGradientFlow.Independent.BridgeDefs
public import SinkhornGradientFlow.Independent.BridgeFreeTail
public import SinkhornGradientFlow.Independent.BridgeStart
public import SinkhornGradientFlow.Independent.BridgeTiltedTail
public import SinkhornGradientFlow.Independent.Coalescing
public import SinkhornGradientFlow.Independent.CountDifference
public import SinkhornGradientFlow.Independent.Endpoint
public import SinkhornGradientFlow.Independent.GapProbability
public import SinkhornGradientFlow.Independent.HeatEquation
public import SinkhornGradientFlow.Independent.HermiteDensity
public import SinkhornGradientFlow.Independent.MeshLimit
public import SinkhornGradientFlow.Independent.OneTime
public import SinkhornGradientFlow.Interval.Cofactor
public import SinkhornGradientFlow.Interval.ColumnFormula
public import SinkhornGradientFlow.Interval.ColumnUniform
public import SinkhornGradientFlow.Interval.ExpPolyBound
public import SinkhornGradientFlow.Interval.Expanding
public import SinkhornGradientFlow.Interval.ExpandingAtom
public import SinkhornGradientFlow.Interval.FiniteSign
public import SinkhornGradientFlow.Interval.IntervalClaims
public import SinkhornGradientFlow.Interval.IntervalEstimate
public import SinkhornGradientFlow.Interval.KernelFormula
public import SinkhornGradientFlow.Interval.KernelRegular
public import SinkhornGradientFlow.Interval.SelfTail
public import SinkhornGradientFlow.Interval.SiteEstimates
public import SinkhornGradientFlow.Interval.SiteFactors
public import SinkhornGradientFlow.Interval.SiteSetup
public import SinkhornGradientFlow.Interval.Sites
public import SinkhornGradientFlow.Interval.TupleDet
public import SinkhornGradientFlow.Nested.QuantileCollision
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Ranks.LineLimit
public import SinkhornGradientFlow.Ranks.QuantileMap
public import SinkhornGradientFlow.Ranks.RankAtom
public import SinkhornGradientFlow.Stationary.PotentialBounds
public import SinkhornGradientFlow.Terminal.Limit
public import SinkhornGradientFlow.Terminal.Moment
public import SinkhornGradientFlow.Terminal.Scaled

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
