module

public import SinkhornGradientFlow.Comparison.DeterminantComparison
public import SinkhornGradientFlow.Comparison.ListCompare
public import SinkhornGradientFlow.Comparison.MeshCompare
public import SinkhornGradientFlow.Comparison.StepTail
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.Empirical.EnergyGradient
public import SinkhornGradientFlow.Flow.MaximalVariance
public import SinkhornGradientFlow.Independent.BridgeDefs
public import SinkhornGradientFlow.Independent.BridgeSplit
public import SinkhornGradientFlow.Independent.BridgeTiltedMain
public import SinkhornGradientFlow.Independent.DerivLog
public import SinkhornGradientFlow.Independent.GridLattice
public import SinkhornGradientFlow.Independent.KarlinMcGregor
public import SinkhornGradientFlow.Independent.NonAnalyticStatement
public import SinkhornGradientFlow.Independent.OneTime
public import SinkhornGradientFlow.Nested.ParticleEnergy
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Ranks.LimitSet
public import SinkhornGradientFlow.Terminal.FiniteLength
public import SinkhornGradientFlow.Terminal.Limit
public import SinkhornGradientFlow.Terminal.OneLabel
public import SinkhornGradientFlow.Terminal.Orbits
public import SinkhornGradientFlow.Terminal.Order
public import SinkhornGradientFlow.Terminal.Samples
public import SinkhornGradientFlow.Terminal.Scaled
public import SinkhornGradientFlow.Terminal.TerminalLine

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
