module

public import SinkhornGradientFlow.Admissible.Big
public import SinkhornGradientFlow.Admissible.Close
public import SinkhornGradientFlow.Admissible.Dense
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Admissible.SelfFactor
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.Flow.UnitStepMain
public import SinkhornGradientFlow.Independent.EndErrorsB
public import SinkhornGradientFlow.Independent.LooseClass
public import SinkhornGradientFlow.Independent.LooseLocal
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.RankEstimate.RowMoments
public import SinkhornGradientFlow.Violation.Backward
public import SinkhornGradientFlow.Violation.BranchMap
public import SinkhornGradientFlow.Violation.CentreBranch
public import SinkhornGradientFlow.Violation.Chain
public import SinkhornGradientFlow.Violation.ChainStats
public import SinkhornGradientFlow.Violation.Comparable
public import SinkhornGradientFlow.Violation.ConstantOrder
public import SinkhornGradientFlow.Violation.Distance
public import SinkhornGradientFlow.Violation.Excluded
public import SinkhornGradientFlow.Violation.Far
public import SinkhornGradientFlow.Violation.FarStats
public import SinkhornGradientFlow.Violation.FinePlus
public import SinkhornGradientFlow.Violation.LongForward
public import SinkhornGradientFlow.Violation.MainBranch
public import SinkhornGradientFlow.Violation.NoSecond
public import SinkhornGradientFlow.Violation.OtherSide
public import SinkhornGradientFlow.Violation.Out
public import SinkhornGradientFlow.Violation.Packet
public import SinkhornGradientFlow.Violation.RemoteSetting
public import SinkhornGradientFlow.Violation.Sample
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.Shortfall
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.Violation.TargetRank
public import SinkhornGradientFlow.Violation.Wedge

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
