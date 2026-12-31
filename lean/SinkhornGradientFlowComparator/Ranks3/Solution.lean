module

public import SinkhornGradientFlow.Admissible.Dense
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Admissible.Reflect
public import SinkhornGradientFlow.Admissible.SelfFactor
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.GaussPairText
public import SinkhornGradientFlow.Flow.Isometry
public import SinkhornGradientFlow.Flow.IterMoments
public import SinkhornGradientFlow.Flow.PrefixEvent
public import SinkhornGradientFlow.Flow.UnitStepMain
public import SinkhornGradientFlow.Independent.LooseCells
public import SinkhornGradientFlow.Independent.LooseClass
public import SinkhornGradientFlow.Independent.LooseCross
public import SinkhornGradientFlow.Independent.LooseCuts
public import SinkhornGradientFlow.Independent.LooseData
public import SinkhornGradientFlow.Independent.LooseLocal
public import SinkhornGradientFlow.Independent.LooseMills
public import SinkhornGradientFlow.Independent.LoosePartition
public import SinkhornGradientFlow.Independent.LooseQuantile
public import SinkhornGradientFlow.Independent.LooseRow
public import SinkhornGradientFlow.Independent.LooseSecant
public import SinkhornGradientFlow.Independent.LooseTranslation
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Quantizer.CellMean
public import SinkhornGradientFlow.Quantizer.Lloyd
public import SinkhornGradientFlow.Quantizer.MovingCuts
public import SinkhornGradientFlow.Quantizer.Residuals
public import SinkhornGradientFlow.RankEstimate.LogConcaveLine
public import SinkhornGradientFlow.RankEstimate.RowMoments
public import SinkhornGradientFlow.Scales.CellOsc
public import SinkhornGradientFlow.Scales.Potential
public import SinkhornGradientFlow.Violation.BarrierEvent
public import SinkhornGradientFlow.Violation.BarrierFar
public import SinkhornGradientFlow.Violation.BarrierProof
public import SinkhornGradientFlow.Violation.ChainBasic
public import SinkhornGradientFlow.Violation.CrossFar
public import SinkhornGradientFlow.Violation.CrossTail
public import SinkhornGradientFlow.Violation.EmpOuter
public import SinkhornGradientFlow.Violation.MainBranch
public import SinkhornGradientFlow.Violation.MassBeyond
public import SinkhornGradientFlow.Violation.Packet
public import SinkhornGradientFlow.Violation.SampleAverage
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.SignedMoment
public import SinkhornGradientFlow.Violation.TailEvent
public import SinkhornGradientFlow.Violation.TailGap

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
