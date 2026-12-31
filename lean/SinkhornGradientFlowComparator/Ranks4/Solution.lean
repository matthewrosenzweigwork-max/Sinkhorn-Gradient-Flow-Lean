module

public import SinkhornGradientFlow.Admissible.Big
public import SinkhornGradientFlow.Admissible.Close
public import SinkhornGradientFlow.Admissible.CrossGeneral
public import SinkhornGradientFlow.Admissible.Dense
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Admissible.Reflect
public import SinkhornGradientFlow.Admissible.SelfFactor
public import SinkhornGradientFlow.Admissible.SelfTail
public import SinkhornGradientFlow.Admissible.UnitIntervals
public import SinkhornGradientFlow.Admissible.Wide
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.Isometry
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.Flow.UnitStepMain
public import SinkhornGradientFlow.Independent.CoarseQuant
public import SinkhornGradientFlow.Independent.CoarseSamples
public import SinkhornGradientFlow.Independent.CoarseScales
public import SinkhornGradientFlow.Independent.EndErrors
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Quantizer.Reflection
public import SinkhornGradientFlow.RankEstimate.CrossLemma
public import SinkhornGradientFlow.RankEstimate.RowMoments
public import SinkhornGradientFlow.Scales.Level
public import SinkhornGradientFlow.Scales.Neighbours
public import SinkhornGradientFlow.Scales.Position
public import SinkhornGradientFlow.Violation.ChainBasic
public import SinkhornGradientFlow.Violation.ConstantOrder
public import SinkhornGradientFlow.Violation.First
public import SinkhornGradientFlow.Violation.GoodRanks
public import SinkhornGradientFlow.Violation.LargeVariance
public import SinkhornGradientFlow.Violation.LowDense
public import SinkhornGradientFlow.Violation.MinusLinear
public import SinkhornGradientFlow.Violation.OtherSide
public import SinkhornGradientFlow.Violation.Out
public import SinkhornGradientFlow.Violation.Packet
public import SinkhornGradientFlow.Violation.PacketBounds
public import SinkhornGradientFlow.Violation.SelfPacket
public import SinkhornGradientFlow.Violation.Setting
public import SinkhornGradientFlow.Violation.SharpQuant
public import SinkhornGradientFlow.Violation.SignedMoment
public import SinkhornGradientFlow.Violation.StepLow
public import SinkhornGradientFlow.Violation.SumTwo
public import SinkhornGradientFlow.Violation.TargetStats
public import SinkhornGradientFlow.Violation.TinyWidth

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
