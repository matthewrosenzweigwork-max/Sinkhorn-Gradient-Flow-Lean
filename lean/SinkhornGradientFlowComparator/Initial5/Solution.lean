module

public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Erratum.FirstContact
public import SinkhornGradientFlow.Flow.EndComparison
public import SinkhornGradientFlow.Flow.OrbitLength
public import SinkhornGradientFlow.Flow.PathResidual
public import SinkhornGradientFlow.Flow.PerturbedDefs
public import SinkhornGradientFlow.Flow.StagesProved
public import SinkhornGradientFlow.Flow.StartFailureProved
public import SinkhornGradientFlow.Independent.ChangeMain
public import SinkhornGradientFlow.Independent.ChangeThm
public import SinkhornGradientFlow.Independent.CodeMoments
public import SinkhornGradientFlow.Independent.CodeRank
public import SinkhornGradientFlow.Independent.DerivBounds
public import SinkhornGradientFlow.Independent.DerivImplicit
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Independent.ExpansionBound
public import SinkhornGradientFlow.Independent.FastSpeed
public import SinkhornGradientFlow.Independent.LogPartitionField
public import SinkhornGradientFlow.Independent.LogPartitionFix
public import SinkhornGradientFlow.Independent.LogPartitionSmooth
public import SinkhornGradientFlow.Independent.PotentialBounds
public import SinkhornGradientFlow.Independent.PotentialKern
public import SinkhornGradientFlow.Independent.PotentialOps
public import SinkhornGradientFlow.Nested.LocalExistence
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Slow.CutTail
public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.SlowConfinement

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
