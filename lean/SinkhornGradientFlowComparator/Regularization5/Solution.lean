module

public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.Background.Kernel
public import SinkhornGradientFlow.Background.Poisson
public import SinkhornGradientFlow.Background.Residual
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.SharpRegularization
public import SinkhornGradientFlow.Nested.MeshArray
public import SinkhornGradientFlow.Nested.MeshLarge
public import SinkhornGradientFlow.Nested.MeshLast
public import SinkhornGradientFlow.Nested.MeshLoss
public import SinkhornGradientFlow.Nested.MeshLower
public import SinkhornGradientFlow.Nested.MeshPeak
public import SinkhornGradientFlow.Nested.MeshRegions
public import SinkhornGradientFlow.Nested.MeshResidual
public import SinkhornGradientFlow.Nested.MeshSites
public import SinkhornGradientFlow.Nested.MeshTarget
public import SinkhornGradientFlow.Nested.MeshTruncate
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
