module

public import SinkhornGradientFlow.Background.ArrayBounds
public import SinkhornGradientFlow.Background.ArrayFactors
public import SinkhornGradientFlow.Background.ArrayFourier
public import SinkhornGradientFlow.Background.Correction
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.Kernel
public import SinkhornGradientFlow.Background.MeshSpec
public import SinkhornGradientFlow.Background.Poisson
public import SinkhornGradientFlow.Background.Spec
public import SinkhornGradientFlow.Background.SpecExists
public import SinkhornGradientFlow.Background.UniformWaves
public import SinkhornGradientFlow.Background.VarSpec
public import SinkhornGradientFlow.Background.Wave
public import SinkhornGradientFlow.Background.WaveHeat
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Flow.DenseTargets
public import SinkhornGradientFlow.Flow.MarginApprox
public import SinkhornGradientFlow.Flow.MeshSeparates
public import SinkhornGradientFlow.Flow.MollifyClass
public import SinkhornGradientFlow.Flow.PotentialSpace
public import SinkhornGradientFlow.Flow.SeparatedApproxScale
public import SinkhornGradientFlow.Flow.SharpRegularization
public import SinkhornGradientFlow.Flow.SingleTexts
public import SinkhornGradientFlow.Nested.IntroGaps
public import SinkhornGradientFlow.Nested.KeptMore
public import SinkhornGradientFlow.Nested.MeshArray
public import SinkhornGradientFlow.Nested.MeshBasic
public import SinkhornGradientFlow.Nested.MeshFactors
public import SinkhornGradientFlow.Nested.MeshFull
public import SinkhornGradientFlow.Nested.MeshInverse
public import SinkhornGradientFlow.Nested.MeshLow
public import SinkhornGradientFlow.Nested.MeshMass
public import SinkhornGradientFlow.Nested.MeshSites
public import SinkhornGradientFlow.Nested.MeshTruncate
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Step

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
