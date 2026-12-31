module

public import SinkhornGradientFlow.Background.CutData
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.CutInterior
public import SinkhornGradientFlow.Background.CutMassC
public import SinkhornGradientFlow.Background.CutRowConcave
public import SinkhornGradientFlow.Background.CutRowFactor
public import SinkhornGradientFlow.Background.CutRowFourier
public import SinkhornGradientFlow.Background.CutRowGradient
public import SinkhornGradientFlow.Background.CutRowHeat
public import SinkhornGradientFlow.Background.CutRowHigh
public import SinkhornGradientFlow.Background.CutRowInverse
public import SinkhornGradientFlow.Background.CutRowResidual
public import SinkhornGradientFlow.Background.CutRowTrunc
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.Defs.Basic
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Independent.CubatureCertificate
public import SinkhornGradientFlow.Independent.CubatureData3
public import SinkhornGradientFlow.Independent.CubatureData4
public import SinkhornGradientFlow.Independent.CubatureNine
public import SinkhornGradientFlow.Independent.CubatureThreeFour
public import SinkhornGradientFlow.Independent.CutExterior
public import SinkhornGradientFlow.Independent.CutSecond
public import SinkhornGradientFlow.Independent.NineAssembly
public import SinkhornGradientFlow.Independent.NineData

/-!
The theorems of `Challenge.lean` are proved in the library `SinkhornGradientFlow`, under the same names and from the same definitions. This file imports the
modules that contain them. `lake comparator` checks that every statement and every definition behind it is the same on both sides, and checks the proofs.
-/
