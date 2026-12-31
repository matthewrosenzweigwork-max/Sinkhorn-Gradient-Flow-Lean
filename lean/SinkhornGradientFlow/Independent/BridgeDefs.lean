module
public import SinkhornGradientFlow.DefsB.Rest2
public import TauCeti.Probability.BrownianMotion.Bridge.Standard

/-! # Definitions for rows N242–N247 (manuscript, Appendix A, l. 11129–11598) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l k : ℕ}

/-- position at time `t` of the `i`-th path, from `Y i` to `X i` -/
def pathAt (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) (t : I) (i : Fin l) : ℝ :=
  (1 - (t : ℝ)) * Y i + t * X i + w i t

/-- independent standard bridges from zero to zero -/
def freeLaw (l : ℕ) : Measure (Fin l → C(I, ℝ)) := .pi fun _ => standardBrownianBridgeMeasure

/-- the event `𝒪` -/
def ordered (X Y : Fin l → ℝ) : Set (Fin l → C(I, ℝ)) := {w | ∀ t, StrictMono (pathAt X Y w t)}

/-- `H` -/
def pathH (D : ℝ → ℝ → ℝ) (X Y : Fin l → ℝ) (w : Fin l → C(I, ℝ)) : ℝ := ∫ t : I, ∑ i, D t (pathAt X Y w t i)

/-- `P_0` -/
def orderedLaw (X Y : Fin l → ℝ) : Measure (Fin l → C(I, ℝ)) := ProbabilityTheory.cond (freeLaw l) (ordered X Y)

/-- `P_θ`, l. 11256 -/
def tiltedLaw (D : ℝ → ℝ → ℝ) (θ : ℝ) (X Y : Fin l → ℝ) : Measure (Fin l → C(I, ℝ)) :=
  (orderedLaw X Y).tilted fun w => θ * pathH D X Y w

/-- the measure with distribution function `r ↦ E_θ N_τ(r)` -/
def countLaw (D : ℝ → ℝ → ℝ) (θ : ℝ) (X Y : Fin l → ℝ) (τ : I) : Measure ℝ :=
  ∑ i, (tiltedLaw D θ X Y).map fun w => pathAt X Y w τ i

/-- the potential `θ D` -/
def scaled (θ : ℝ) (D : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun τ x => θ * D τ x

/-- the longer lists `X'`, `Y'` arise from `X`, `Y` by inserting one entry into each; the ranks of the two
inserted entries can differ -/
def IsInsertion (X Y : Fin l → ℝ) (X' Y' : Fin (l + 1) → ℝ) : Prop :=
  StrictMono X' ∧ StrictMono Y' ∧ (∃ i : Fin (l + 1), X = X' ∘ i.succAbove) ∧ ∃ j : Fin (l + 1), Y = Y' ∘ j.succAbove

/-- the positions of one path at the times `t_0, …, t_{k+2}`: endpoints `y`, `x`, interior positions `η` -/
def withEnds (y x : ℝ) (η : Fin (k + 1) → ℝ) : Fin (k + 3) → ℝ := Fin.cons y (Fin.snoc (α := fun _ => ℝ) η x)

/-- weight of one path, l. 11300; the mesh is `t` and `m = k + 2` -/
def pathWeight (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → ℝ) (y x : ℝ) (η : Fin (k + 1) → ℝ) : ℝ :=
  ∏ j : Fin (k + 2), heatKernel (t j.succ - t j.castSucc) (withEnds y x η j.succ - withEnds y x η j.castSucc) *
    Real.exp (θ * (t j.succ - t j.castSucc) * D (t j.succ) (withEnds y x η j.succ))

/-- `w(ξ)` -/
def gridWeight (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → ℝ) (X Y : Fin l → ℝ) (ξ : Fin l → Fin (k + 1) → ℝ) : ℝ :=
  ∏ i, pathWeight D θ t (Y i) (X i) (ξ i)

open Classical in
/-- the arrays with interior positions in the finite grid `G` that are strictly ordered at every interior time -/
def arrays (G : Finset ℝ) (l k : ℕ) : Finset (Fin l → Fin (k + 1) → ℝ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => G).filter fun ξ => ∀ j, StrictMono fun i => ξ i j

/-- `E_{X,Y}` -/
def gridMean (G : Finset ℝ) (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → ℝ) (X Y : Fin l → ℝ)
    (f : (Fin l → Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  (∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ * f ξ) / ∑ ξ ∈ arrays G l k, gridWeight D θ t X Y ξ

/-- `Δ(z) = ∏_{i<j} (z_j - z_i)` -/
def vander (z : Fin l → ℝ) : ℝ := ∏ i, ∏ j ∈ Finset.Ioi i, (z j - z i)

/-- the law with density proportional to `Δ(w)² ∏ e^{-w_i²/2}` on `w_1 < ⋯ < w_l`, l. 11463 -/
def limitLaw (l : ℕ) : Measure (Fin l → ℝ) :=
  ProbabilityTheory.cond (volume.withDensity fun w => ENNReal.ofReal (vander w ^ 2 * ∏ i, Real.exp (-(w i) ^ 2 / 2)))
    {w | StrictMono w}

/-- `R_0 = C_0 (L + √(n log(2+n+L)))` -/
def tailRadius (C₀ L : ℝ) (n : ℕ) : ℝ := C₀ * (L + √(n * Real.log (2 + n + L)))

end SGF.BridgeText
