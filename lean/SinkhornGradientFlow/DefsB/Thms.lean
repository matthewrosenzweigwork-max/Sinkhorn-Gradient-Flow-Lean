module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import TauCeti.Probability.Quantile

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- closure in `L²(p)` of gradients of test functions -/
def gradientSpace (p : PTwo V) : Submodule ℝ (Lp V 2 p.meas) :=
  (Submodule.span ℝ {H : Lp V 2 p.meas | ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    H =ᵐ[p.meas] gradient φ}).topologicalClosure

/-- `𝒢_p` as a Hilbert space -/
def GradientFields (p : PTwo V) : Type := gradientSpace p

instance (p : PTwo V) : NormedAddCommGroup (GradientFields p) :=
  inferInstanceAs (NormedAddCommGroup (gradientSpace p))

instance (p : PTwo V) : InnerProductSpace ℝ (GradientFields p) :=
  inferInstanceAs (InnerProductSpace ℝ (gradientSpace p))

/-- the underlying `L²` field -/
def GradientFields.toLp {p : PTwo V} (H : GradientFields p) : Lp V 2 p.meas := H.1

/-- the conditional expectation operator of the self plan, on functions -/
def rowAverage (ε : Coeff) (p : PTwo V) (g : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∫ y, u y ∂(rowLaw ε p g x)

/-- the first three rows of (s2:ranges) at `a = ε m` -/
def ExplicitRange (d : ℕ) (a : ℝ) : Prop :=
  (3 ≤ d ∧ a < 1 / √132) ∨ ((d = 4 ∨ d = 8) ∧ a < 1 / √56) ∨ (9 ≤ d ∧ a < 1 / √12)

/-- `B, φ, h_*, C` serve the target `p` with discrepancy `a`, for all coefficients in `J` -/
def FailsOnBall (J : Set Coeff) (r a : ℝ) (B : Set (PTwo V)) (φ : V → ℝ) (hs C : ℝ) (p : PTwo V) : Prop :=
  ∀ q₀ ∈ B, dist q₀ p < r ∧
    (∀ ε ∈ J, ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, a ≤ gap φ (q t) p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → V),
      IsSampling P q₀ p ξ ζ → ∀ N₀ : ℕ, 1 ≤ N₀ →
      P {w | ¬ ∀ (N M : ℕ) [NeZero N] [NeZero M], N₀ ≤ N → N₀ ≤ M → ∀ ε ∈ J, ∀ h : ℕ → ℝ,
        (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k, a ≤ gap φ (particleLaw ε h ξ ζ N M k w) p}
        ≤ ENNReal.ofReal (C / N₀)

/-- `B` is an open `W₂` ball containing positive analytic densities -/
def IsGoodBall (B : Set (PTwo V)) : Prop :=
  (∃ (c : PTwo V) (ρ : ℝ), 0 < ρ ∧ B = Metric.ball c ρ) ∧ ∃ q ∈ B, HasAnalyticDensity q.meas

/-- `O` is relatively open and dense in the class `K` -/
def IsRelOpenDense (K O : Set (PTwo V)) : Prop :=
  O ⊆ K ∧ (∃ G, IsOpen G ∧ O = K ∩ G) ∧ K ⊆ closure O

/-- local `C^∞` density of analytic targets in `O` -/
def LocallySmoothlyDense (m L : ℝ) (O : Set (PTwo V)) : Prop :=
  ∀ U : V → ℝ, ContDiff ℝ ∞ U → HessianGE m U → HessianLE L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ →
    ∃ p ∈ O, HasAnalyticDensity p.meas ∧ ∃ U' : V → ℝ, HasPotential p U' ∧ ContDiff ℝ ∞ U' ∧
      ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i U' x - iteratedFDeriv ℝ i U x‖ ≤ δ

/-- local convergence to `p` -/
def LocallyConverges (ε : Coeff) (p : PTwo V) : Prop :=
  ∃ r > 0, ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume → dist (q 0) p < r → Tendsto q atTop (𝓝 p)

/-- `a X_q + (1-a) X_p` in quantiles -/
def quantileMix (a : ℝ) (q p : PTwo ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun u => a * (q.meas).quantile u + (1 - a) * (p.meas).quantile u

/-- after a rotation `p` is a product of one-dimensional or radial factors -/
def IsProductOfLineOrRadial (p : PTwo V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → Submodule ℝ V),
    OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) ∧ (⨆ i, W i) = ⊤ ∧
    iIndepFun (fun i x => (W i).orthogonalProjectionOnto x) p.meas ∧
    ∀ i, Module.finrank ℝ (W i) = 1 ∨ ∀ R : W i ≃ₗᵢ[ℝ] W i,
      (p.meas.map fun x => (W i).orthogonalProjectionOnto x).map R =
        p.meas.map fun x => (W i).orthogonalProjectionOnto x

/-- `√(ε / (1 + log (1/(mε))))` -/
def sharpRate (m ε : ℝ) : ℝ := √(ε / (1 + Real.log (1 / (m * ε))))

end SGF
