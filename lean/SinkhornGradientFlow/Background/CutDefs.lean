module
public import SinkhornGradientFlow.Background.BandFactor
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # Smooth cutoffs: definitions for Sections 5.4 and 8.2

Shared by the array of Section 5.4 (manuscript, l. 6294-6700, N138-N143) and the array of Section 8.2 (l. 10016-10260,
N216-N219). The copies of `g`, `IsSymbol`, `ker`, `HasBand` in the namespace
`SGF.MeshText` are identified with these by lemmas. The array of either section is
`Cut.pos`, `Cut.mass` with the displaced nodes, by `rfl`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section

namespace SGF.Arr
variable {d : ℕ}

/-- the standard Gaussian density `g` -/
def g (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- a smooth real radial symbol, one for `|ξ| ≤ s` and zero for `|ξ| ≥ s'` -/
structure IsSymbol (φ : E d → ℝ) (s s' : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  radial : ∀ ξ ξ' : E d, ‖ξ‖ = ‖ξ'‖ → φ ξ = φ ξ'
  one : ∀ ξ, ‖ξ‖ ≤ s → φ ξ = 1
  zero : ∀ ξ, s' ≤ ‖ξ‖ → φ ξ = 0

/-- the convolution kernel of the multiplier with symbol `φ(aξ)` -/
def ker (φ : E d → ℝ) (a : ℝ) (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ : E d, φ (a • ξ) * Real.cos ⟪ξ, x⟫

/-- `f` is the Fourier transform of a finite measure on `|ξ| ≤ K` of total variation at most `m` -/
def HasBand (K m : ℝ) (f : E d → ℝ) : Prop :=
  ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧ Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ν univ ≤ ENNReal.ofReal m ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν

theorem g_eq_gauss (x : E d) : g x = (2 * Real.pi) ^ (-(d : ℝ) / 2) * gauss x := by
  unfold g gauss; congr 2; ring

theorem g_pos (x : E d) : 0 < g x := by unfold g; positivity
end SGF.Arr

namespace SGF.MeshText
variable {d : ℕ}

/-- the standard Gaussian density -/
def g (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
/-- a smooth real radial symbol, one for `|ξ| ≤ s` and zero for `|ξ| ≥ s'` -/
structure IsSymbol (φ : E d → ℝ) (s s' : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  radial : ∀ ξ ξ' : E d, ‖ξ‖ = ‖ξ'‖ → φ ξ = φ ξ'
  one : ∀ ξ, ‖ξ‖ ≤ s → φ ξ = 1
  zero : ∀ ξ, s' ≤ ‖ξ‖ → φ ξ = 0
/-- the convolution kernel of the multiplier with symbol `φ(aξ)` -/
def ker (φ : E d → ℝ) (a : ℝ) (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ : E d, φ (a • ξ) * Real.cos ⟪ξ, x⟫
/-- `f` is the Fourier transform of a finite measure on `|ξ| ≤ K` of total variation at most `m` -/
def HasBand (K m : ℝ) (f : E d → ℝ) : Prop :=
  ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧ Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ ν (Metric.closedBall 0 K)ᶜ = 0 ∧
    ν univ ≤ ENNReal.ofReal m ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν

theorem g_eq : (g : E d → ℝ) = Arr.g := rfl
theorem ker_eq : (ker : (E d → ℝ) → ℝ → E d → ℝ) = Arr.ker := rfl
theorem hasBand_eq : (HasBand : ℝ → ℝ → (E d → ℝ) → Prop) = Arr.HasBand := rfl
theorem isSymbol_iff {φ : E d → ℝ} {s s' : ℝ} : IsSymbol φ s s' ↔ Arr.IsSymbol φ s s' :=
  ⟨fun h => ⟨h.smooth, h.radial, h.one, h.zero⟩, fun h => ⟨h.smooth, h.radial, h.one, h.zero⟩⟩
end SGF.MeshText

namespace SGF.Cut
open SGF.Arr
variable {d N : ℕ}

/-- the sites `a (w_k + m)` for the displaced nodes `w` -/
def pos (𝓛 : Submodule ℤ (E d)) (w : Fin N → E d) (a : ℝ) (j : Fin N × 𝓛) : E d := a • (w j.1 + (j.2 : E d))
/-- the masses `a^d |Ω| ω_k` -/
def mass (𝓛 : Submodule ℤ (E d)) (om : Fin N → ℝ) (a : ℝ) (j : Fin N × 𝓛) : ℝ := a ^ d * ZLattice.covolume 𝓛 * om j.1

variable {𝓛 : Submodule ℤ (E d)}
/-- `T_a μ_X`, the smooth low-pass filter of the array after the motions `X` -/
def smooth (φ : E d → ℝ) (om : Fin N → ℝ) (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d) (y : E d) : ℝ :=
  ∑' j, mass 𝓛 om a j * ker φ a (y - (pos 𝓛 w a j + X j))
/-- `ρ_X = H(u μ_X)` -/
def heatSum (u : E d → ℝ) (om : Fin N → ℝ) (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d) (y : E d) : ℝ :=
  ∑' j, mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j)))

theorem mass_nonneg {om : Fin N → ℝ} (hom : ∀ k, 0 ≤ om k) {a : ℝ} (ha : 0 ≤ a) (j : Fin N × 𝓛) : 0 ≤ mass 𝓛 om a j :=
  mul_nonneg (mul_nonneg (pow_nonneg ha d) ENNReal.toReal_nonneg) (hom _)
end SGF.Cut
