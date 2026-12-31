module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Line.Energy

/-! # The energy at the two-site configuration (rest of N072, lines 3602-3610) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Line

theorem two_site_energy (ε : Coeff) {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) :
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ R > 0,
      HasDerivAt (fun R => sinkhornDiv ε (empirical (config N R)) γ)
        (-((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹)) * sepF ε (N : ℝ)⁻¹ R) R) ∧
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ R, InWindow ε N R → sepF ε (N : ℝ)⁻¹ R = 0 →
      let e : ℝ → ℝ := fun R => sinkhornDiv ε (empirical (config N R)) γ
      deriv e R = 0 ∧ HasDerivAt (deriv e) (-((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹)) * deriv (sepF ε (N : ℝ)⁻¹) R) R ∧
        0 < deriv (deriv e) R := by
  refine ⟨fun N _ hN R hR => ?_, ?_⟩
  · rw [neg_mul]
    exact hasDerivAt_energy (ε := ε) hN hγ hR
  · filter_upwards [energy_local_min ε hγ] with N h _ R hw h0
    obtain ⟨h1, h2, h3⟩ := h R hw h0
    intro e
    have h4 : HasDerivAt (deriv e)
        (-((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹)) * deriv (sepF ε (N : ℝ)⁻¹) R) R := by
      rw [neg_mul]; exact h2
    refine ⟨h1.deriv, h4, ?_⟩
    rw [h4.deriv, neg_mul]
    exact h3

end SGF.Line
