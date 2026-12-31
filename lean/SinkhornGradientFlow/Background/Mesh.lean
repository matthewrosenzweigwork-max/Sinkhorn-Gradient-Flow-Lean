module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Background.MeshLinear

/-! # Lemma 8.3 (manuscript, Section 8.2, line 9976) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem mesh {d : ℕ} (hd : 3 ≤ d) : ∃ cd > 0, ∀ L : ℝ, 1 < L → ∀ k : ℕ, 2 ≤ k → ∃ K > 0,
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ δ > 0, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)),
      ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α → IsScaledBackground ε ((1 + L) / 2) α v b →
      ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i j, i ≠ j → cd * (√(K * Real.log (1 / e)))⁻¹ * √e ≤ dist (x i) (x j)) ∧
        ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ δ := by
  obtain ⟨cd, hcd, CK, hCK, h⟩ := mesh_linear hd
  refine ⟨cd, hcd, fun L hL k hk => ⟨CK * k, ?_, h L hL k (by omega)⟩⟩
  have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  positivity

end SGF
