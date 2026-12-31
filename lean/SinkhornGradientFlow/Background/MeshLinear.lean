module
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Background.MeshMain
import SinkhornGradientFlow.Ranges.Choice

/-! # Lemma 8.3 with constants from the dimension

(manuscript, Section 8.2, lines 9976 to 10280, and line 10390 for the use in Theorem 2.14). In dimension `d ≥ 3` the
constants `cd` and `CK` are chosen from `d` alone, before `L`, `k`, the factor and `δ`; the conclusion of Lemma 8.3 holds
with `K = CK k`, so the constant of the separation is at least `c(d) / √k`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal
noncomputable section
namespace SGF

theorem mesh_linear {d : ℕ} (hd : 3 ≤ d) : ∃ cd > 0, ∃ CK > 0, ∀ L : ℝ, 1 < L → ∀ k : ℕ, 1 ≤ k →
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ δ > 0, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)),
      ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α → IsScaledBackground ε ((1 + L) / 2) α v b →
      ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i j, i ≠ j → cd * (√(CK * k * Real.log (1 / e)))⁻¹ * √e ≤ dist (x i) (x j)) ∧
        ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ δ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨𝓛, h1, h2, J, h3⟩ := unitCubature_of_three_le hd
  have : IsZLattice ℝ 𝓛 := ⟨h2⟩
  exact mesh_of_cubature 𝓛 h3 (by norm_num)
end SGF
