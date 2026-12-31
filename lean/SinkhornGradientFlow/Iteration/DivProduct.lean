module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Iteration.LogDet
import SinkhornGradientFlow.Iteration.Retained
public import SinkhornGradientFlow.Iteration.DivAverage
import all SinkhornGradientFlow.Iteration.DivAverage

/-! # Averaged divergence for every number of steps

Manuscript, Section 7.2, lines 9042–9078: (ng:det) and (ng:divavg) for every `n` when the target is a product of
one-dimensional or radial factors. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- one set of initial positions is retained for every `n`, l. 9042–9046 -/
theorem hasRetained_of_product (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C ζ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsProductOfLineOrRadial p →
      ∀ h δ : ℝ, 0 < h → h ≤ ζ → 0 < δ → δ ^ 2 ≤ ζ → d * h ≤ δ ^ 2 → ∀ n, HasRetained ε p γ h δ C (a * δ ^ 2 / (8 * d)) n := by
  obtain ⟨a, C, ζ, ha, hC, hζ, hζ1, H⟩ := exists_retained_forall d ε
  refine ⟨a, C, ζ, ha, hC, hζ, hζ1, fun γ p U hγ hp hW h δ h0 hh hδ hδ1 hdh n => ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := H γ p U hγ hp hW h δ h0 hh hδ hδ1 hdh
  refine ⟨S, h1, fun x hx j _ => ?_, h3⟩
  refine (abs_le_of_sq_le_sq' ((h2 x hx j).trans ?_) (by positivity)).2
  have : 0 ≤ (δ / √h) ^ 2 := by positivity
  linarith

/-- **(ng:det)** and **(ng:divavg)** for every `n` in the product case, l. 9065–9077; `C` does not depend on `δ` -/
theorem divergence_average_product (d : ℕ) [NeZero d] (ε : Coeff) : ∃ a C η : ℝ, 0 < a ∧ 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsProductOfLineOrRadial p →
      ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → d * h ≤ δ ^ 2 → ∀ n : ℕ,
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * Real.exp (-(a * δ ^ 2 / (8 * d)) / h) + h ^ 2 * ∑ j ∈ Finset.range n,
          ∫ x in Metric.closedBall 0 (δ / √h), hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x)
            ∂(iterate ε p (fun _ => h) γ j).meas ∧
      (1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤ C * (1 / (n * h) + h + Real.exp (-(a * δ ^ 2 / (8 * d)) / h))) := by
  obtain ⟨a, C₁, ζ, ha, h1, hζ, hζ1, H1⟩ := hasRetained_of_product d ε
  obtain ⟨C, η, h2, h3, h4, H2⟩ := divergence_average_of_retained d ε h1
  exact ⟨a, C, min ζ η, ha, h2, lt_min hζ h3, (min_le_right _ _).trans h4, fun γ p U hγ hp hW h δ h0 hh hδ hδ1 hdh n =>
    H2 γ p U hγ hp h δ h0 (hh.trans (min_le_right _ _)) hδ (hδ1.trans (min_le_right _ _)) _ n
      (H1 γ p U hγ hp hW h δ h0 (hh.trans (min_le_left _ _)) hδ (hδ1.trans (min_le_left _ _)) hdh n)⟩

end SGF
