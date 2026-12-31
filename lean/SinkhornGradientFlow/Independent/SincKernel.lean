module
public import SinkhornGradientFlow.Independent.SincDefs
import SinkhornGradientFlow.Independent.SincFourier

/-! # The kernel in one variable

Manuscript, l. 9896–9905 and 9916–9928. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CancelText

theorem zpow_neg_four (x : ℝ) : (1 + |x|) ^ (-4 : ℤ) = ((1 + |x|) ^ 4)⁻¹ := by
  rw [zpow_neg]; norm_cast

/-- **l. 9896–9905 and 9916–9928**: the kernel in one variable -/
theorem sinc_kernel : Integrable j₀ ∧ 0 < ∫ x, j₀ x ∧ ∫ x, j x = 1 ∧ (∃ c C : ℝ, 0 < c ∧ ∀ x, c * (1 + |x|) ^ (-4 : ℤ) ≤ j x ∧ j x ≤ C * (1 + |x|) ^ (-4 : ℤ)) ∧
    (∀ ξ, 4 < |ξ| → ft j ξ = 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ≥0, ∃ k : ℝ → ℝ, Continuous k ∧ Integrable k ∧ (∀ ξ : ℝ, ft k ξ = ft j ξ * Real.exp (b * ξ ^ 2 / 2)) ∧
      (∀ x, ∫ z, k (x - z) ∂gaussianReal 0 b = j x) ∧ ∀ x, (1 + |x| ^ 4) * |k x| ≤ C * (1 + b) ^ 4 * Real.exp (8 * b) := by
  have hm := integral_j₀_pos
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y, j₀ y := ⟨_, rfl⟩
  rw [← hI] at hm
  have ej : ∀ x, j x = j₀ x / I := fun x => by rw [j, hI]
  have fj (b : ℝ) (ξ : ℝ) : ft (fun x => kS b x / I) ξ = ft (kS b) ξ / I := by
    rw [ft, ft, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by push_cast; ring)
  have fj0 (ξ : ℝ) : ft j ξ = Real.pi * psi 0 ξ / I := by
    rw [← ft_kS le_rfl, ← fj]
    congr 1
    funext x
    rw [ej, kS_zero]
  obtain ⟨C, C0, hC⟩ := kS_bound
  refine ⟨integrable_j₀, integral_j₀_pos, integral_j, ⟨1 / 32 / I, 2608 / I, by positivity, fun x => ?_⟩, fun ξ hξ => ?_, (C + 1) / I, by positivity, fun b => ⟨fun x => kS b x / I,
    (continuous_kS b).div_const _, (integrable_kS b.2).div_const _, fun ξ => ?_, fun x => ?_, fun x => ?_⟩⟩
  · rw [zpow_neg_four, ej]
    have := j₀_bounds x
    constructor
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this.1 hm.le
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this.2 hm.le
  · rw [fj0, psi, phi_eq_zero hξ.le]; simp
  · rw [fj, fj0, ft_kS (NNReal.coe_nonneg b), psi, psi]
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one]
    push_cast; ring
  · rw [integral_div, integral_kS_gaussian, ej]
  · rw [abs_div, abs_of_pos hm, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((hC b x b.2).trans ?_) hm.le
    have : 0 ≤ (1 + (b : ℝ)) ^ 4 * Real.exp (8 * b) := by positivity
    nlinarith

end SGF.CancelText
