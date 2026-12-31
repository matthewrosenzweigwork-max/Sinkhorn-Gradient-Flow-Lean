module
public import SinkhornGradientFlow.Defs.Shared
import SinkhornGradientFlow.Inverse.CommonPart

/-! # The distance of two laws with a density close to one

Manuscript, l. 18458–18467: the common part of the two laws stays on the diagonal, the two remainders are coupled independently (`dist_sq_le_of_common`). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

namespace EndText

/-- **l. 18458–18467**: `W₂(p̃,p) ≤ C δ^{1/4}` if `|log(p̃/p)| ≤ δ ≤ 1`, with `C` depending on the fourth moments -/
theorem dist_le_of_log_ratio {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (M : ℝ) : ∃ C : ℝ, ∀ (p p' : PTwo V) (w : V → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂p.meas ≤ ENNReal.ofReal M → Measurable w → (∀ y, |w y| ≤ δ) →
      p'.meas = p.meas.withDensity (fun y => ENNReal.ofReal (Real.exp (w y))) →
        dist p' p ≤ C * δ ^ (1 / 4 : ℝ) := by
  set K := 1 + max M 0 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨√(8 * K), fun p p' w δ hδ hδ1 hM mw hw hp' => ?_⟩
  set f : V → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (w y))
  set a : V → ℝ≥0∞ := fun y => min 1 (f y)
  have mf : Measurable f := by fun_prop
  have ma : Measurable a := measurable_const.min mf
  have h1 : p'.meas = p.meas.withDensity a + p.meas.withDensity (f - a) := by
    rw [hp', ← withDensity_add_left ma]
    refine congrArg _ (funext fun y => ?_)
    exact (add_tsub_cancel_of_le (min_le_right 1 (f y))).symm
  have h2 : p.meas = p.meas.withDensity a + p.meas.withDensity (1 - a) := by
    rw [← withDensity_add_left ma]
    conv_lhs => rw [← withDensity_one (μ := p.meas)]
    refine congrArg _ (funext fun y => ?_)
    exact (add_tsub_cancel_of_le (min_le_left 1 (f y))).symm
  have hexp : ∀ y, |Real.exp (w y) - 1| ≤ 2 * δ := fun y =>
    (Real.abs_exp_sub_one_le ((hw y).trans hδ1)).trans (by linarith [hw y])
  have b1 : ∀ y, (f - a) y ≤ ENNReal.ofReal (2 * δ) := fun y => by
    have h3 := (abs_le.1 (hexp y)).2
    change f y - min 1 (f y) ≤ _
    rcases le_total 1 (f y) with h | h
    · rw [min_eq_left h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
      exact ENNReal.ofReal_le_ofReal h3
    · rw [min_eq_right h, tsub_self]; exact zero_le
  have b2 : ∀ y, ((1 : V → ℝ≥0∞) - a) y ≤ ENNReal.ofReal (2 * δ) := fun y => by
    have h3 := (abs_le.1 (hexp y)).1
    change 1 - min 1 (f y) ≤ _
    rcases le_total 1 (f y) with h | h
    · rw [min_eq_left h, tsub_self]; exact zero_le
    · rw [min_eq_right h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsq : ∫⁻ x, ‖x‖ₑ ^ 2 ∂p.meas ≤ ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ x, (1 + ENNReal.ofReal (‖x‖ ^ 4)) ∂p.meas := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm x, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)])
      _ ≤ 1 + ENNReal.ofReal M := by
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
          exact add_le_add le_rfl hM
      _ ≤ _ := by
          rw [hK, ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one]
          exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb : ∀ g : V → ℝ≥0∞, Measurable g → (∀ y, g y ≤ ENNReal.ofReal (2 * δ)) → ∫⁻ x, ‖x‖ₑ ^ 2 ∂p.meas.withDensity g ≤ ENNReal.ofReal (2 * δ * K) := fun g mg hg => by
    rw [lintegral_withDensity_eq_lintegral_mul _ mg (by fun_prop), ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * δ) * ‖x‖ₑ ^ 2 ∂p.meas := lintegral_mono fun x => mul_le_mul_left (hg x) _
      _ ≤ _ := by rw [lintegral_const_mul _ (by fun_prop)]; exact mul_le_mul_right hsq _
  have h3 := (dist_sq_le_of_common h1 h2).trans (mul_le_mul_right (add_le_add (hb _ (mf.sub ma) b1) (hb _ (measurable_const.sub ma) b2)) _)
  have h5 : (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * δ * K) + ENNReal.ofReal (2 * δ * K)) = ENNReal.ofReal (8 * K * δ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [h5, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : dist p' p ≤ √(8 * K * δ) := Real.le_sqrt_of_sq_le h3
  refine h4.trans ?_
  rw [Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)

end EndText
end SGF
