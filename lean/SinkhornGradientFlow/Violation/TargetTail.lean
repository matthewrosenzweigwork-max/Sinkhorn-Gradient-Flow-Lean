module
public import SinkhornGradientFlow.Scales.Tail
public import SinkhornGradientFlow.Admissible.DenseRight

/-! # The tail of the target from below, in rescaled positions

Manuscript, Appendix B, l. 12506 and 12567: `log(1/P_+(z)) ≲ 1 + τ² z²`, from (sc:mills). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- `P_+(z) ≥ e^{-C(1+τ²z²)}` for `z ≥ 0`, uniformly in the target -/
theorem target_tail_lower : ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ z : ℝ), IsRankTarget U p → 0 < τ → IsRescaled τ p P → 0 ≤ z →
    Real.exp (-(C * (1 + (τ * z) ^ 2))) ≤ P.meas.real (Ici z) := by
  refine ⟨200, by norm_num, fun U p P τ z hU τ0 hP hz => ?_⟩
  have hm := abs_le.1 hU.abs_mode_le
  have w0 : 0 ≤ τ * z := by positivity
  -- the density on `[τz, τz + 1]`
  have low : ∀ y ∈ Icc (τ * z) (τ * z + 1), 1 / 4 * Real.exp (-(τ * z + 8) ^ 2) ≤ lineDensity U y := fun y hy => by
    refine le_trans ?_ (hU.le_density y)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    have h1 : |y - mode U| ≤ τ * z + 8 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hm.1, hm.2]
    exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have e1 : P.meas.real (Ici z) = p.meas.real (Ici (τ * z)) := by
    rw [hP, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1; ext x
    simp only [mem_preimage, mem_Ici]
    rw [le_div_iff₀ τ0, mul_comm]
  have e2 : 1 / 4 * Real.exp (-(τ * z + 8) ^ 2) ≤ p.meas.real (Icc (τ * z) (τ * z + 1)) := by
    rw [hU.potential.real_density measurableSet_Icc]
    calc _ = ∫ _ in Icc (τ * z) (τ * z + 1), 1 / 4 * Real.exp (-(τ * z + 8) ^ 2) := by
          rw [setIntegral_const, measureReal_def, Real.volume_Icc]; simp
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp)) hU.integrable_density.integrableOn measurableSet_Icc low
  have e3 : Real.exp (-2) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h3]; nlinarith
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
  rw [e1]
  calc Real.exp (-(200 * (1 + (τ * z) ^ 2))) ≤ Real.exp (-2) * Real.exp (-(τ * z + 8) ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (τ * z - 8)])
    _ ≤ 1 / 4 * Real.exp (-(τ * z + 8) ^ 2) := mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
    _ ≤ _ := e2.trans (measureReal_mono Icc_subset_Ici_self)

end RankData
end SGF
