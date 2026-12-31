module
public import SinkhornGradientFlow.Flow.ExpMoment
public import SinkhornGradientFlow.DefsB.Rest4

/-! # Fourth moments of the conditional mean

Manuscript, l. 18637–18641: `E[Y' + X - X' | I]` has fourth moments of order `t^{-1/2}` for every source law. Both parts have a
Gaussian moment by Jensen's inequality and (eq:subgauss). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- the `L⁴` norm from a Gaussian moment -/
theorem eLpNorm_four_le_of_exp_sq {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] {μ : Measure α} {F : α → V}
    (hF : AEStronglyMeasurable F μ) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖F x‖ ^ 2)) ∂μ ≤ ENNReal.ofReal M) :
    eLpNorm F 4 μ ≤ ENNReal.ofReal ((2 * M / a ^ 2) ^ (1 / 4 : ℝ)) := by
  have h1 : ∫⁻ x, ‖F x‖ₑ ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (2 * M / a ^ 2) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 / a ^ 2) * ENNReal.ofReal (Real.exp (a * ‖F x‖ ^ 2)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm (F x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * ‖F x‖ ^ 2 by positivity)
          have h3 : 0 ≤ a * ‖F x‖ ^ 2 := by positivity
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, show 2 * M / a ^ 2 = 2 / a ^ 2 * M by ring, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right h _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF, show (4 : ℝ≥0∞).toReal = 4 by simp,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  exact ENNReal.rpow_le_rpow h1 (by norm_num)

namespace EndText

/-- **l. 18637–18641**: the conditional mean `U_k = E[Y' + X_k - X_k' | I]`, for which
`X_{k+1} = (1-h_k) X_k + h_k U_k`, has fourth moments at most `C t^{-1/2}` for every source law -/
theorem conditional_mean_four {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff,
      ε.1 = t⁻¹ → ∀ p' : PTwo V, GaussianMomentLE a₀ C₀ p'.meas → ∀ q : PTwo V,
        eLpNorm (fun x => x + velocity ε q p' x) 4 q.meas ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ)) := by
  set M : ℝ := (1 / 2 : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  set c := (2 * max C₀ 0 / a₀ ^ 2) ^ (1 / 4 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + (32 * M) ^ (1 / 4 : ℝ), fun t ht ht1 ε hε p' hp' q => ?_⟩
  have m1 := measurable_condMean ε q p'
  have m2 := measurable_condMean ε q q
  have h1 : eLpNorm (condMean ε q p') 4 q.meas ≤ ENNReal.ofReal c :=
    eLpNorm_four_le_of_exp_sq m1.aestronglyMeasurable ha (le_max_right _ _)
      ((lintegral_exp_sq_condMean_le ε q p' ha).trans (hp'.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have h2 : eLpNorm (fun x => x - condMean ε q q x) 4 q.meas ≤ ENNReal.ofReal ((32 * M) ^ (1 / 4 : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
    have h3 := lintegral_exp_sq_sub_condMean_self_le ε q (a := t / 4) (by positivity) (by rw [hε, lt_div_iff₀ (by positivity)]; field_simp; norm_num)
    rw [show 1 - 2 * (t / 4) * ε.1 = 1 / 2 by rw [hε]; field_simp; norm_num, ← hM] at h3
    refine (eLpNorm_four_le_of_exp_sq (measurable_id.sub m2).aestronglyMeasurable (by positivity) hM0 h3).trans_eq ?_
    rw [show 2 * M / (t / 4) ^ 2 = 32 * M * (t ^ 2)⁻¹ by field_simp; ring, Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
    norm_num
  have h4 : (fun x => x + velocity ε q p' x) = condMean ε q p' + fun x => x - condMean ε q q x := by
    funext x; simp only [velocity, Pi.add_apply]; abel
  rw [h4]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add hc0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 1 ≤ t ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  nlinarith

end EndText
end SGF
