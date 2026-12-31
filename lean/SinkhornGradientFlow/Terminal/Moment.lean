module
public import SinkhornGradientFlow.Flow.ExpMoment

/-! # The Gaussian moment of a stationary law, from the target alone

Manuscript, Section 6.2, lines 8349–8364. Every constant depends only on the coefficient, the exponent and the moment of
the target; nothing is assumed about the stationary law, which may be the empirical law of coinciding positions. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- `∫ e^{b|x|²} ds ≤ (∫ e^{4b|y|²} dν)^{1/2} (1 - 8bε)^{-d/4}`, in squared form -/
theorem IsStationary.lintegral_exp_sq_sq_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {s ν : PTwo V} (hs : IsStationary ε s ν) {b : ℝ} (hb : 0 < b)
    (hb' : 8 * b * ε.1 < 1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂s.meas) ^ 2 ≤
      (∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂ν.meas) *
        ENNReal.ofReal ((1 - 8 * b * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2)) := by
  have hε := ε.2
  have hb4 : 4 * b < 1 / (2 * ε.1) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have m1 : Measurable fun x => ENNReal.ofReal (Real.exp (2 * b * ‖condMean ε s ν x‖ ^ 2)) :=
    (measurable_expSq (2 * b)).comp (measurable_condMean ε s ν)
  have m2 : Measurable fun x => ENNReal.ofReal (Real.exp (2 * b * ‖x - condMean ε s s x‖ ^ 2)) :=
    (measurable_expSq (2 * b)).comp (measurable_id.sub (measurable_condMean ε s s))
  have e : ∀ x : V, ENNReal.ofReal (Real.exp (2 * b * ‖x‖ ^ 2)) ^ 2 = ENNReal.ofReal (Real.exp (4 * b * ‖x‖ ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂s.meas ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (2 * b * ‖condMean ε s ν x‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (2 * b * ‖x - condMean ε s s x‖ ^ 2)) ∂s.meas := by
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := s.meas)] with x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : condMean ε s ν x - condMean ε s s x = 0 := hs x hx
    set u := condMean ε s ν x
    set v := x - condMean ε s s x
    have h3 : x = u + v := by
      have : u + v = x + (u - condMean ε s s x) := by simp only [v]; abel
      rw [this, h2, add_zero]
    have h4 : ‖x‖ ≤ ‖u‖ + ‖v‖ := by nth_rw 1 [h3]; exact norm_add_le u v
    have h5 : ‖x‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by gcongr
    nlinarith [mul_nonneg hb.le (sq_nonneg (‖u‖ - ‖v‖)), mul_le_mul_of_nonneg_left h5 hb.le]
  calc _ ≤ _ := by gcongr
    _ ≤ _ := lintegral_mul_sq_le m1.aemeasurable m2.aemeasurable
    _ ≤ _ := by
      simp only [e]
      refine mul_le_mul' (lintegral_exp_sq_condMean_le ε s ν (by positivity)) ?_
      have := lintegral_exp_sq_sub_condMean_self_le ε s (a := 4 * b) (by positivity) hb4
      rwa [show 1 - 2 * (4 * b) * ε.1 = 1 - 8 * b * ε.1 by ring] at this

/-- the bound of lines 8355–8364 on the line: if `4b ≤ a`, `8bε < 1` and `∫ e^{ay²} dν ≤ C`, then
`∫ e^{bx²} ds ≤ (1 - 8bε)^{-1/4} C^{1/2}` for every law `s` stationary for `ν` -/
theorem IsStationary.integral_exp_sq_le {ε : Coeff} {s ν : PTwo ℝ} (hs : IsStationary ε s ν) {a b C : ℝ} (hb : 0 < b)
    (hba : 4 * b ≤ a) (hb' : 8 * b * ε.1 < 1) (hi : Integrable (fun y => Real.exp (a * y ^ 2)) ν.meas)
    (hC : ∫ y, Real.exp (a * y ^ 2) ∂ν.meas ≤ C) :
    Integrable (fun x => Real.exp (b * x ^ 2)) s.meas ∧
      ∫ x, Real.exp (b * x ^ 2) ∂s.meas ≤ (1 - 8 * b * ε.1) ^ (-(1 / 4) : ℝ) * C ^ (1 / 2 : ℝ) := by
  have h0 : 0 < 1 - 8 * b * ε.1 := by linarith
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => (Real.exp_pos _).le).trans hC
  have h1 := hs.lintegral_exp_sq_sq_le hb hb'
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂ν.meas ≤ ENNReal.ofReal C := by
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      ((ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hC))
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right hba (sq_nonneg _)
  set K := (1 - 8 * b * ε.1) ^ (-(1 / 4) : ℝ) * C ^ (1 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hK2 : C * (1 - 8 * b * ε.1) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) = K ^ 2 := by
    rw [hK, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_mul hC0, Module.finrank_self]
    norm_num
    ring
  have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp (b * x ^ 2)) ∂s.meas ≤ ENNReal.ofReal K := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [← ENNReal.ofReal_pow hK0, ← hK2, ENNReal.ofReal_mul hC0]
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2
    exact h1.trans (mul_le_mul_left h2 _)
  have h4 : Integrable (fun x => Real.exp (b * x ^ 2)) s.meas :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (h3.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨h4, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h3

end SGF
