module
public import SinkhornGradientFlow.Independent.SmoothingProduct

/-! # The laws `q * kd a 0`, for Lemma 4.3

The displacement of the smoothing is of order `a`, and the second moment of the smoothed law outside a ball is
controlled by an exponential square moment of `q`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Smoothing
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {d : ℕ} {a : ℝ}

/-- the law with density `kd a 0` -/
@[expose] def kdLaw (d : ℕ) (a : ℝ) : Measure (E d) := volume.withDensity fun x => ENNReal.ofReal (kd a 0 x)

theorem isProbabilityMeasure_kdLaw (ha : 0 < a) : IsProbabilityMeasure (kdLaw d a) := by
  refine ⟨?_⟩
  rw [kdLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_kd_zero ha) (ae_of_all _ (kd_zero_nonneg ha)),
    integral_kd_zero ha, ENNReal.ofReal_one]

theorem lintegral_sq_kdLaw (ha : 0 < a) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂kdLaw d a = ENNReal.ofReal (d * (a ^ 2 * m2)) := by
  have h1 : Measurable fun x : E d => ‖x‖ₑ ^ 2 := by fun_prop
  rw [kdLaw, lintegral_withDensity_eq_lintegral_mul _ (continuous_kd a 0).measurable.ennreal_ofReal h1,
    ← integral_normSq_mul_kd ha, ofReal_integral_eq_lintegral_ofReal
      (integrable_normSq_mul_kd ha) (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (kd_zero_nonneg ha x))]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (kd_zero_nonneg ha x), mul_comm]

/-- the smoothed law as an element of the Wasserstein space, and its distance from `r` -/
theorem exists_smoothed (ha : 0 < a) (r : PTwo (E d)) :
    ∃ μ : PTwo (E d), μ.meas = r.meas ∗ kdLaw d a ∧ dist r μ ^ 2 ≤ d * (a ^ 2 * m2) := by
  have hprob := isProbabilityMeasure_kdLaw (d := d) ha
  have hsq := lintegral_sq_kdLaw (d := d) ha
  have hmem : MemLp (id : E d → E d) 2 (r.meas ∗ kdLaw d a) := by
    have hr : MemLp (id : E d → E d) 2 r.meas :=
      hasFiniteMoment_iff_memLp_id.1 (r : WassersteinSpace 2 (E d)).hasFiniteMoment
    have hJm : MemLp (id : E d → E d) 2 (kdLaw d a) := by
      refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
        ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).2 ?_⟩
      have e : ∀ x : E d, ENNReal.ofReal (‖id x‖ ^ 2) = ‖x‖ₑ ^ 2 := fun x => by
        rw [id_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      simp_rw [e, hsq]
      exact ENNReal.ofReal_lt_top
    rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (hr.comp_fst (kdLaw d a)).add (hJm.comp_snd r.meas)
  have hprob' : IsProbabilityMeasure (r.meas ∗ kdLaw d a) := inferInstance
  obtain ⟨ν, hν⟩ : ∃ ν : ProbabilityMeasure (E d), (ν : Measure (E d)) = r.meas ∗ kdLaw d a :=
    ⟨⟨r.meas ∗ kdLaw d a, hprob'⟩, rfl⟩
  have hfm : HasFiniteMoment 2 (ν : Measure (E d)) :=
    hasFiniteMoment_iff_memLp_id.2 (hν ▸ hmem)
  obtain ⟨μ, hμ⟩ : ∃ μ : PTwo (E d), μ.meas = r.meas ∗ kdLaw d a :=
    ⟨.mk ν hfm, (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ν hfm)).trans hν⟩
  refine ⟨μ, hμ, ?_⟩
  set P := (r.meas.prod (kdLaw d a)).map fun w => (w.1, w.1 + w.2) with hP
  have hm : Measurable fun w : E d × E d => (w.1, w.1 + w.2) := by fun_prop
  have hcoup : IsCoupling P r.meas μ.meas := by
    constructor
    · rw [hP, Measure.fst, Measure.map_map measurable_fst hm]
      exact Measure.fst_prod
    · rw [hP, Measure.snd, Measure.map_map measurable_snd hm, hμ]
      rfl
  have h := (dist_sq_isLeast r μ).2 P hcoup
  have hf : Measurable fun z : E d × E d => ‖z.1 - z.2‖ₑ ^ 2 := by
    have : Measurable fun z : E d × E d => z.1 - z.2 := by fun_prop
    exact this.eNorm.pow_const 2
  have hc : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂P = ENNReal.ofReal (d * (a ^ 2 * m2)) := by
    rw [hP, lintegral_map hf hm]
    have e : ∀ w : E d × E d, ‖w.1 - (w.1 + w.2)‖ₑ ^ 2 = ‖w.2‖ₑ ^ 2 := fun w => by
      rw [sub_add_cancel_left, eNorm_neg]
    simp_rw [e]
    have h' := lintegral_prod_mul (μ := r.meas) (ν := kdLaw d a) (f := fun _ => 1)
      (g := fun x : E d => ‖x‖ₑ ^ 2) aemeasurable_const (by fun_prop)
    simp only [one_mul, lintegral_one, measure_univ] at h'
    rw [h', hsq]
  rw [hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (sq_nonneg a) m2_nonneg))).1 h

/-- the density of the smoothed law -/
theorem conv_kdLaw (r : PTwo (E d)) :
    r.meas ∗ kdLaw d a = volume.withDensity fun x => ∫⁻ y, ENNReal.ofReal (kd a 0 (x - y)) ∂r.meas :=
  conv_withDensity_volume volume r.meas (continuous_kd a 0).measurable.ennreal_ofReal

theorem sq_tail_le {b T : ℝ} (hb : 0 < b) (hT : 0 < T) (x z : E d) :
    {x : E d | T < ‖x‖}.indicator (fun x => ‖x‖ₑ ^ 2) (x + z) ≤
      ENNReal.ofReal (32 / (b ^ 2 * T ^ 2)) * ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) + 4 * ‖z‖ₑ ^ 2 := by
  have e4 : (4 : ℝ≥0∞) * ‖z‖ₑ ^ 2 = ENNReal.ofReal (4 * ‖z‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat]
  rw [e4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  by_cases h : T < ‖x + z‖
  · rw [indicator_of_mem (by exact h), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := norm_add_le x z
    have h2 : ‖x + z‖ ^ 2 ≤ (‖x‖ + ‖z‖) ^ 2 := by gcongr
    have h0 : 0 ≤ 32 / (b ^ 2 * T ^ 2) * Real.exp (b * ‖x‖ ^ 2) := by positivity
    rcases le_total ‖x‖ ‖z‖ with hxz | hxz
    · nlinarith [norm_nonneg x, norm_nonneg z]
    · have h3 : T / 2 ≤ ‖x‖ := by linarith
      have h4 : (b * ‖x‖ ^ 2) ^ 2 / 2 ≤ Real.exp (b * ‖x‖ ^ 2) := by
        have := Real.pow_div_factorial_le_exp (b * ‖x‖ ^ 2) (by positivity) 2
        simpa [Nat.factorial] using this
      have h5 : 4 * ‖x‖ ^ 2 ≤ 32 / (b ^ 2 * T ^ 2) * Real.exp (b * ‖x‖ ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h6 : T ^ 2 ≤ 4 * ‖x‖ ^ 2 := by nlinarith
        calc 4 * ‖x‖ ^ 2 * (b ^ 2 * T ^ 2) ≤ 4 * ‖x‖ ^ 2 * (b ^ 2 * (4 * ‖x‖ ^ 2)) := by gcongr
          _ = 32 * ((b * ‖x‖ ^ 2) ^ 2 / 2) := by ring
          _ ≤ _ := by gcongr
      nlinarith [norm_nonneg x, norm_nonneg z, sq_nonneg ‖z‖]
  · rw [indicator_of_notMem (by exact h)]
    exact zero_le

/-- the second moment of the smoothed law outside the ball of radius `T` -/
theorem lintegral_tail_smoothed_le {b T : ℝ} (hb : 0 < b) (hT : 0 < T) (ha : 0 < a) (r : PTwo (E d)) :
    ∫⁻ x in {x : E d | T < ‖x‖}, ‖x‖ₑ ^ 2 ∂(r.meas ∗ kdLaw d a) ≤
      ENNReal.ofReal (32 / (b ^ 2 * T ^ 2)) * ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂r.meas +
        4 * ENNReal.ofReal (d * (a ^ 2 * m2)) := by
  have hprob := isProbabilityMeasure_kdLaw (d := d) ha
  have hS : MeasurableSet {x : E d | T < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have h1 : Measurable fun x : E d => ‖x‖ₑ ^ 2 := by fun_prop
  rw [← lintegral_indicator hS, Measure.lintegral_conv (h1.indicator hS)]
  calc _ ≤ ∫⁻ x, ∫⁻ z, (ENNReal.ofReal (32 / (b ^ 2 * T ^ 2)) * ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) +
          4 * ‖z‖ₑ ^ 2) ∂kdLaw d a ∂r.meas :=
        lintegral_mono fun x => lintegral_mono fun z => sq_tail_le hb hT x z
    _ = _ := by
        have h2 : ∀ x : E d, ∫⁻ z, (ENNReal.ofReal (32 / (b ^ 2 * T ^ 2)) * ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) +
            4 * ‖z‖ₑ ^ 2) ∂kdLaw d a = ENNReal.ofReal (32 / (b ^ 2 * T ^ 2)) * ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) +
              4 * ENNReal.ofReal (d * (a ^ 2 * m2)) := fun x => by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ h1,
            lintegral_sq_kdLaw ha]
        simp_rw [h2]
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (by fun_prop)]

end SGF
