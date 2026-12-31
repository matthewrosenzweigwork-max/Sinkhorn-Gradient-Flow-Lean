module
public import SinkhornGradientFlow.Defs.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-! # Gaussian tails for Remark 4.2

Remark 4.2 (`rise`) of the manuscript (lines 4270–4312): the weight `w`, the conditional means `A` and `B` and the
function `ℓ`. The constants are explicit, so that no asymptotic symbol is needed. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- `w = P(Y > z)` -/
def tailMass (z : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi z)
/-- `R = B - A` -/
def tailGap (z : ℝ) : ℝ := gaussianPDFReal 0 1 z / tailMass z + gaussianPDFReal 0 1 z / (1 - tailMass z)
/-- `ℓ`, with `K = e^α` -/
def logit (K r y : ℝ) : ℝ := K * Real.exp (r * y) / (1 + K * Real.exp (r * y))

theorem gaussianPDFReal_zero_one' (z : ℝ) :
    gaussianPDFReal 0 1 z = (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by
  simp [gaussianPDFReal, neg_div]

theorem setIntegral_Ioi_id (z : ℝ) : ∫ y in Ioi z, y ∂gaussianReal 0 1 = gaussianPDFReal 0 1 z := by
  have hi : IntegrableOn (fun y => y) (Ioi z) (gaussianReal 0 1) :=
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).integrableOn
  have h1 : ∀ y, HasDerivAt (fun y => -gaussianPDFReal 0 1 y) (gaussianPDFReal 0 1 y * y) y := fun y => by
    have := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 y).neg
    convert this using 1
    simp; ring
  have h2 : Tendsto (fun y => -gaussianPDFReal 0 1 y) atTop (𝓝 0) := by
    simp only [gaussianPDFReal_zero_one']
    have h3 : Tendsto (fun y : ℝ => -(y ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
    simpa using ((Real.tendsto_exp_atBot.comp h3).const_mul (√(2 * Real.pi))⁻¹).neg
  have hv : gaussianReal 0 1 = volume.withDensity fun y => ((gaussianPDFReal 0 1 y).toNNReal : ENNReal) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
  have hm : Measurable fun y => (gaussianPDFReal 0 1 y).toNNReal := (measurable_gaussianPDFReal 0 1).real_toNNReal
  have hsm (y : ℝ) : (gaussianPDFReal 0 1 y).toNNReal • y = gaussianPDFReal 0 1 y * y := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
  have h4 : IntegrableOn (fun y => gaussianPDFReal 0 1 y * y) (Ioi z) := by
    have h := memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
    rw [hv, integrable_withDensity_iff_integrable_smul hm] at h
    simp only [id, hsm] at h
    exact h.integrableOn
  have h5 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := z) (fun y _ => h1 y) h4 h2
  rw [hv, setIntegral_withDensity_eq_setIntegral_smul hm _ measurableSet_Ioi]
  simp only [hsm, h5]
  ring

/-- the interval of integration `|y - z| ≤ h` -/
theorem mul_gaussianPDFReal_le {a b m : ℝ} (hab : a ≤ b) (hm : ∀ y ∈ Icc a b, y ^ 2 ≤ m ^ 2) :
    (b - a) * gaussianPDFReal 0 1 m ≤ (gaussianReal 0 1).real (Icc a b) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _)]
  have h1 := setIntegral_mono_on (μ := volume) (s := Icc a b) (f := fun _ => gaussianPDFReal 0 1 m)
    (g := gaussianPDFReal 0 1) (integrableOn_const (by simp)) (integrable_gaussianPDFReal 0 1).integrableOn
    measurableSet_Icc fun y hy => by
      rw [gaussianPDFReal_zero_one', gaussianPDFReal_zero_one']
      have := hm y hy
      gcongr
  simpa [setIntegral_const, hab] using h1

theorem tail_facts {z : ℝ} (hz : 8 ≤ z) : 0 < tailMass z ∧ tailMass z ≤ 1 / 4 ∧
    tailMass z ≤ gaussianPDFReal 0 1 z / z ∧ gaussianPDFReal 0 1 z ≤ Real.exp (-(z ^ 2 / 2)) ∧
    z < gaussianPDFReal 0 1 z / tailMass z ∧ z ≤ tailGap z ∧ tailGap z ^ 2 ≤ z ^ 2 + 8 := by
  have hz0 : 0 < z := by linarith
  have hφ := gaussianPDFReal_pos 0 1 z one_ne_zero
  set φ := gaussianPDFReal 0 1 z with hφd
  have hM : tailMass z = TauCeti.Probability.millsRatio z * φ := by
    rw [TauCeti.Probability.millsRatio_mul_gaussianPDFReal, tailMass,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hM0 := TauCeti.Probability.millsRatio_pos z
  have h1 := TauCeti.Probability.mul_millsRatio_lt_one z
  have h2 := TauCeti.Probability.div_one_add_sq_lt_millsRatio z
  set M := TauCeti.Probability.millsRatio z
  have hw : 0 < tailMass z := hM ▸ mul_pos hM0 hφ
  have hφe : φ ≤ Real.exp (-(z ^ 2 / 2)) := by
    rw [hφd, gaussianPDFReal_zero_one']
    refine mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ?_)
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  have hzφ : 4 * z * φ ≤ 1 := by
    have h3 : 4 * z ≤ Real.exp (z ^ 2 / 2) := by
      have := Real.add_one_le_exp (z ^ 2 / 2)
      nlinarith
    calc 4 * z * φ ≤ Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2 / 2)) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h4 : tailMass z ≤ φ / z := by
    rw [hM, le_div_iff₀ hz0]; nlinarith
  have hφw : φ / tailMass z = M⁻¹ := by rw [hM]; field_simp
  have h5 : z < M⁻¹ := by rw [lt_inv_comm₀ hz0 hM0]; rw [← one_div, lt_div_iff₀ hz0]; linarith
  have h6 : M⁻¹ ≤ z + 1 / z := by
    rw [inv_le_comm₀ hM0 (by positivity)]
    refine le_trans (le_of_eq ?_) h2.le
    field_simp
    ring
  have hw4 : tailMass z ≤ 1 / 4 := by
    refine h4.trans ?_
    rw [div_le_iff₀ hz0]
    nlinarith
  have h7 : φ / (1 - tailMass z) ≤ 1 / z := by
    rw [div_le_div_iff₀ (by linarith) hz0]
    nlinarith
  have h8 : 0 ≤ φ / (1 - tailMass z) := div_nonneg hφ.le (by linarith)
  refine ⟨hw, hw4, h4, hφe, hφw ▸ h5, ?_, ?_⟩
  · rw [tailGap, ← hφd, hφw]; linarith
  · rw [tailGap, ← hφd, hφw]
    have h9 : M⁻¹ + φ / (1 - tailMass z) ≤ z + 2 / z := by
      have : (2 : ℝ) / z = 1 / z + 1 / z := by ring
      linarith
    have h10 : 0 ≤ M⁻¹ + φ / (1 - tailMass z) := by positivity
    calc _ ≤ (z + 2 / z) ^ 2 := by gcongr
      _ = z ^ 2 + 4 + 4 / z ^ 2 := by field_simp; ring
      _ ≤ z ^ 2 + 8 := by
        have : 4 / z ^ 2 ≤ 4 := div_le_self (by norm_num) (by nlinarith)
        linarith

section logit
variable {K r : ℝ}

theorem logit_nonneg (hK : 0 < K) (y : ℝ) : 0 ≤ logit K r y := by unfold logit; positivity
theorem logit_le_one (hK : 0 < K) (y : ℝ) : logit K r y ≤ 1 := by
  unfold logit
  rw [div_le_one (by positivity)]; linarith
theorem continuous_logit (hK : 0 < K) : Continuous (logit K r) := by
  unfold logit
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity
theorem integrable_logit (hK : 0 < K) : Integrable (logit K r) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono' (continuous_logit hK).aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (logit_nonneg hK y)]; exact logit_le_one hK y)
theorem integrable_id_mul_logit (hK : 0 < K) : Integrable (fun y => y * logit K r y) (gaussianReal 0 1) := by
  refine (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).mono
    (continuous_id.mul (continuous_logit hK)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_mul, id, Real.norm_eq_abs (logit K r y), abs_of_nonneg (logit_nonneg hK y)]
  exact mul_le_of_le_one_right (norm_nonneg _) (logit_le_one hK y)

/-- the lower bound for `w(B - m)` -/
theorem cross_gap (hK : 0 < K) (hr : 0 < r) {z h : ℝ} (hh : r * h = 1) (hz : h ≤ z)
    (hw : ∫ y, logit K r y ∂gaussianReal 0 1 = tailMass z) :
    h ^ 2 / 16 * gaussianPDFReal 0 1 (z + h) ≤
      gaussianPDFReal 0 1 z - ∫ y, y * logit K r y ∂gaussianReal 0 1 := by
  have hh0 : 0 < h := by
    by_contra h'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 h')]
  set G : ℝ → ℝ := fun y => (Ioi z).indicator (fun y => y - z) y - (y * logit K r y - z * logit K r y) with hG
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have i1 : Integrable ((Ioi z).indicator fun y => y - z) (gaussianReal 0 1) :=
    (hid.sub (integrable_const z)).indicator measurableSet_Ioi
  have i2 : Integrable (fun y => y * logit K r y - z * logit K r y) (gaussianReal 0 1) :=
    (integrable_id_mul_logit hK).sub ((integrable_logit hK).const_mul z)
  have hGi : Integrable G (gaussianReal 0 1) := i1.sub i2
  have hGe : ∫ y, G y ∂gaussianReal 0 1 =
      gaussianPDFReal 0 1 z - ∫ y, y * logit K r y ∂gaussianReal 0 1 := by
    rw [hG, integral_sub i1 i2, integral_sub (integrable_id_mul_logit hK) ((integrable_logit hK).const_mul z),
      integral_const_mul, hw, integral_indicator measurableSet_Ioi,
      integral_sub hid.integrableOn (integrable_const z).integrableOn, setIntegral_Ioi_id, setIntegral_const,
      smul_eq_mul, tailMass]
    ring
  have hG0 (y : ℝ) : 0 ≤ G y := by
    have h0 := logit_nonneg (r := r) hK y
    have h1 := logit_le_one (r := r) hK y
    by_cases hy : y ∈ Ioi z
    · rw [hG]; simp only [indicator_of_mem hy]
      nlinarith [mem_Ioi.1 hy]
    · rw [hG]; simp only [indicator_of_notMem hy]
      nlinarith [not_lt.1 hy]
  have hmark : h / 8 * (h / 2 * gaussianPDFReal 0 1 (z + h)) ≤ ∫ y, G y ∂gaussianReal 0 1 := by
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hG0) hGi (h / 8))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rcases le_total (K * Real.exp (r * z)) 1 with hc | hc
    · refine le_trans ?_ (measureReal_mono (s₁ := Icc (z + h / 2) (z + h)) fun y hy => ?_)
      · refine le_trans (le_of_eq (b := (h / 2) * gaussianPDFReal 0 1 (z + h)) rfl) ?_
        have := mul_gaussianPDFReal_le (a := z + h / 2) (b := z + h) (m := z + h) (by linarith)
          fun y hy => pow_le_pow_left₀ (by linarith [hy.1]) hy.2 2
        rwa [show z + h - (z + h / 2) = h / 2 by ring] at this
      · have h1 : K * Real.exp (r * y) ≤ 3 := by
          calc K * Real.exp (r * y) ≤ K * Real.exp (r * z + 1) := by
                have : r * y ≤ r * (z + h) := by gcongr; exact hy.2
                gcongr; linarith
            _ = K * Real.exp (r * z) * Real.exp 1 := by rw [Real.exp_add]; ring
            _ ≤ 1 * 3 := by gcongr
            _ = 3 := one_mul _
        have h2 : logit K r y ≤ 3 / 4 := by
          unfold logit
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h3 : z < y := by linarith [hy.1]
        simp only [mem_ofPred_eq, hG, indicator_of_mem (mem_Ioi.2 h3)]
        nlinarith [hy.1]
    · refine le_trans ?_ (measureReal_mono (s₁ := Icc (z - h) (z - h / 2)) fun y hy => ?_)
      · refine le_trans (le_of_eq (b := (h / 2) * gaussianPDFReal 0 1 (z + h)) rfl) ?_
        have := mul_gaussianPDFReal_le (a := z - h) (b := z - h / 2) (m := z + h) (by linarith)
          fun y hy => pow_le_pow_left₀ (by linarith [hy.1]) (by linarith [hy.2]) 2
        rwa [show z - h / 2 - (z - h) = h / 2 by ring] at this
      · have h1 : 1 ≤ 3 * (K * Real.exp (r * y)) := by
          calc (1 : ℝ) ≤ K * Real.exp (r * z) := hc
            _ ≤ K * Real.exp (r * y + 1) := by
                have : r * (z - h) ≤ r * y := by gcongr; exact hy.1
                gcongr; linarith
            _ = Real.exp 1 * (K * Real.exp (r * y)) := by rw [Real.exp_add]; ring
            _ ≤ 3 * (K * Real.exp (r * y)) := by gcongr
        have h2 : 1 / 4 ≤ logit K r y := by
          unfold logit
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have h3 : ¬ z < y := by linarith [hy.2]
        simp only [mem_ofPred_eq, hG, indicator_of_notMem (show y ∉ Ioi z from h3)]
        nlinarith [hy.2]
  rw [← hGe]
  refine le_trans (le_of_eq ?_) hmark
  ring

/-- Gaussian integration by parts for `ℓ` -/
theorem integral_id_mul_logit (hK : 0 < K) : ∫ y, y * logit K r y ∂gaussianReal 0 1 =
    r * (∫ y, logit K r y ∂gaussianReal 0 1 - ∫ y, logit K r y ^ 2 ∂gaussianReal 0 1) := by
  have h1 (y : ℝ) : HasDerivAt (logit K r) (r * (logit K r y - logit K r y ^ 2)) y := by
    have h2 : HasDerivAt (fun y => K * Real.exp (r * y)) (K * (Real.exp (r * y) * r)) y := by
      simpa using (((hasDerivAt_id y).const_mul r).exp).const_mul K
    have h3 := h2.div (h2.const_add 1) (by positivity)
    refine h3.congr_deriv ?_
    unfold logit
    field_simp
  have i2 : Integrable (fun y => logit K r y ^ 2) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' ((continuous_logit hK).pow 2).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (logit_nonneg hK y) (logit_le_one hK y))
  have hd : deriv (logit K r) = fun y => r * (logit K r y - logit K r y ^ 2) := funext fun y => (h1 y).deriv
  have hi : Integrable (deriv (logit K r)) (gaussianReal 0 1) := by
    rw [hd]; exact ((integrable_logit hK).sub i2).const_mul r
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal _ (fun y => (h1 y).differentiableAt)
    (integrable_id_mul_logit hK) hi, hd, integral_const_mul, integral_sub (integrable_logit hK) i2]

/-- the second moment of `ℓ` for a small product `w e^{r²}` -/
theorem integral_logit_sq_le (hK : 0 < K) {w : ℝ} (hw0 : 0 < w)
    (hw : ∫ y, logit K r y ∂gaussianReal 0 1 = w) (hs : 8 * (w * Real.exp (r ^ 2)) ≤ 1) :
    ∫ y, logit K r y ^ 2 ∂gaussianReal 0 1 ≤ w / 2 := by
  set D : ℝ → ℝ := fun y => w * Real.exp (-(r ^ 2 / 2)) * Real.exp (r * y) with hD
  have hD0 (y) : 0 < D y := by positivity
  have hmgf (t : ℝ) : ∫ y, Real.exp (t * y) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    simpa [mgf] using this
  have hDi : Integrable D (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal r).const_mul _
  have hD1 : ∫ y, D y ∂gaussianReal 0 1 = w := by
    rw [hD, integral_const_mul, hmgf, mul_assoc, ← Real.exp_add]; simp
  have hDs : (fun y => D y ^ 2) = fun y => w ^ 2 * Real.exp (-r ^ 2) * Real.exp (2 * r * y) := by
    funext y
    rw [hD]
    simp only [mul_pow, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * -(r ^ 2 / 2) = -r ^ 2 by push_cast; ring,
      show ((2 : ℕ) : ℝ) * (r * y) = 2 * r * y by push_cast; ring]
  have hD2i : Integrable (fun y => D y ^ 2) (gaussianReal 0 1) := by
    rw [hDs]; exact (integrable_exp_mul_gaussianReal _).const_mul _
  have hD2 : ∫ y, D y ^ 2 ∂gaussianReal 0 1 = w * (w * Real.exp (r ^ 2)) := by
    rw [hDs, integral_const_mul, hmgf, mul_assoc, ← Real.exp_add]; ring_nf
  have hKD : ∀ y, K * Real.exp (r * y) = K / (w * Real.exp (-(r ^ 2 / 2))) * D y := fun y => by
    simp only [hD]; field_simp
  set c := K / (w * Real.exp (-(r ^ 2 / 2)))
  have hc0 : 0 < c := by positivity
  have hc : c ≤ 2 := by
    by_contra hc
    rw [not_le] at hc
    have h1 : 2 * w - 4 * (w * (w * Real.exp (r ^ 2))) ≤ w := by
      have h2 : 2 * w - 4 * (w * (w * Real.exp (r ^ 2))) = ∫ y, (2 * D y - 4 * D y ^ 2) ∂gaussianReal 0 1 := by
        rw [integral_sub (hDi.const_mul 2) (hD2i.const_mul 4), integral_const_mul 2 D,
          integral_const_mul 4 fun y => D y ^ 2, hD1, hD2]
      rw [h2]
      refine le_trans ?_ hw.le
      refine integral_mono ((hDi.const_mul 2).sub (hD2i.const_mul 4)) (integrable_logit hK) fun y => ?_
      have := hD0 y
      rw [logit, hKD, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hc0 this, sq_nonneg (D y), mul_pos (mul_pos hc0 this) (mul_pos this this)]
    nlinarith
  calc _ ≤ ∫ y, 4 * D y ^ 2 ∂gaussianReal 0 1 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (hD2i.const_mul 4)
          (ae_of_all _ fun y => ?_)
        have h1 : logit K r y ≤ 2 * D y := by
          have := hD0 y
          rw [logit, hKD]
          refine (div_le_self (by positivity) (by linarith [mul_pos hc0 this])).trans ?_
          gcongr
        have := logit_nonneg (r := r) hK y
        simp only
        nlinarith
    _ = 4 * (w * (w * Real.exp (r ^ 2))) := by rw [integral_const_mul, hD2]
    _ ≤ w / 2 := by nlinarith

end logit
end SGF
