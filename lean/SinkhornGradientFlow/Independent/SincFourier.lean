module
public import SinkhornGradientFlow.Independent.SincProfile
import SinkhornGradientFlow.Independent.SmoothingKernelBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The transform of `k_b` and its convolution with the Gaussian law

Manuscript, l. 9905–9925. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal FourierTransform RealInnerProductSpace
noncomputable section
namespace SGF.CancelText

theorem integrable_kS {b : ℝ} (hb : 0 ≤ b) : Integrable (kS b) := by
  obtain ⟨C, -, h⟩ := kS_bound
  exact integrable_of_decay (continuous_kS b) fun x => h b x hb

/-- `H_b k_b = j₀` -/
theorem integral_kS_gaussian (b : ℝ≥0) (x : ℝ) : ∫ z, kS b (x - z) ∂(gaussianReal 0 b) = j₀ x := by
  have cφ := continuous_phi
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 4) continuous_phi.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by norm_num⟩)
  rw [← kS_zero]
  unfold kS
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  rw [integral_integral_swap]
  · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    rw [integral_const_mul, Smoothing.integral_cos_gaussian]
    have : Real.exp ((b : ℝ) * r ^ 2 / 2) * Real.exp (-((b : ℝ) * r ^ 2 / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e0 : Real.exp (0 * r ^ 2 / 2) = 1 := by simp
    rw [e0]
    linear_combination (phi r * Real.cos (x * r)) * this
  · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (M * Real.exp (8 * b)) ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine ae_of_all _ fun z => (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
      simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
      refine mul_le_mul (hM r ⟨hr.1.le, hr.2⟩) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le M0
      have h2 : r ^ 2 ≤ 16 := by nlinarith [hr.1, hr.2]
      have := b.2
      nlinarith [mul_le_mul_of_nonneg_left h2 b.2]
    · exact measurableSet_le (Continuous.measurable (by unfold Function.uncurry; fun_prop)) measurable_const

/-- the transform of `k_b` as a function on the line -/
@[expose] def psi (b r : ℝ) : ℂ := ((phi r * Real.exp (b * r ^ 2 / 2) : ℝ) : ℂ)

theorem continuous_psi (b : ℝ) : Continuous (psi b) := by have := continuous_phi; unfold psi; fun_prop

theorem hasCompactSupport_psi (b : ℝ) : HasCompactSupport (psi b) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-4 : ℝ)) (b := 4)) fun r hr => by
    have h : 4 ≤ |r| := by
      by_contra h
      exact hr (abs_le.1 (not_le.1 h).le)
    rw [psi, phi_eq_zero h]; simp

theorem integrable_psi (b : ℝ) : Integrable (psi b) := (continuous_psi b).integrable_of_hasCompactSupport (hasCompactSupport_psi b)

theorem fourierInv_psi (b w : ℝ) : 𝓕⁻ (psi b) w = ((2 * kS b (2 * Real.pi * w) : ℝ) : ℂ) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * Real.pi * w := ⟨_, rfl⟩
  have e1 : 𝓕⁻ (psi b) w = ∫ v : ℝ, Complex.exp ((t * v : ℝ) * Complex.I) * psi b v := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, ht]
    congr 3
    push_cast; ring
  have ic (s : ℝ) : Integrable fun v : ℝ => Complex.exp ((s * v : ℝ) * Complex.I) * psi b v := by
    refine (integrable_psi b).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have e2 : ∫ v : ℝ, Complex.exp ((t * v : ℝ) * Complex.I) * psi b v = ∫ v : ℝ, Complex.exp ((-t * v : ℝ) * Complex.I) * psi b v := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [psi, phi_neg]
    congr 2
    · push_cast; ring
    · simp
  have e3 : ∫ v : ℝ, Complex.exp ((t * v : ℝ) * Complex.I) * psi b v = ((∫ v : ℝ, phi v * Real.exp (b * v ^ 2 / 2) * Real.cos (t * v) : ℝ) : ℂ) := by
    have : (2 : ℂ) * ∫ v : ℝ, Complex.exp ((t * v : ℝ) * Complex.I) * psi b v = 2 * ((∫ v : ℝ, phi v * Real.exp (b * v ^ 2 / 2) * Real.cos (t * v) : ℝ) : ℂ) := by
      rw [two_mul]
      nth_rw 2 [e2]
      rw [← integral_add (ic t) (ic (-t)), ← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      rw [← add_mul, show ((-t * v : ℝ) : ℂ) * Complex.I = -((t * v : ℝ) : ℂ) * Complex.I by push_cast; ring, ← Complex.two_cos, psi]
      push_cast; ring
    exact mul_left_cancel₀ two_ne_zero this
  rw [e1, e3, ← ht]
  congr 1
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun v => phi v * Real.exp (b * v ^ 2 / 2) * Real.cos (t * v) := ⟨_, rfl⟩
  have ev (v : ℝ) : F |v| = F v := by
    rcases abs_cases v with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    rw [hF]; simp only [phi_neg, neg_sq, mul_neg, Real.cos_neg]
  have e4 : ∫ v, F v = 2 * ∫ v in Ioi 0, F v := by rw [← integral_comp_abs]; simp only [ev]
  have e5 : ∫ v in Ioi 0, F v = ∫ v in Ioc 0 4, F v := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun v hv => ?_
    have h4 : 4 ≤ |v| := by
      have h0 : 0 < v := hv.1
      rw [abs_of_pos h0]
      by_contra h
      exact hv.2 ⟨h0, (not_le.1 h).le⟩
    rw [hF]; simp only [phi_eq_zero h4, zero_mul]
  rw [← hF, e4, e5, kS, intervalIntegral.integral_of_le (by norm_num), hF]

theorem ft_kS {b : ℝ} (hb : 0 ≤ b) (ξ : ℝ) : ft (kS b) ξ = Real.pi * psi b ξ := by
  have hi : Integrable (𝓕 (psi b)) := by
    have e : 𝓕 (psi b) = fun w => ((2 * kS b (2 * Real.pi * -w) : ℝ) : ℂ) := funext fun w => by
      rw [← fourierInv_psi, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [e]
    refine Integrable.ofReal (Integrable.const_mul ?_ 2)
    have := ((integrable_kS hb).comp_mul_left' (R := -(2 * Real.pi)) (by simp))
    refine this.congr (ae_of_all _ fun w => ?_)
    dsimp only; congr 1; ring
  have h := congrFun (Continuous.fourier_fourierInv_eq (continuous_psi b) (integrable_psi b) hi) ξ
  rw [Real.fourier_eq'] at h
  have e : ∫ v : ℝ, Complex.exp ((-2 * Real.pi * ⟪v, ξ⟫ : ℝ) * Complex.I) • 𝓕⁻ (psi b) v =
      ∫ v : ℝ, (fun x : ℝ => 2 * (Complex.exp (-(Complex.I * x * ξ)) * kS b x)) (2 * Real.pi * v) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, fourierInv_psi]
    push_cast
    rw [show -2 * (Real.pi : ℂ) * (ξ * v) * Complex.I = -(Complex.I * (2 * Real.pi * v) * ξ) by ring]
    ring
  rw [e, Measure.integral_comp_mul_left (fun x : ℝ => 2 * (Complex.exp (-(Complex.I * x * ξ)) * kS b x)) (2 * Real.pi), integral_const_mul] at h
  have hπ := Real.pi_pos
  rw [abs_of_pos (by positivity)] at h
  rw [← h, ft, Complex.real_smul]
  generalize ∫ x : ℝ, Complex.exp (-(Complex.I * x * ξ)) * kS b x = T
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  field_simp

end SGF.CancelText
