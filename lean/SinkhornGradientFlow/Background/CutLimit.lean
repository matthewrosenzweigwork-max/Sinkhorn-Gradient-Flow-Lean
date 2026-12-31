module
public import SinkhornGradientFlow.Background.CutInverse
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The inverse heat transform on one band is continuous for pointwise convergence

Support for Section 5.4 (manuscript, l. 6466-6470 and 6537-6538, N141) and Section 8.2 (l. 10084-10094, N217). On functions with
frequencies in `|ξ| ≤ K` the inverse of the heat operator is the convolution with an integrable kernel, whose Fourier
transform is `e^{|ξ|²/2}` on that ball. Pointwise convergence of `H e_n` with one bound of the masses therefore implies
pointwise convergence of `e_n`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff FourierTransform SchwartzMap
noncomputable section
namespace SGF.Cut
open SGF.Arr

/-- an integrable kernel with Fourier transform `e^{|ξ|²/2}` for `|ξ| ≤ K` -/
theorem exists_deconvolution (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ℝ) :
    ∃ M : V → ℂ, Integrable M ∧ ∀ ξ : V, ‖ξ‖ ≤ K → ∫ x, Complex.exp (-(Complex.I * (⟪ξ, x⟫ : ℝ))) * M x = ((gauss ξ)⁻¹ : ℝ) := by
  let χ : ContDiffBump (0 : V) := ⟨|K| + 1, |K| + 2, by positivity, by linarith⟩
  let ψ : V → ℂ := fun η => ((χ ((2 * Real.pi) • η) * Real.exp (‖(2 * Real.pi) • η‖ ^ 2 / 2) : ℝ) : ℂ)
  have hs : ContDiff ℝ ∞ fun η : V => (2 * Real.pi) • η := contDiff_const_smul _
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp ((χ.contDiff.comp hs).mul (((contDiff_norm_sq ℝ).comp hs).div_const 2).exp)
  have hc : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (|K| + 2)) fun η hη => ?_
    have h1 : χ ((2 * Real.pi) • η) ≠ 0 := fun h => hη (by simp only [ψ, h, zero_mul, Complex.ofReal_zero])
    have h2 : (2 * Real.pi) • η ∈ Metric.ball (0 : V) (|K| + 2) := by
      have : (2 * Real.pi) • η ∈ Function.support χ := h1
      rwa [χ.support_eq] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    rw [mem_closedBall_zero_iff]
    have := Real.pi_gt_three
    nlinarith [norm_nonneg η]
  let S : 𝓢(V, ℂ) := hc.toSchwartzMap hψ
  have hS : 𝓕 ((𝓕⁻ S : 𝓢(V, ℂ)) : V → ℂ) = ψ := by
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]; rfl
  refine ⟨(𝓕⁻ S : 𝓢(V, ℂ)), (𝓕⁻ S : 𝓢(V, ℂ)).integrable, fun ξ hξ => ?_⟩
  have h1 := congrFun hS ((2 * Real.pi)⁻¹ • ξ)
  rw [Real.fourier_eq'] at h1
  have h2 : (2 * Real.pi) • (2 * Real.pi)⁻¹ • ξ = ξ := smul_inv_smul₀ (by positivity) ξ
  have h3 : χ ξ = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hξ.trans (by change K ≤ |K| + 1; linarith [le_abs_self K]))
  simp only [ψ, h2, h3, one_mul] at h1
  rw [show ((gauss ξ)⁻¹ : ℝ) = Real.exp (‖ξ‖ ^ 2 / 2) by rw [gauss, Real.exp_neg, inv_inv], ← h1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right, real_inner_comm ξ x]
  have : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ξ, x⟫) = -⟪ξ, x⟫ := by field_simp
  rw [this]; push_cast; ring

variable {d : ℕ} {K m : ℝ}

/-- the inversion formula -/
theorem _root_.SGF.Arr.HasBand.eq_convolution {f : E d → ℝ} (h : HasBand K m f) {M : E d → ℂ} (hM : Integrable M)
    (hK : ∀ ξ : E d, ‖ξ‖ ≤ K → ∫ x, Complex.exp (-(Complex.I * (⟪ξ, x⟫ : ℝ))) * M x = ((gauss ξ)⁻¹ : ℝ)) (y : E d) :
    (f y : ℂ) = ∫ x, M x * (heat 1 f (y - x) : ℝ) := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK', h7, h6, h8, h9⟩ := h.nonneg_mass.exists_rwave (le_max_right _ _)
  have hg : Measurable (gauss : E d → ℝ) := continuous_gauss.measurable
  have hgi : Integrable (fun ξ => θ ξ * gauss ξ) ν := by
    refine hi.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (gauss_le_one _)
  -- the transform of the heat extension, as a complex identity
  have hw : ∀ y, (heat 1 f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * (θ ξ * gauss ξ) ∂ν := fun y => by
    have e1 : heat 1 f y = (wave ν (fun x => x) (fun ξ => θ ξ * gauss ξ) y).re := by
      rw [h6]; exact heat_rwave measurable_id hi y
    have e2 : rwave ν (fun x => x) (fun ξ => -Complex.I * θ ξ) = fun _ => 0 := funext fun y => by
      have : wave ν (fun x => x) (fun ξ => -Complex.I * θ ξ) y = -Complex.I * f y := by
        rw [h9, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x => ?_); simp only; ring
      rw [rwave, this]; simp
    have e3 := heat_rwave (S := fun x : E d => x) measurable_id (hi.const_mul (-Complex.I)) y
    rw [e2] at e3
    have e4 : wave ν (fun x => x) (fun ξ => -Complex.I * θ ξ * gauss ξ) y = -Complex.I * wave ν (fun x => x) (fun ξ => θ ξ * gauss ξ) y := by
      rw [wave, wave, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x => ?_); simp only; ring
    have e5 : (wave ν (fun x => x) (fun ξ => θ ξ * gauss ξ) y).im = 0 := by
      have e6 : heat 1 (fun _ : E d => (0 : ℝ)) y = 0 := by simp [heat]
      rw [e6, rwave, e4] at e3
      simpa using e3.symm
    refine (Complex.ext ?_ ?_ : _ = wave ν (fun x => x) (fun ξ => θ ξ * gauss ξ) y)
    · rw [Complex.ofReal_re, e1]
    · rw [Complex.ofReal_im, e5]
  have hF : Integrable (Function.uncurry fun (x : E d) (ξ : E d) => M x * (Complex.exp (Complex.I * (⟪ξ, y - x⟫ : ℝ)) * (θ ξ * gauss ξ))) (volume.prod ν) := by
    refine (hM.mul_prod hgi).norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · have e : Continuous fun p : E d × E d => Complex.exp (Complex.I * (⟪p.2, y - p.1⟫ : ℝ)) := by fun_prop
      exact hM.1.comp_fst.mul (e.aestronglyMeasurable.mul hgi.1.comp_snd)
    · simp only [Function.uncurry, norm_mul]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have e7 : ∀ x, M x * (heat 1 f (y - x) : ℝ) = ∫ ξ, M x * (Complex.exp (Complex.I * (⟪ξ, y - x⟫ : ℝ)) * (θ ξ * gauss ξ)) ∂ν := fun x => by
    rw [hw, integral_const_mul]
  simp_rw [e7]
  rw [integral_integral_swap hF, h9]
  refine integral_congr_ae (hK'.mono fun ξ hξ => ?_)
  have e8 : ∀ x, M x * (Complex.exp (Complex.I * (⟪ξ, y - x⟫ : ℝ)) * (θ ξ * gauss ξ)) =
      Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * (θ ξ * gauss ξ) * (Complex.exp (-(Complex.I * (⟪ξ, x⟫ : ℝ))) * M x) := fun x => by
    rw [inner_sub_right, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]; ring
  simp_rw [e8]
  rw [integral_const_mul, hK ξ hξ]
  have h0 : (gauss ξ : ℂ) ≠ 0 := by exact_mod_cast (gauss_pos ξ).ne'
  push_cast
  field_simp

/-- **`H⁻¹` is continuous on one band** -/
theorem tendsto_of_heat {e : ℕ → E d → ℝ} {e' : E d → ℝ} (he : ∀ n, HasBand K m (e n)) (he' : HasBand K m e')
    (h : ∀ y, Tendsto (fun n => heat 1 (e n) y) atTop (𝓝 (heat 1 e' y))) (y : E d) : Tendsto (fun n => e n y) atTop (𝓝 (e' y)) := by
  obtain ⟨M, hM, hK⟩ := exists_deconvolution (E d) (max K 0)
  have hb : ∀ {f : E d → ℝ}, HasBand K m f → HasBand (max K 0) (max m 0) f := fun h => h.mono (le_max_left _ _) (le_max_left _ _)
  have hr : ∀ {f : E d → ℝ}, HasBand K m f → (f y : ℂ) = ∫ x, M x * (heat 1 f (y - x) : ℝ) := fun h => (hb h).eq_convolution hM hK y
  have h1 : Tendsto (fun n => ∫ x, M x * (heat 1 (e n) (y - x) : ℝ)) atTop (𝓝 (∫ x, M x * (heat 1 e' (y - x) : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖M x‖ * max m 0) (fun n => ?_) (hM.norm.mul_const _)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have h2 : Continuous (heat 1 (e n)) := ((hb (he n)).heat (le_max_right _ _)).contDiff (n := 0) |>.continuous
      exact hM.1.mul (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact ((hb (he n)).heat (le_max_right _ _)).abs_le (le_max_right _ _) (le_max_right _ _) _
    · exact ((Complex.continuous_ofReal.tendsto _).comp (h (y - x))).const_mul (M x)
  simp_rw [← hr (he _), ← hr he'] at h1
  exact (Complex.continuous_re.tendsto _).comp h1
end SGF.Cut
