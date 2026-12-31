module
public import SinkhornGradientFlow.Strip.HeatC
public import SinkhornGradientFlow.Scaling.BandLimit
import SinkhornGradientFlow.Strip.ShiftLimit
import SinkhornGradientFlow.Background.FactorMeasures

/-! # Compact Fourier support with control on a complex neighbourhood

Manuscript, l. 7776–7817: after a narrow Gaussian smoothing the cutoff in frequency costs an arbitrarily small error, on the real space with all
derivatives and on the complex tube. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
namespace SGF.Strip

section multiplier
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrable_pow_mul_multiplier (H : 𝓢(V, ℂ)) {m : V → ℂ} (hm : Measurable m) (hm1 : ∀ ξ, ‖m ξ‖ ≤ 1) (k : ℕ) :
    Integrable fun ξ => ‖ξ‖ ^ k * ‖m ξ * H ξ‖ :=
  (H.integrable_pow_mul volume k).mono' ((by fun_prop : Continuous fun ξ : V => ‖ξ‖ ^ k).aestronglyMeasurable.mul
    (hm.aestronglyMeasurable.mul H.continuous.aestronglyMeasurable).norm) (ae_of_all _ fun ξ => by
      rw [norm_mul, norm_norm, norm_pow, norm_norm, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hm1 ξ)) (by positivity))

theorem norm_iteratedFDeriv_fourier_mul_le (H : 𝓢(V, ℂ)) {m : V → ℂ} (hm : Measurable m) (hm1 : ∀ ξ, ‖m ξ‖ ≤ 1) (k : ℕ) (x : V) :
    ContDiff ℝ ∞ (𝓕 fun ξ => m ξ * H ξ) ∧ ‖iteratedFDeriv ℝ k (𝓕 fun ξ => m ξ * H ξ) x‖ ≤ (2 * Real.pi * ‖innerSL ℝ (E := V)‖) ^ k * ∫ ξ, ‖ξ‖ ^ k * ‖m ξ * H ξ‖ := by
  have h1 : ∀ n : ℕ, (n : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable fun ξ => ‖ξ‖ ^ n * ‖m ξ * H ξ‖ := fun n _ => integrable_pow_mul_multiplier H hm hm1 n
  refine ⟨Real.contDiff_fourier h1, ?_⟩
  rw [Real.iteratedFDeriv_fourier h1 (hm.aestronglyMeasurable.mul H.continuous.aestronglyMeasurable) le_top, Real.fourier_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h1 k le_top).const_mul _) (ae_of_all _ fun ξ => ?_)
  rw [Circle.norm_smul]
  exact (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans_eq (by ring)

/-- the inverse transform of a real function is hermitian -/
theorem conj_fourierInv (g : V → ℝ) (ξ : V) : (starRingEnd ℂ) (𝓕⁻ (fun x => (g x : ℂ)) ξ) = 𝓕⁻ (fun x => (g x : ℂ)) (-ξ) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  congr 2; push_cast; ring

end multiplier

variable {d : ℕ} {l ϱ : ℝ}

/-- the entire extension of `𝓕 h` for a function `h` with exponential moments -/
def fourierC (h : E d → ℂ) (z : CE d) : ℂ := cwave volume (fun ξ => (-(2 * Real.pi)) • ξ) h z

theorem fourierC_toC (h : E d → ℂ) (x : E d) : fourierC h (toC x) = 𝓕 h x := by
  rw [fourierC, cwave_toC, wave, fourier_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  beta_reduce
  rw [real_inner_smul_left, mul_comm Complex.I]

theorem differentiable_fourierC {h : E d → ℂ} (hm : AEStronglyMeasurable h volume) (hi : ∀ R : ℝ, Integrable fun ξ => Real.exp (R * ‖ξ‖) * ‖h ξ‖) : Differentiable ℂ (fourierC h) := by
  refine differentiable_cwave (by fun_prop) hm fun R => ?_
  have := hi (R * (2 * Real.pi))
  refine this.congr (ae_of_all _ fun ξ => ?_)
  beta_reduce
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  ring_nf

theorem norm_fourierC_sub_le {h h' : E d → ℂ} (hm : AEStronglyMeasurable h volume) (hm' : AEStronglyMeasurable h' volume)
    (hi : ∀ R : ℝ, Integrable fun ξ => Real.exp (R * ‖ξ‖) * ‖h ξ‖) (hi' : ∀ R : ℝ, Integrable fun ξ => Real.exp (R * ‖ξ‖) * ‖h' ξ‖) {R : ℝ} {z : CE d} (hz : ‖z‖ ≤ R) :
    ‖fourierC h z - fourierC h' z‖ ≤ ∫ ξ, Real.exp (R * (2 * Real.pi) * ‖ξ‖) * ‖h ξ - h' ξ‖ := by
  have e : ∀ ξ : E d, R * ‖(-(2 * Real.pi)) • ξ‖ = R * (2 * Real.pi) * ‖ξ‖ := fun ξ => by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]; ring
  have hs : ∀ {k : E d → ℂ}, (∀ R : ℝ, Integrable fun ξ => Real.exp (R * ‖ξ‖) * ‖k ξ‖) →
      Integrable fun ξ => Real.exp (R * ‖(-(2 * Real.pi)) • ξ‖) * ‖k ξ‖ := fun hk => by simpa only [e] using hk (R * (2 * Real.pi))
  rw [fourierC, fourierC, cwave_sub (by fun_prop) hm hm' (hs hi) (hs hi') hz]
  refine (norm_cwave_le (R := R) (((hs hi).add (hs hi')).mono' ?_ (ae_of_all _ fun ξ => ?_)) hz).trans_eq ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (hm.sub hm').norm
  · rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
    gcongr; exact norm_sub_le _ _
  · simp only [e]

/-- the Gaussian weight in frequency -/
def gw (r : ℝ) (ξ : E d) : ℂ := ((Real.exp (-(2 * Real.pi ^ 2 * r ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ)

theorem norm_gw (r : ℝ) (ξ : E d) : ‖gw r ξ‖ = Real.exp (-(2 * Real.pi ^ 2 * r ^ 2 * ‖ξ‖ ^ 2)) := by
  rw [gw, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_gw_le (r : ℝ) (ξ : E d) : ‖gw r ξ‖ ≤ 1 := by
  rw [norm_gw]; exact Real.exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity)

theorem continuous_gw (r : ℝ) : Continuous (gw r : E d → ℂ) := by unfold gw; fun_prop

theorem exp_mul_gw_le {r : ℝ} (hr : 0 < r) (R : ℝ) (ξ : E d) : Real.exp (R * ‖ξ‖) * ‖gw r ξ‖ ≤ Real.exp (R ^ 2 / (2 * r ^ 2)) := by
  rw [norm_gw, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : 0 ≤ (R / r - r * ‖ξ‖) ^ 2 := sq_nonneg _
  have h2 : (R / r - r * ‖ξ‖) ^ 2 = R ^ 2 / r ^ 2 - 2 * (R * ‖ξ‖) + r ^ 2 * ‖ξ‖ ^ 2 := by field_simp; ring
  have h3 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h4 : r ^ 2 * ‖ξ‖ ^ 2 ≤ Real.pi ^ 2 * (r ^ 2 * ‖ξ‖ ^ 2) := le_mul_of_one_le_left (by positivity) h3
  have h5 : R ^ 2 / (2 * r ^ 2) = R ^ 2 / r ^ 2 / 2 := by field_simp
  rw [h5]
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ‖ξ‖)]

theorem integrable_exp_mul_multiplier (H : 𝓢(E d, ℂ)) {m : E d → ℂ} (hm : Measurable m) (hm1 : ∀ ξ, ‖m ξ‖ ≤ 1) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    Integrable fun ξ => Real.exp (R * ‖ξ‖) * ‖m ξ * gw r ξ * H ξ‖ := by
  have cw := continuous_gw (d := d) r
  refine (H.integrable.norm.const_mul (Real.exp (R ^ 2 / (2 * r ^ 2)))).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    ((hm.aestronglyMeasurable.mul cw.aestronglyMeasurable).mul H.continuous.aestronglyMeasurable).norm) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_mul]
  calc _ = (Real.exp (R * ‖ξ‖) * ‖gw r ξ‖) * (‖m ξ‖ * ‖H ξ‖) := by ring
    _ ≤ Real.exp (R ^ 2 / (2 * r ^ 2)) * (1 * ‖H ξ‖) := by gcongr; exacts [exp_mul_gw_le hr R ξ, hm1 ξ]
    _ = _ := by rw [one_mul]

/-- the Gaussian smoothing of `𝓕 H` in frequency -/
theorem heat_scaled_eq_fourier (H : 𝓢(E d, ℂ)) {g : E d → ℝ} (hH : ∀ x, 𝓕 (H : E d → ℂ) x = g x) {r : ℝ} (hr : 0 < r) (x : E d) :
    ((heat 1 (fun v => g (r • v)) (r⁻¹ • x) : ℝ) : ℂ) = 𝓕 (fun ξ => gw r ξ * H ξ) x := by
  rw [heat, ← integral_complex_ofReal, fourier_eq_integral]
  have h1 : ∀ w : E d, ((g (r • (r⁻¹ • x + √1 • w)) : ℝ) : ℂ) = ∫ ξ, Complex.exp (((-(2 * Real.pi) * ⟪ξ, x + r • w⟫ : ℝ) : ℂ) * Complex.I) * H ξ := fun w => by
    rw [Real.sqrt_one, one_smul, smul_add, smul_inv_smul₀ hr.ne', ← hH, fourier_eq_integral]
  simp_rw [h1]
  rw [integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    beta_reduce
    rw [integral_mul_const]
    have h2 : ∀ w : E d, Complex.exp (((-(2 * Real.pi) * ⟪ξ, x + r • w⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(2 * Real.pi) * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * (⟪(-(2 * Real.pi) * r) • ξ, w⟫ : ℝ)) := fun w => by
      rw [← Complex.exp_add]; congr 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_left]; push_cast; ring
    simp_rw [h2]
    rw [integral_const_mul, integral_cexp_stdGaussian]
    have h3 : gauss ((-(2 * Real.pi) * r) • ξ) = Real.exp (-(2 * Real.pi ^ 2 * r ^ 2 * ‖ξ‖ ^ 2)) := by
      rw [gauss, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; congr 1; ring
    rw [h3, gw]; ring
  · have h4 : Integrable (fun q : E d × E d => ‖H q.2‖) ((stdGaussian (E d)).prod volume) := by
      have := (integrable_const (μ := stdGaussian (E d)) (1 : ℝ)).mul_prod (H.integrable (μ := volume)).norm
      simpa using this
    refine h4.mono' (Continuous.aestronglyMeasurable (by have := H.continuous; fun_prop)) (ae_of_all _ fun q => ?_)
    rw [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end SGF.Strip
