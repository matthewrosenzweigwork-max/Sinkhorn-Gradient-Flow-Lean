module
public import SinkhornGradientFlow.Nested.FactorCubes

/-! # N101 (fourier-energy), l. 4510, and N102 (fourier-cut), l. 4534 -/
/-! Also the Fourier transform of `q - p`, l. 4517–4522, and the square completed in l. 4526–4532. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {f g : E d → ℝ}

/-- `σ̂_q(ξ) - σ̂_p(ξ)` with the convention `σ̂(ξ) = ∫ e^{-i x·ξ} dσ(x)` -/
def factorFourier (ε : Coeff) (q p : PTwo (E d)) (f g : E d → ℝ) (ξ : E d) : ℂ :=
  charFun (selfFactor ε q f) (-ξ) - charFun (selfFactor ε p g) (-ξ)

/-- `K̂(ξ) = (2πε)^{d/2} e^{-ε|ξ|²/2}` -/
def kernelFourier (d : ℕ) (ε : Coeff) (ξ : E d) : ℝ := (2 * Real.pi * ε.1) ^ ((d : ℝ) / 2) * Real.exp (-(ε.1 * ‖ξ‖ ^ 2 / 2))

theorem kernelFourier_nonneg (ξ : E d) : 0 ≤ kernelFourier d ε ξ := by
  have := ε.2; unfold kernelFourier; positivity
theorem continuous_kernelFourier : Continuous (kernelFourier d ε) := by unfold kernelFourier; fun_prop

/-- the Gaussian integral used throughout -/
theorem integral_exp_sq_inner {b : ℝ} (hb : 0 < b) (w : E d) :
    ∫ v : E d, Complex.exp (Complex.I * (⟪w, v⟫ : ℝ)) * (Real.exp (-(b * ‖v‖ ^ 2)) : ℝ) =
      ((Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-(‖w‖ ^ 2 / (4 * b))) : ℝ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E d) (b := (b : ℂ)) (by simpa using hb) Complex.I w
  rw [finrank_euclideanSpace_fin] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (h.trans ?_)
  · push_cast; rw [← Complex.exp_add]; congr 1; ring
  · rw [Complex.I_sq, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    push_cast; congr 2; ring

/-- l. 4506–4508: the Fourier transform of `K` -/
theorem kernelFourier_eq (ξ : E d) :
    ∫ x : E d, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℝ))) * (Real.exp (-‖x‖ ^ 2 / (2 * ε.1)) : ℝ) = kernelFourier d ε ξ := by
  have hε := ε.2
  have h := integral_exp_sq_inner (d := d) (b := 1 / (2 * ε.1)) (by positivity) (-ξ)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (h.trans ?_)
  · simp only [inner_neg_left, real_inner_comm ξ v]
    congr 2
    · push_cast; ring
    · congr 2; field_simp
  · rw [kernelFourier, norm_neg]
    congr 3
    · field_simp
    · field_simp; ring

/-- Fourier inversion for `K` -/
theorem kernel_inversion (x y : E d) : ((Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) : ℝ) : ℂ) =
    ((2 * Real.pi : ℂ) ^ d)⁻¹ * ∫ u, (kernelFourier d ε u : ℂ) * Complex.exp (Complex.I * (⟪x - y, u⟫ : ℝ)) := by
  have hε := ε.2
  have h := integral_exp_sq_inner (d := d) (b := ε.1 / 2) (by positivity) (x - y)
  have e : ∫ u, (kernelFourier d ε u : ℂ) * Complex.exp (Complex.I * (⟪x - y, u⟫ : ℝ)) =
      ((2 * Real.pi * ε.1) ^ ((d : ℝ) / 2) : ℝ) * ∫ v : E d, Complex.exp (Complex.I * (⟪x - y, v⟫ : ℝ)) * (Real.exp (-(ε.1 / 2 * ‖v‖ ^ 2)) : ℝ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [kernelFourier]
    rw [show ε.1 * ‖u‖ ^ 2 / 2 = ε.1 / 2 * ‖u‖ ^ 2 by ring]
    push_cast; ring
  rw [e, h, ← Complex.ofReal_mul, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    show 2 * Real.pi * ε.1 * (Real.pi / (ε.1 / 2)) = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; field_simp,
    ← Real.rpow_mul (by positivity), show (2 : ℝ) * (d / 2) = d by ring, Real.rpow_natCast]
  push_cast
  rw [inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]
  congr 1
  field_simp; ring_nf

theorem integrable_kernelFourier : Integrable (kernelFourier d ε) := by
  have hε := ε.2
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d) (b := ((ε.1 / 2 : ℝ) : ℂ)) (by simpa using by positivity) 0 0).norm
  refine Integrable.const_mul (this.congr (ae_of_all _ fun x => ?_)) _
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1; norm_cast; simp; ring

def kernChar (ε : Coeff) (w x y u : E d) : ℂ :=
  (kernelFourier d ε u : ℂ) * (Complex.exp (Complex.I * (⟪x - y, u⟫ : ℝ)) * Complex.exp (-(Complex.I * (⟪x, w⟫ : ℝ))))

theorem norm_kernChar (w x y u : E d) : ‖kernChar ε w x y u‖ = kernelFourier d ε u := by
  have e1 : ‖Complex.exp (Complex.I * (⟪x - y, u⟫ : ℝ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have e2 : ‖Complex.exp (-(Complex.I * (⟪x, w⟫ : ℝ)))‖ = 1 := by
    rw [show -(Complex.I * (⟪x, w⟫ : ℝ)) = ((-⟪x, w⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  rw [kernChar, norm_mul, norm_mul, e1, e2, Complex.norm_real, Real.norm_of_nonneg (kernelFourier_nonneg u), mul_one, mul_one]

theorem integral_kernChar (w x y : E d) : ∫ u, kernChar ε w x y u = (2 * Real.pi : ℂ) ^ d *
    (((Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪x, w⟫ : ℝ)))) := by
  have h : ∫ u, kernChar ε w x y u = (∫ u, (kernelFourier d ε u : ℂ) * Complex.exp (Complex.I * (⟪x - y, u⟫ : ℝ))) *
      Complex.exp (-(Complex.I * (⟪x, w⟫ : ℝ))) := by
    rw [← integral_mul_const]; simp only [kernChar, mul_assoc]
  rw [h, kernel_inversion (ε := ε) x y, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

theorem integrable_kernChar (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (w : E d) :
    Integrable (fun z : (E d × E d) × E d => kernChar ε w z.1.1 z.1.2 z.2) ((μ.prod ν).prod volume) := by
  have hc : Continuous fun z : (E d × E d) × E d => kernChar ε w z.1.1 z.1.2 z.2 := by
    have := continuous_kernelFourier (d := d) (ε := ε)
    unfold kernChar; fun_prop
  have h1 : Integrable (fun z : (E d × E d) × E d => (1 : ℝ) * kernelFourier d ε z.2) ((μ.prod ν).prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod integrable_kernelFourier
  exact h1.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => by rw [norm_kernChar, one_mul])

theorem integral_kernChar_measure (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (w u : E d) :
    ∫ z : E d × E d, kernChar ε w z.1 z.2 u ∂(μ.prod ν) = (kernelFourier d ε u : ℂ) * (charFun ν (-u) * charFun μ (-(w - u))) := by
  have h2 : ∀ z : E d × E d, kernChar ε w z.1 z.2 u = (kernelFourier d ε u : ℂ) *
      (Complex.exp ((⟪z.1, -(w - u)⟫ : ℝ) * Complex.I) * Complex.exp ((⟪z.2, -u⟫ : ℝ) * Complex.I)) := fun z => by
    rw [kernChar, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [inner_sub_left, inner_neg_right, inner_sub_right]
    push_cast; ring
  simp only [h2]
  rw [integral_const_mul, integral_prod_mul (μ := μ) (ν := ν) (fun x : E d => Complex.exp ((⟪x, -(w - u)⟫ : ℝ) * Complex.I))
    (fun y : E d => Complex.exp ((⟪y, -u⟫ : ℝ) * Complex.I)), charFun_apply, charFun_apply, mul_comm (∫ _, _ ∂μ)]

/-- the double integral of `K` against two finite measures and a character -/
theorem integral_kernel_character (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (w : E d) :
    ∫ x, (∫ y, ((Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) : ℝ) : ℂ) ∂ν) * Complex.exp (-(Complex.I * (⟪x, w⟫ : ℝ))) ∂μ =
      ((2 * Real.pi : ℂ) ^ d)⁻¹ * ∫ u, (kernelFourier d ε u : ℂ) * (charFun ν (-u) * charFun μ (-(w - u))) := by
  have hI := integrable_kernChar (ε := ε) μ ν w
  have h3 : ∫ x, (∫ y, (∫ u, kernChar ε w x y u) ∂ν) ∂μ = ∫ u, ∫ z : E d × E d, kernChar ε w z.1 z.2 u ∂(μ.prod ν) :=
    (integral_prod (fun z : E d × E d => ∫ u, kernChar ε w z.1 z.2 u) hI.integral_prod_left).symm.trans
      (integral_integral_swap (f := fun (z : E d × E d) u => kernChar ε w z.1 z.2 u) hI)
  simp only [integral_kernChar_measure, integral_kernChar] at h3
  rw [← h3]
  simp only [integral_const_mul, integral_mul_const]
  rw [inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]

theorem integral_kernel_eq (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫ x, ∫ y, ((Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) : ℝ) : ℂ) ∂ν ∂μ = ((∫⁻ x, ∫⁻ y, gaussK ε x y ∂ν ∂μ).toReal : ℂ) := by
  have hε := ε.2
  have hm : Measurable fun z : E d × E d => Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * ε.1)) := by fun_prop
  have hi : Integrable (fun z : E d × E d => Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * ε.1))) (μ.prod ν) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
  simp only [integral_complex_ofReal]
  congr 1
  rw [← integral_prod (fun z : E d × E d => Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * ε.1))) hi,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (Real.exp_pos _).le) hm.aestronglyMeasurable, lintegral_prod _ (by fun_prop)]
  rfl

theorem IsDualPair.lintegral_gaussK_self (hf : IsDualPair ε q q f f) [SFinite (selfFactor ε q f)] :
    ∫⁻ x, ∫⁻ y, gaussK ε x y ∂selfFactor ε q f ∂selfFactor ε q f = 1 := by
  have hK : Measurable fun z : E d × E d => gaussK ε z.1 z.2 := by unfold gaussK; fun_prop
  have h : optimalPlan ε q q univ = 1 := by
    have := (isCoupling_optimalPlan ε q q).isProbabilityMeasure; exact measure_univ
  rwa [hf.optimalPlan_eq_factor, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_prod _ hK.aemeasurable] at h

theorem integrable_kernelFourier_mul {φ : E d → ℂ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ u, ‖φ u‖ ≤ M) :
    Integrable fun u => (kernelFourier d ε u : ℂ) * φ u :=
  (integrable_kernelFourier (d := d) (ε := ε)).ofReal.mul_bdd (c := M) hφ.aestronglyMeasurable (ae_of_all _ hM)

theorem norm_charFun_mul_le (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s t : E d) :
    ‖charFun μ s * charFun ν t‖ ≤ μ.real univ * ν.real univ := by
  rw [norm_mul]; exact mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) measureReal_nonneg

/-- (fourier-energy), l. 4510 -/
theorem fourier_energy (hf : IsDualPair ε q q f f) (hg : IsDualPair ε p p g g) [IsFiniteMeasure (selfFactor ε q f)]
    [IsFiniteMeasure (selfFactor ε p g)] :
    Integrable (fun ξ => kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2) ∧
    ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2 =
      2 * (1 - (∫⁻ x, ∫⁻ y, gaussK ε x y ∂selfFactor ε p g ∂selfFactor ε q f).toReal) ∧
    ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2 ≤ 2 / ε.1 * sinkhornDiv ε q p := by
  have hε := ε.2
  set σ := selfFactor ε q f with hσ
  set τ := selfFactor ε p g with hτ
  have hc (μ : Measure (E d)) [IsFiniteMeasure μ] : Continuous (charFun μ) := continuous_charFun
  have key (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      ((2 * Real.pi : ℂ) ^ d)⁻¹ * ∫ u, (kernelFourier d ε u : ℂ) * (charFun ν (-u) * charFun μ u) =
        ((∫⁻ x, ∫⁻ y, gaussK ε x y ∂ν ∂μ).toReal : ℂ) := by
    rw [← integral_kernel_eq]
    have := integral_kernel_character (ε := ε) μ ν 0
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, zero_sub, neg_neg] at this
    exact this.symm
  have ig (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable fun u => (kernelFourier d ε u : ℂ) * (charFun ν (-u) * charFun μ u) :=
    integrable_kernelFourier_mul (((hc ν).comp continuous_neg).mul (hc μ)) fun u => norm_charFun_mul_le ν μ _ _
  have e (u : E d) : ((kernelFourier d ε u * ‖factorFourier ε q p f g u‖ ^ 2 : ℝ) : ℂ) =
      ((kernelFourier d ε u : ℂ) * (charFun σ (-u) * charFun σ u) - (kernelFourier d ε u : ℂ) * (charFun σ (-u) * charFun τ u)) -
      ((kernelFourier d ε u : ℂ) * (charFun τ (-u) * charFun σ u) - (kernelFourier d ε u : ℂ) * (charFun τ (-u) * charFun τ u)) := by
    have h1 : ((‖factorFourier ε q p f g u‖ ^ 2 : ℝ) : ℂ) = factorFourier ε q p f g u * (starRingEnd ℂ) (factorFourier ε q p f g u) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (starRingEnd ℂ) (factorFourier ε q p f g u) = charFun σ u - charFun τ u := by
      rw [factorFourier, map_sub, ← charFun_neg, ← charFun_neg, neg_neg]
    rw [Complex.ofReal_mul, h1, h2, factorFourier]; ring
  have i1 := (ig σ σ).sub (ig τ σ)
  have i2 := (ig σ τ).sub (ig τ τ)
  have hsym : ∫⁻ x, ∫⁻ y, gaussK ε x y ∂σ ∂τ = ∫⁻ x, ∫⁻ y, gaussK ε x y ∂τ ∂σ := by
    have hK : Measurable fun z : E d × E d => gaussK ε z.1 z.2 := by unfold gaussK; fun_prop
    rw [lintegral_lintegral_swap hK.aemeasurable]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [gaussK, norm_sub_rev]
  have hint : Integrable (fun ξ => kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2) := by
    have : Integrable (fun ξ => ((kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [e]; exact i1.sub i2
    exact this.re.congr (ae_of_all _ fun _ => rfl)
  have hval : ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, kernelFourier d ε ξ * ‖factorFourier ε q p f g ξ‖ ^ 2 =
      2 * (1 - (∫⁻ x, ∫⁻ y, gaussK ε x y ∂τ ∂σ).toReal) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [e]
    have s1 := integral_sub i1 i2
    have s2 := integral_sub (ig σ σ) (ig τ σ)
    have s3 := integral_sub (ig σ τ) (ig τ τ)
    simp only [Pi.sub_apply] at s1
    rw [s1, s2, s3]
    have k1 := key σ σ; have k2 := key τ σ; have k3 := key σ τ; have k4 := key τ τ
    rw [hf.lintegral_gaussK_self] at k1
    rw [hg.lintegral_gaussK_self] at k4
    rw [hsym] at k2
    push_cast at k1 k2 k3 k4 ⊢
    simp only [ENNReal.toReal_one, Complex.ofReal_one] at k1 k4
    linear_combination k1 - k2 - k3 + k4
  refine ⟨hint, hval, ?_⟩
  rw [hval]
  have h1 := IsDualPair.le_sinkhornDiv hf hg
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

/-- l. 4517–4522 -/
theorem fourier_difference (hf : IsDualPair ε q q f f) (hg : IsDualPair ε p p g g) [IsFiniteMeasure (selfFactor ε q f)]
    [IsFiniteMeasure (selfFactor ε p g)] (ξ : E d) :
    charFun q.meas (-ξ) - charFun p.meas (-ξ) = ((2 * Real.pi : ℂ) ^ d)⁻¹ *
      ∫ u, (kernelFourier d ε u : ℂ) * (factorFourier ε q p f g u * charFun (selfFactor ε q f) (-(ξ - u)) +
        charFun (selfFactor ε p g) (-u) * factorFourier ε q p f g (ξ - u)) := by
  have hc (μ : Measure (E d)) [IsFiniteMeasure μ] : Continuous (charFun μ) := continuous_charFun
  have key {q : PTwo (E d)} {f : E d → ℝ} (hf : IsDualPair ε q q f f) [IsFiniteMeasure (selfFactor ε q f)] :
      charFun q.meas (-ξ) = ((2 * Real.pi : ℂ) ^ d)⁻¹ *
        ∫ u, (kernelFourier d ε u : ℂ) * (charFun (selfFactor ε q f) (-u) * charFun (selfFactor ε q f) (-(ξ - u))) := by
    rw [← integral_kernel_character, charFun_apply]
    have hK : Measurable fun z : E d × E d => gaussK ε z.1 z.2 := by unfold gaussK; fun_prop
    have hmm : Measurable fun x => ∫⁻ y, gaussK ε x y ∂selfFactor ε q f := hK.lintegral_prod_right'
    have hle (x : E d) : ∫⁻ y, gaussK ε x y ∂selfFactor ε q f < ⊤ := by
      refine (lintegral_mono fun y => ?_).trans_lt (by simp : ∫⁻ _, 1 ∂selfFactor ε q f < ⊤)
      refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
      have := ε.2
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    conv_lhs => rw [hf.eq_withDensity_factor]
    rw [integral_withDensity_eq_integral_toReal_smul hmm (ae_of_all _ hle)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), Complex.real_smul]
    congr 2
    rw [inner_neg_right]; push_cast; ring
  rw [key hf, key hg, ← mul_sub]
  congr 1
  rw [← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [factorFourier]; ring
  · exact integrable_kernelFourier_mul (((hc _).comp continuous_neg).mul ((hc _).comp (by fun_prop))) fun u => norm_charFun_mul_le _ _ _ _
  · exact integrable_kernelFourier_mul (((hc _).comp continuous_neg).mul ((hc _).comp (by fun_prop))) fun u => norm_charFun_mul_le _ _ _ _

/-- the Cauchy–Schwarz inequality -/
theorem integral_mul_sq_le {φ ψ : E d → ℝ} (h1 : Integrable fun x => φ x ^ 2) (h2 : Integrable fun x => ψ x ^ 2)
    (h3 : Integrable fun x => φ x * ψ x) : (∫ x, φ x * ψ x) ^ 2 ≤ (∫ x, φ x ^ 2) * ∫ x, ψ x ^ 2 := by
  have h := discrim_le_zero (a := ∫ x, ψ x ^ 2) (b := 2 * ∫ x, φ x * ψ x) (c := ∫ x, φ x ^ 2) fun t => by
    have e : ∫ x, (t * ψ x + φ x) ^ 2 = (∫ x, ψ x ^ 2) * (t * t) + (2 * ∫ x, φ x * ψ x) * t + ∫ x, φ x ^ 2 := by
      have e1 : ∀ x, (t * ψ x + φ x) ^ 2 = t * t * ψ x ^ 2 + 2 * t * (φ x * ψ x) + φ x ^ 2 := fun x => by ring
      simp only [e1]
      have j1 : Integrable fun x => t * t * ψ x ^ 2 + 2 * t * (φ x * ψ x) := (h2.const_mul _).add (h3.const_mul _)
      rw [integral_add j1 h1, integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun x => sq_nonneg _
  rw [discrim] at h
  nlinarith

/-- l. 4524–4531, completing the square -/
theorem integral_shifted_kernel_mul_le {φ : E d → ℝ} (hφ : Continuous φ) (h0 : ∀ v, 0 ≤ φ v) {M : ℝ} (hM : ∀ v, φ v ≤ M) (ξ : E d) :
    ∫ v, kernelFourier d ε (ξ - v) * φ v ≤
      √((2 * Real.pi) ^ d) * Real.exp (ε.1 * ‖ξ‖ ^ 2 / 2) * √(∫ v, kernelFourier d ε v * φ v ^ 2) := by
  have hε := ε.2
  have hkc := continuous_kernelFourier (d := d) (ε := ε)
  set c := (2 * Real.pi * ε.1) ^ ((d : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  have hkpos (v : E d) : 0 < kernelFourier d ε v := mul_pos hc0 (Real.exp_pos _)
  set F : E d → ℝ := fun v => √(kernelFourier d ε v) * φ v with hF
  set G : E d → ℝ := fun v => kernelFourier d ε (ξ - v) / √(kernelFourier d ε v) with hG
  have hF2 (v : E d) : F v ^ 2 = kernelFourier d ε v * φ v ^ 2 := by simp only [hF]; rw [mul_pow, Real.sq_sqrt (hkpos v).le]
  have hG2 (v : E d) : G v ^ 2 = Real.exp (ε.1 * ‖ξ‖ ^ 2) * kernelFourier d ε (v - (2 : ℝ) • ξ) := by
    simp only [hG]
    rw [div_pow, Real.sq_sqrt (hkpos v).le, div_eq_iff (hkpos v).ne']
    simp only [kernelFourier, ← hc]
    have e : Real.exp (-(ε.1 * ‖ξ - v‖ ^ 2 / 2)) ^ 2 = Real.exp (ε.1 * ‖ξ‖ ^ 2) * Real.exp (-(ε.1 * ‖v - (2 : ℝ) • ξ‖ ^ 2 / 2)) * Real.exp (-(ε.1 * ‖v‖ ^ 2 / 2)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [@norm_sub_sq_real, @norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm ξ v]
      simp only [Real.norm_ofNat]
      push_cast; ring
    rw [mul_pow, e]; ring
  have hFG (v : E d) : F v * G v = kernelFourier d ε (ξ - v) * φ v := by
    simp only [hF, hG]; field_simp [(Real.sqrt_pos.2 (hkpos v)).ne']
  have i1 : Integrable fun v => F v ^ 2 := by
    simp only [hF2]
    refine integrable_kernelFourier.mul_bdd (c := M ^ 2) (hφ.pow 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (h0 v) (hM v) 2
  have i2 : Integrable fun v => G v ^ 2 := by
    simp only [hG2]; exact (integrable_kernelFourier.comp_sub_right _).const_mul _
  have i3 : Integrable fun v => F v * G v := by
    simp only [hFG]
    refine (integrable_kernelFourier.comp_sub_left ξ).mul_bdd (c := M) hφ.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (h0 v)]; exact hM v
  have h := integral_mul_sq_le i1 i2 i3
  have hK : ∫ v, kernelFourier d ε v = (2 * Real.pi) ^ d := by
    have h := kernel_inversion (d := d) (ε := ε) 0 0
    simp only [sub_zero, norm_zero, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    rw [integral_complex_ofReal, eq_inv_mul_iff_mul_eq₀ (by simp [Real.pi_ne_zero])] at h
    apply Complex.ofReal_injective
    rw [← h]; simp
  simp only [hF2, hG2, hFG] at h
  rw [integral_const_mul, integral_sub_right_eq_self (kernelFourier d ε), hK] at h
  refine Real.le_sqrt_of_sq_le h |>.trans_eq ?_
  have hI : 0 ≤ ∫ v, kernelFourier d ε v * φ v ^ 2 := integral_nonneg fun v => mul_nonneg (hkpos v).le (sq_nonneg _)
  rw [Real.sqrt_mul hI, Real.sqrt_mul (Real.exp_pos _).le, Real.exp_half]
  ring

/-- (fourier-cut), l. 4534 -/
theorem fourier_cutoff (d : ℕ) (ε : Coeff) {b : ℝ} (hb : 0 < b) (B : ℝ) : ∃ C : ℝ, ∀ q p : PTwo (E d),
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(q.meas + p.meas) ≤ ENNReal.ofReal B → ∀ (R : ℝ) (ξ : E d), ‖ξ‖ ≤ R →
    ‖charFun q.meas (-ξ) - charFun p.meas (-ξ)‖ ≤ C * Real.exp (ε.1 * R ^ 2 / 2) * √(sinkhornDiv ε q p) := by
  have hε := ε.2
  obtain ⟨m, hm⟩ := exists_selfFactor_univ_le d ε hb B
  set m' := max m 0 with hm'
  have hm0 : 0 ≤ m' := le_max_right _ _
  refine ⟨2 * m' * √(2 / ε.1), fun q p hqp R ξ hξ => ?_⟩
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
  obtain ⟨g, hg⟩ := exists_isDualPair_self ε p
  rw [lintegral_add_measure] at hqp
  have hq := hm q f hf (le_self_add.trans hqp)
  have hp := hm p g hg (le_add_self.trans hqp)
  have : IsFiniteMeasure (selfFactor ε q f) := ⟨hq.trans_lt ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (selfFactor ε p g) := ⟨hp.trans_lt ENNReal.ofReal_lt_top⟩
  have hqr : (selfFactor ε q f).real univ ≤ m' := ENNReal.toReal_le_of_le_ofReal hm0 (hq.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hpr : (selfFactor ε p g).real univ ≤ m' := ENNReal.toReal_le_of_le_ofReal hm0 (hp.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨-, -, hE⟩ := fourier_energy hf hg
  rw [fourier_difference hf hg ξ]
  set φ : E d → ℝ := fun v => ‖factorFourier ε q p f g v‖ with hφ
  have hφc : Continuous φ := by
    have h1 : Continuous (charFun (selfFactor ε q f)) := continuous_charFun
    have h2 : Continuous (charFun (selfFactor ε p g)) := continuous_charFun
    simp only [hφ, factorFourier]; fun_prop
  have hφM (v : E d) : φ v ≤ 2 * m' := by
    have h1 := norm_sub_le (charFun (selfFactor ε q f) (-v)) (charFun (selfFactor ε p g) (-v))
    have h2 := norm_charFun_le (μ := selfFactor ε q f) (-v)
    have h3 := norm_charFun_le (μ := selfFactor ε p g) (-v)
    simp only [hφ, factorFourier]; linarith
  have hφ0 (v : E d) : 0 ≤ φ v := norm_nonneg _
  have hkc := continuous_kernelFourier (d := d) (ε := ε)
  set I := √(∫ v, kernelFourier d ε v * φ v ^ 2) with hI
  have hI2 : I ≤ √((2 * Real.pi) ^ d) * (√(2 / ε.1) * √(sinkhornDiv ε q p)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rwa [inv_mul_le_iff₀ (by positivity)] at hE
  have b0 := integral_shifted_kernel_mul_le (ε := ε) hφc hφ0 hφM 0
  have b1 := integral_shifted_kernel_mul_le (ε := ε) hφc hφ0 hφM ξ
  have hsymm (v : E d) : kernelFourier d ε (0 - v) = kernelFourier d ε v := by simp [kernelFourier]
  simp only [hsymm, norm_zero] at b0
  have hR : Real.exp (ε.1 * ‖ξ‖ ^ 2 / 2) ≤ Real.exp (ε.1 * R ^ 2 / 2) := by gcongr
  have hR1 : Real.exp (ε.1 * 0 ^ 2 / 2) ≤ Real.exp (ε.1 * R ^ 2 / 2) := by
    refine Real.exp_le_exp.2 ?_; simp; positivity
  have hsub : ∫ u, kernelFourier d ε u * φ (ξ - u) = ∫ v, kernelFourier d ε (ξ - v) * φ v := by
    rw [← integral_sub_left_eq_self (fun u => kernelFourier d ε u * φ (ξ - u)) volume ξ]
    simp only [sub_sub_cancel]
  have i1 : Integrable fun u => kernelFourier d ε u * φ u :=
    integrable_kernelFourier.mul_bdd (c := 2 * m') hφc.aestronglyMeasurable (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hφ0 v)]; exact hφM v)
  have i2 : Integrable fun u => kernelFourier d ε u * φ (ξ - u) :=
    integrable_kernelFourier.mul_bdd (c := 2 * m') (hφc.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hφ0 _)]; exact hφM _)
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  have hs : √((2 * Real.pi) ^ d) * √((2 * Real.pi) ^ d) = (2 * Real.pi) ^ d := Real.mul_self_sqrt hpi.le
  have hmain : ‖∫ u, (kernelFourier d ε u : ℂ) * (factorFourier ε q p f g u * charFun (selfFactor ε q f) (-(ξ - u)) +
        charFun (selfFactor ε p g) (-u) * factorFourier ε q p f g (ξ - u))‖ ≤
      m' * (∫ u, kernelFourier d ε u * φ u) + m' * ∫ u, kernelFourier d ε u * φ (ξ - u) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine norm_integral_le_of_norm_le ((i1.const_mul _).add (i2.const_mul _)) (ae_of_all _ fun u => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kernelFourier_nonneg u)]
    have h1 : ‖factorFourier ε q p f g u * charFun (selfFactor ε q f) (-(ξ - u)) +
        charFun (selfFactor ε p g) (-u) * factorFourier ε q p f g (ξ - u)‖ ≤ φ u * m' + m' * φ (ξ - u) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((norm_charFun_le _).trans hqr) (norm_nonneg _)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((norm_charFun_le _).trans hpr) (norm_nonneg _)
    calc _ ≤ kernelFourier d ε u * (φ u * m' + m' * φ (ξ - u)) := mul_le_mul_of_nonneg_left h1 (kernelFourier_nonneg u)
      _ = _ := by ring
  have hn : ‖((2 * Real.pi : ℂ) ^ d)⁻¹‖ = ((2 * Real.pi) ^ d)⁻¹ := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hn, inv_mul_le_iff₀ hpi]
  refine hmain.trans ?_
  rw [hsub]
  set s := √((2 * Real.pi) ^ d) with hsd
  set X := Real.exp (ε.1 * R ^ 2 / 2)
  have hX : 0 < X := Real.exp_pos _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hI0 : 0 ≤ I := Real.sqrt_nonneg _
  set Y := √(2 / ε.1) * √(sinkhornDiv ε q p) with hY
  have hYs : s * I ≤ (2 * Real.pi) ^ d * Y := by
    rw [← hs, mul_assoc]; exact mul_le_mul_of_nonneg_left hI2 hs0
  have t0 : ∫ u, kernelFourier d ε u * φ u ≤ X * ((2 * Real.pi) ^ d * Y) := by
    refine b0.trans ?_
    calc _ = Real.exp (ε.1 * 0 ^ 2 / 2) * (s * I) := by ring
      _ ≤ _ := mul_le_mul hR1 hYs (mul_nonneg hs0 hI0) hX.le
  have t1 : ∫ v, kernelFourier d ε (ξ - v) * φ v ≤ X * ((2 * Real.pi) ^ d * Y) := by
    refine b1.trans ?_
    calc _ = Real.exp (ε.1 * ‖ξ‖ ^ 2 / 2) * (s * I) := by ring
      _ ≤ _ := mul_le_mul hR hYs (mul_nonneg hs0 hI0) hX.le
  calc _ ≤ m' * (X * ((2 * Real.pi) ^ d * Y)) + m' * (X * ((2 * Real.pi) ^ d * Y)) := by gcongr
    _ = _ := by rw [hY]; ring

end SGF
