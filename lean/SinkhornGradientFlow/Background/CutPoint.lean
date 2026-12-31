module
public import SinkhornGradientFlow.Background.CutConv

/-! # The error of the cutoff at one site

Support for the second Fourier estimate (manuscript, l. 6382-6425 and l. 10064-10069). For one site `z` the error is
`H[u k_a(· - z)](y) - u(z) g(y - z)`, where `k_a` is the kernel of the cutoff. It is a superposition of the frequencies
`ξ + η` with `|ξ| ≥ s/a` and `|η| ≤ K`, damped by `e^{-|ξ+η|²/2}`; hence all derivatives are exponentially small.

Replaced step: the text integrates by parts `d + 1` times in the frequency to get the decay in `|y - z|`. Here the decay
comes from the kernels: with every power `n` the error is at most `C a^{-d} (1 + |y - z|)^{-n}`. The exponential bound is used
for `1 + |y - z| ≤ e^{δ/a²}` and the polynomial bound with a large power beyond. The estimates are the same. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {φ : E d → ℝ} {s s' K : ℝ} {ν : Measure (E d)} {θ : E d → ℂ} {u : E d → ℝ}

/-- the error at one site -/
@[expose] def siteErr (φ : E d → ℝ) (u : E d → ℝ) (a : ℝ) (z y : E d) : ℝ := heat 1 (fun x => u x * ker φ a (x - z)) y - u z * g (y - z)

theorem integral_cexp_gauss (x : E d) : ((gaussConst (E d) : ℝ) : ℂ) * ∫ ζ : E d, Complex.exp (Complex.I * (⟪ζ, x⟫ : ℝ)) * gauss ζ = gauss x := by
  have h := integral_cexp_stdGaussian x
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm (E d), TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) (.of_forall fun _ => by positivity)] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [Complex.real_smul, gauss, gaussConst]
  rw [real_inner_comm]; push_cast; ring_nf

/-- functions of `ξ + η` over the product of the Lebesgue measure and a finite measure -/
theorem integrable_add_prod [IsFiniteMeasure ν] {H : E d → ℝ} (hH : Integrable H) (hc : Continuous H) :
    Integrable (fun p : E d × E d => H (p.1 + p.2)) (volume.prod ν) ∧ ∫ p, H (p.1 + p.2) ∂(volume.prod ν) = ν.real univ * ∫ x, H x := by
  have hm : AEStronglyMeasurable (fun p : E d × E d => H (p.1 + p.2)) (volume.prod ν) := (hc.comp (by fun_prop)).aestronglyMeasurable
  have h1 : Integrable (fun p : E d × E d => H (p.1 + p.2)) (volume.prod ν) := by
    rw [integrable_prod_iff' hm]
    refine ⟨ae_of_all _ fun η => hH.comp_add_right η, ?_⟩
    have : ∀ η : E d, ∫ ξ, ‖H (ξ + η)‖ = ∫ ξ, ‖H ξ‖ := fun η => integral_add_right_eq_self (fun ξ => ‖H ξ‖) η
    simp_rw [this]; exact integrable_const _
  refine ⟨h1, ?_⟩
  rw [integral_prod_symm _ h1]
  have : ∀ η : E d, ∫ ξ, H (ξ + η) = ∫ ξ, H ξ := fun η => integral_add_right_eq_self H η
  simp_rw [this]; rw [integral_const, smul_eq_mul]

/-- the amplitude of the error at the frequency `ξ + η` -/
@[expose] def errAmp (φ : E d → ℝ) (θ : E d → ℂ) (a : ℝ) (z : E d) (p : E d × E d) : ℂ :=
  (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * (((φ (a • p.1) - 1 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪p.1, z⟫ : ℝ))) * θ p.2) * gauss (p.1 + p.2)

theorem siteErr_eq_rwave (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (hu : FactorRep ν θ K u) (z : E d) :
    siteErr φ u a z = rwave (volume.prod ν) (fun p : E d × E d => p.1 + p.2) (errAmp φ θ a z) := by
  have := hu.finite
  set π' : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) with hπ'
  let S : E d × E d → E d := fun p => p.1 + p.2
  have hS : Measurable S := measurable_fst.add measurable_snd
  let q : E d → ℂ := fun ξ => Complex.exp (-(Complex.I * (⟪ξ, z⟫ : ℝ)))
  have hq : Continuous q := by fun_prop
  have hθi : Integrable θ ν := (integrable_const (1 : ℝ)).mono' hu.meas.aestronglyMeasurable (ae_of_all _ hu.phase)
  let C₁ : E d × E d → ℂ := fun p => ((π' : ℂ) * (q p.1 * φ (a • p.1))) * θ p.2
  let C₂ : E d × E d → ℂ := fun p => ((π' : ℂ) * (q p.1 * θ p.2)) * gauss (S p)
  have hC₁ : Integrable C₁ (volume.prod ν) := (((hφ.scaled ha).integrable_mul hq).const_mul (π' : ℂ)).mul_prod hθi
  have hC₁g : Integrable (fun p => C₁ p * gauss (S p)) (volume.prod ν) := by
    refine hC₁.norm.mono' (hC₁.1.mul (Complex.continuous_ofReal.comp (continuous_gauss.comp (by fun_prop))).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (gauss_le_one _)
  have hC₂ : Integrable C₂ (volume.prod ν) := by
    refine ((integrable_add_prod (ν := ν) integrable_gauss_vol continuous_gauss).1.const_mul |π'|).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((hq.measurable.comp measurable_fst).mul (hu.meas.comp measurable_snd)).const_mul _ |>.mul
        (Complex.measurable_ofReal.comp (continuous_gauss.measurable.comp hS))).aestronglyMeasurable
    · simp only [C₂, q]
      rw [norm_mul, norm_mul, norm_mul, norm_plane_neg, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le, Real.norm_eq_abs]
      have := gauss_pos (S p)
      calc _ ≤ |π'| * 1 * gauss (S p) := by gcongr; exact hu.phase _
        _ = _ := by rw [mul_one]
  -- the product `u · k_a(· - z)`
  have e1 : (fun x => u x * ker φ a (x - z)) = rwave (volume.prod ν) S C₁ := by
    funext x
    have h1 : wave (volume.prod ν) S C₁ x = ((u x * ker φ a (x - z) : ℝ) : ℂ) := by
      push_cast
      rw [ker_eq_integral hφ ha, hu.fourier, ← integral_const_mul, mul_comm, ← integral_prod_mul, wave]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have h2 : Complex.exp (Complex.I * (⟪S p, x⟫ : ℝ)) * q p.1 = Complex.exp (Complex.I * (⟪p.1, x - z⟫ : ℝ)) * Complex.exp (Complex.I * (⟪p.2, x⟫ : ℝ)) := by
        simp only [S, q]; rw [← Complex.exp_add, ← Complex.exp_add, inner_add_left, inner_sub_right]; congr 1; push_cast; ring
      simp only [C₁]
      linear_combination ((π' : ℂ) * φ (a • p.1) * θ p.2) * h2
    rw [rwave, h1, Complex.ofReal_re]
  -- the term `u(z) g(y - z)`
  have e2 : ∀ y, wave (volume.prod ν) S C₂ y = ((u z * g (y - z) : ℝ) : ℂ) := fun y => by
    have h1 := integrable_wave_integrand (M := volume.prod ν) hS.aestronglyMeasurable hC₂ y
    rw [wave, integral_prod_symm _ h1]
    have h3 : ∀ η, ∫ ξ, Complex.exp (Complex.I * (⟪S (ξ, η), y⟫ : ℝ)) * C₂ (ξ, η) =
        (π' : ℂ) * (Complex.exp (Complex.I * (⟪η, z⟫ : ℝ)) * θ η) * ∫ ζ : E d, Complex.exp (Complex.I * (⟪ζ, y - z⟫ : ℝ)) * gauss ζ := fun η => by
      rw [← integral_add_right_eq_self (fun ζ : E d => Complex.exp (Complex.I * (⟪ζ, y - z⟫ : ℝ)) * gauss ζ) η, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      have h2 : Complex.exp (Complex.I * (⟪ξ + η, y⟫ : ℝ)) * q ξ = Complex.exp (Complex.I * (⟪η, z⟫ : ℝ)) * Complex.exp (Complex.I * (⟪ξ + η, y - z⟫ : ℝ)) := by
        simp only [q]; rw [← Complex.exp_add, ← Complex.exp_add, inner_sub_right, inner_add_left ξ η z]; congr 1; push_cast; ring
      simp only [C₂, S]
      linear_combination ((π' : ℂ) * θ η * gauss (ξ + η)) * h2
    simp_rw [h3]
    rw [integral_mul_const, integral_const_mul, ← hu.fourier]
    have h4 := integral_cexp_gauss (y - z)
    have h5 : π' = gaussConst (E d) * gaussConst (E d) := by
      rw [gaussConst_eq, ← Real.rpow_add (by positivity), hπ']; congr 1; ring
    rw [h5, g_eq_gauss, ← gaussConst_eq]; push_cast
    linear_combination ((gaussConst (E d) : ℂ) * u z) * h4
  funext y
  have h1 := rwave_sub (M := volume.prod ν) hS.aestronglyMeasurable hC₁g hC₂ y
  have h2 : rwave (volume.prod ν) S C₂ y = u z * g (y - z) := by rw [rwave, e2, Complex.ofReal_re]
  rw [siteErr, e1, heat_rwave hS hC₁, ← h2, h1]
  congr 1; funext p
  simp only [C₁, C₂, S, q, errAmp]; push_cast; ring
end SGF.Cut
