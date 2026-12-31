module
public import SinkhornGradientFlow.Background.CutBand
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # The Gaussian convolution on functions with a band, and its inverse

Support for the inversion of the Gaussian convolution (manuscript, l. 6425-6488 and l. 10066-10103). A function with a
band is analytic and its derivatives cost powers of the band. The Gaussian convolution can be inverted on such functions
with the cost `e^{K²/2}`, and the inverse is unique among all functions with a band. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {K K' m m' : ℝ} {f f' F u : E d → ℝ}

/-- a band function as the real part of a wave -/
theorem _root_.SGF.Arr.HasBand.exists_rwave (h : HasBand K m f) (hm : 0 ≤ m) : ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧
    Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ Integrable θ ν ∧ (∀ᵐ ξ ∂ν, ‖ξ‖ ≤ K) ∧ ν.real univ ≤ m ∧ f = rwave ν (fun x => x) θ ∧
    Integrable (fun ξ => Real.exp ‖ξ‖ * ‖θ ξ‖) ν ∧ ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, h8, h7, h6⟩ := h.exists_amplitude hm
  refine ⟨ν, θ, h1, h2, h3, hi, hK, h8, factor_eq_rwave h6, ?_, h6⟩
  refine (integrable_const (Real.exp K)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (hK.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ Real.exp K * 1 := by gcongr; exact h3 x
    _ = _ := mul_one _

theorem _root_.SGF.Arr.HasBand.nonneg_mass (h : HasBand K m f) : HasBand K (max m 0) f := h.mono le_rfl (le_max_left _ _)

theorem _root_.SGF.Arr.HasBand.analytic (h : HasBand K m f) : AnalyticOnNhd ℝ f univ := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, h7, h6, h8, -⟩ := h.nonneg_mass.exists_rwave (le_max_right _ _)
  rw [h6]; exact analyticOnNhd_rwave aestronglyMeasurable_id h2.aestronglyMeasurable h8

theorem _root_.SGF.Arr.HasBand.contDiff (h : HasBand K m f) {n : WithTop ℕ∞} : ContDiff ℝ n f := h.analytic.contDiff

theorem _root_.SGF.Arr.HasBand.norm_iteratedFDeriv_le (h : HasBand K m f) (hK : 0 ≤ K) (hm : 0 ≤ m) (n : ℕ) (y : E d) :
    ‖iteratedFDeriv ℝ n f y‖ ≤ K ^ n * m := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK', h7, h6, h8, -⟩ := h.exists_rwave hm
  rw [h6]
  refine (norm_iteratedFDeriv_rwave_le aestronglyMeasurable_id h2.aestronglyMeasurable h8 n y).trans ?_
  refine (integral_mono_of_nonneg (g := fun _ => K ^ n) (ae_of_all _ fun x => by positivity) (integrable_const _) (hK'.mono fun x hx => ?_)).trans ?_
  · exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx n) (h3 x) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · rw [integral_const, smul_eq_mul, mul_comm]; gcongr

theorem _root_.SGF.Arr.HasBand.abs_le (h : HasBand K m f) (hK : 0 ≤ K) (hm : 0 ≤ m) (y : E d) : |f y| ≤ m := by
  simpa using h.norm_iteratedFDeriv_le hK hm 0 y

/-- Gaussian convolution of a plane-wave superposition, before taking real parts -/
theorem integral_wave_shift {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} [SFinite M] {S : Ω → E d} {C : Ω → ℂ} (hS : Measurable S) (hC : Integrable C M)
    (y : E d) : ∫ g, (∫ ω, Complex.exp (Complex.I * (⟪S ω, y + √1 • g⟫ : ℝ)) * C ω ∂M) ∂stdGaussian (E d) =
      ∫ ω, Complex.exp (Complex.I * (⟪S ω, y⟫ : ℝ)) * (C ω * gauss (S ω)) ∂M := by
  have hF : Integrable (Function.uncurry fun (g : E d) (ω : Ω) => Complex.exp (Complex.I * (⟪S ω, y + √1 • g⟫ : ℝ)) * C ω)
      ((stdGaussian (E d)).prod M) := by
    have h1 : Integrable (fun p : E d × Ω => (1 : ℂ) * C p.2) ((stdGaussian (E d)).prod M) :=
      Integrable.mul_prod (integrable_const _) hC
    refine h1.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · refine AEStronglyMeasurable.mul ?_ (by simpa using h1.1)
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Function.uncurry, norm_mul, norm_plane, one_mul, one_mul]
  rw [integral_integral_swap hF]
  congr 1; funext ω
  have : ∀ g : E d, Complex.exp (Complex.I * (⟪S ω, y + √1 • g⟫ : ℝ)) * C ω =
      Complex.exp (Complex.I * (⟪S ω, y⟫ : ℝ)) * C ω * Complex.exp (Complex.I * (⟪S ω, g⟫ : ℝ)) := by
    intro g
    rw [Real.sqrt_one, one_smul, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  simp_rw [this]
  rw [integral_const_mul, integral_cexp_stdGaussian]; ring

/-- the Gaussian convolution keeps the band and the mass -/
theorem _root_.SGF.Arr.HasBand.heat (h : HasBand K m f) (hm : 0 ≤ m) : HasBand K m (heat 1 f) := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, h8, h6, -, -⟩ := h.exists_rwave hm
  have hg : Measurable (gauss : E d → ℝ) := continuous_gauss.measurable
  have h9 : ∀ x, ‖θ x * gauss x‖ ≤ 1 := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
    exact (mul_le_mul (h3 x) (gauss_le_one _) (gauss_pos _).le zero_le_one).trans_eq (one_mul _)
  have h10 : Integrable (fun x => θ x * gauss x) ν :=
    (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ h9)
  have h11 : SGF.heat 1 f = rwave ν (fun x => x) fun x => θ x * gauss x := by
    funext y; conv_lhs => rw [h6]
    exact heat_rwave (S := fun x => x) measurable_id hi y
  rw [h11]
  refine hasBand_re measurable_id h10 (hK.mono fun x hx _ => hx) ?_
  refine (integral_mono h10.norm (integrable_const 1) h9).trans ?_
  simpa using h8

/-- a real density with vanishing Fourier integrals vanishes -/
private theorem ae_zero_real {ν : Measure (E d)} [IsFiniteMeasure ν] {c : E d → ℝ} (hc : Integrable c ν)
    (h : ∀ y, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * (c ξ : ℂ) ∂ν = 0) : c =ᵐ[ν] 0 := by
  have h0 : ∀ {e : E d → ℝ}, Integrable e ν → IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (e x)) := fun he =>
    isFiniteMeasure_withDensity_ofReal he.2
  have := h0 hc
  have := h0 hc.neg
  have hchar : ∀ {e : E d → ℝ}, Integrable e ν → ∀ y, charFun (ν.withDensity fun x => ENNReal.ofReal (e x)) y =
      ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * ((max (e ξ) 0 : ℝ) : ℂ) ∂ν := fun {e} he y => by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀ he.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext ξ
    rw [ENNReal.toReal_ofReal', Complex.real_smul, mul_comm Complex.I, mul_comm]
  have h1 : ν.withDensity (fun x => ENNReal.ofReal (c x)) = ν.withDensity fun x => ENNReal.ofReal ((-c) x) := by
    refine Measure.ext_of_charFun (funext fun y => ?_)
    rw [hchar hc, hchar hc.neg, ← sub_eq_zero]
    have i1 : ∀ {e : E d → ℝ}, Integrable e ν → Integrable (fun ξ => Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * ((max (e ξ) 0 : ℝ) : ℂ)) ν := fun he =>
      integrable_wave_integrand (S := fun x => x) aestronglyMeasurable_id he.pos_part.ofReal y
    rw [← integral_sub (i1 hc) (i1 hc.neg), ← h y]
    congr 1; funext ξ
    rw [← mul_sub, ← Complex.ofReal_sub]; congr 2
    simp only [Pi.neg_apply]
    rcases le_total (c ξ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hfin : ∫⁻ x, ENNReal.ofReal (c x) ∂ν ≠ ⊤ := by
    have := measure_ne_top (ν.withDensity fun x => ENNReal.ofReal (c x)) univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have h2 := (withDensity_eq_iff hc.1.aemeasurable.ennreal_ofReal hc.neg.1.aemeasurable.ennreal_ofReal
    hfin).1 h1
  filter_upwards [h2] with x hx
  simp only [Pi.neg_apply, Pi.zero_apply] at hx ⊢
  rcases lt_trichotomy (c x) 0 with h | h | h
  · rw [ENNReal.ofReal_of_nonpos h.le, eq_comm, ENNReal.ofReal_eq_zero] at hx; linarith
  · exact h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -c x ≤ 0), ENNReal.ofReal_eq_zero] at hx; linarith

/-- a complex density with vanishing Fourier integrals vanishes -/
theorem ae_zero_of_wave {ν : Measure (E d)} [IsFiniteMeasure ν] {c : E d → ℂ} (hc : Integrable c ν)
    (h : ∀ y, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * c ξ ∂ν = 0) : c =ᵐ[ν] 0 := by
  have hc' : Integrable (fun x => (starRingEnd ℂ) (c x)) ν := Complex.conjLIE.integrable_comp_iff.2 hc
  have h' : ∀ y, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * (starRingEnd ℂ) (c ξ) ∂ν = 0 := fun y => by
    have h1 := congrArg (starRingEnd ℂ) (h (-y))
    rw [← integral_conj, map_zero] at h1
    rw [← h1]; congr 1; funext ξ
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_right]; push_cast; congr 2; ring
  have i1 : ∀ {e : E d → ℂ}, Integrable e ν → ∀ y, Integrable (fun ξ => Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * e ξ) ν := fun he y =>
    integrable_wave_integrand (S := fun x => x) aestronglyMeasurable_id he y
  have hre : (fun x => (c x).re) =ᵐ[ν] 0 := ae_zero_real hc.re fun y => by
    have h2 : ∀ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * ((c ξ).re : ℂ) =
        2⁻¹ * (Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * c ξ + Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * (starRingEnd ℂ) (c ξ)) := fun ξ => by
      rw [← mul_add, Complex.add_conj]; push_cast; ring
    simp_rw [h2]
    rw [integral_const_mul, integral_add (i1 hc y) (i1 hc' y), h, h']; simp
  have him : (fun x => (c x).im) =ᵐ[ν] 0 := ae_zero_real hc.im fun y => by
    have h2 : ∀ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * ((c ξ).im : ℂ) =
        (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * c ξ - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * (starRingEnd ℂ) (c ξ)) := fun ξ => by
      rw [← mul_sub, Complex.sub_conj]; push_cast; field_simp
    simp_rw [h2]
    rw [integral_const_mul, integral_sub (i1 hc y) (i1 hc' y), h, h']; simp
  filter_upwards [hre, him] with x h1 h2 using Complex.ext h1 h2

/-- the Gaussian convolution is injective on functions with a band -/
theorem heat_injective (h : HasBand K m f) (h' : HasBand K' m' f') (he : ∀ y, SGF.heat 1 f y = SGF.heat 1 f' y) : f = f' := by
  have a1 := h.nonneg_mass.mono (le_max_left K K') le_rfl
  have a2 := h'.nonneg_mass.mono (le_max_right K K') le_rfl
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, h8, h6, -, h9⟩ := (a1.sub a2 (le_max_right _ _) (le_max_right _ _)).exists_rwave (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hg : Measurable (gauss : E d → ℝ) := continuous_gauss.measurable
  have hi' : Integrable (fun x => θ x * gauss x) ν := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
    exact (mul_le_mul (h3 x) (gauss_le_one _) (gauss_pos _).le zero_le_one).trans_eq (one_mul _)
  have h10 : ∀ y, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * (θ ξ * gauss ξ) ∂ν = 0 := fun y => by
    have h11 := integral_wave_shift (S := fun x => x) measurable_id hi y
    have b : ∀ {e : E d → ℝ} {K m : ℝ}, HasBand K m e → Integrable (fun g => e (y + √1 • g)) (stdGaussian (E d)) := fun {e K m} hb => by
      obtain ⟨U, hU⟩ : ∃ U, ∀ z, |e z| ≤ U := ⟨_, (hb.nonneg_mass.mono (le_max_left K 0) le_rfl).abs_le (le_max_right _ _) (le_max_right _ _)⟩
      exact integrable_comp_shift (hb.contDiff (n := 0)).continuous hU y
    have h12 : ∫ g, ((f (y + √1 • g) - f' (y + √1 • g) : ℝ) : ℂ) ∂stdGaussian (E d) = 0 := by
      rw [integral_complex_ofReal, integral_sub (b h) (b h')]
      have := he y; unfold SGF.heat at this; rw [this]; simp
    rw [← h11, ← h12]; congr 1; funext g; exact (h9 _).symm
  have h13 := ae_zero_of_wave hi' h10
  have h14 : θ =ᵐ[ν] 0 := h13.mono fun x hx => by
    have : (gauss x : ℂ) ≠ 0 := by exact_mod_cast (gauss_pos x).ne'
    simpa [this] using hx
  funext y
  have h15 := h9 y
  rw [integral_congr_ae (g := fun _ => 0) (h14.mono fun x hx => by simp only [Pi.zero_apply] at hx; simp [hx]), integral_zero] at h15
  have : f y - f' y = 0 := by exact_mod_cast h15
  linarith

/-- the inverse heat transform: existence with the cost `e^{K²/2}`, and uniqueness among all functions with a band -/
theorem _root_.SGF.Arr.HasBand.exists_inverse (h : HasBand K m F) (hm : 0 ≤ m) :
    ∃ e : E d → ℝ, HasBand K (m * Real.exp (K ^ 2 / 2)) e ∧ (∀ y, SGF.heat 1 e y = F y) ∧
      ∀ e' : E d → ℝ, (∃ K' m', HasBand K' m' e') → (∀ y, SGF.heat 1 e' y = F y) → e' = e := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK', h8, h6, -, -⟩ := h.exists_rwave hm
  have hg : Measurable (gauss : E d → ℝ) := continuous_gauss.measurable
  let C : E d → ℂ := fun x => θ x * ((gauss x)⁻¹ : ℝ)
  have hCm : Measurable C := by simp only [C]; fun_prop
  have hCb : ∀ᵐ x ∂ν, ‖C x‖ ≤ Real.exp (K ^ 2 / 2) := hK'.mono fun x hx => by
    simp only [C]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (gauss_pos _).le), gauss, ← Real.exp_neg, neg_neg]
    calc _ ≤ 1 * Real.exp (K ^ 2 / 2) := by gcongr; exact h3 x
      _ = _ := one_mul _
  have hC : Integrable C ν := (integrable_const (Real.exp (K ^ 2 / 2))).mono' hCm.aestronglyMeasurable hCb
  have h9 : HasBand K (m * Real.exp (K ^ 2 / 2)) (rwave ν (fun x => x) C) := by
    refine hasBand_re measurable_id hC (hK'.mono fun x hx _ => hx) ?_
    refine (integral_mono_ae hC.norm (integrable_const _) hCb).trans ?_
    rw [integral_const, smul_eq_mul]; gcongr
  have h10 : ∀ y, SGF.heat 1 (rwave ν (fun x => x) C) y = F y := fun y => by
    rw [heat_rwave (S := fun x => x) measurable_id hC, h6]
    congr 1; funext x
    have : (gauss x : ℂ) ≠ 0 := by exact_mod_cast (gauss_pos x).ne'
    simp only [C]; push_cast; field_simp
  exact ⟨_, h9, h10, fun e' ⟨K', m', he'⟩ h' => heat_injective he' h9 fun y => (h' y).trans (h10 y).symm⟩
end SGF.Cut
