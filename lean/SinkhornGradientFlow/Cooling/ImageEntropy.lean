module
public import SinkhornGradientFlow.Flow.EntropyFlow

/-! # The entropy of an image under an injective map with a Jacobian (l. 10690–10699) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the density of the image -/
theorem image_logDensity {κ : Measure V} [IsProbabilityMeasure κ] (hκ : κ ≪ volume) {Φ : V → V} (hΦ : MeasurableEmbedding Φ) {J : V → ℝ} (hJ : Measurable J)
    (h : (volume.withDensity fun x => ENNReal.ofReal (Real.exp (J x))).map Φ = volume) :
    κ.map Φ ≪ volume ∧ ∀ᵐ x ∂κ, logDensity (κ.map Φ) (Φ x) = logDensity κ x - J x := by
  set ρ := κ.rnDeriv volume with hρ
  have hρm : Measurable ρ := κ.measurable_rnDeriv volume
  have hκρ : κ = volume.withDensity ρ := (Measure.withDensity_rnDeriv_eq κ volume hκ).symm
  set τ : V → ℝ≥0∞ := fun x => ρ x * ENNReal.ofReal (Real.exp (-J x)) with hτ
  have hτm : Measurable τ := hρm.mul hJ.neg.exp.ennreal_ofReal
  set σ : V → ℝ≥0∞ := Function.extend Φ τ 0 with hσ
  have hσm : Measurable σ := hΦ.measurable_extend hτm measurable_zero
  have hσΦ (x : V) : σ (Φ x) = τ x := hΦ.injective.extend_apply _ _ x
  have hexp (x : V) : ENNReal.ofReal (Real.exp (J x)) * τ x = ρ x := by
    simp only [hτ]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  have hmap : κ.map Φ = volume.withDensity σ := by
    ext s hs
    rw [Measure.map_apply hΦ.measurable hs, withDensity_apply _ hs]
    conv_rhs => rw [← h]
    rw [setLIntegral_map hs hσm hΦ.measurable]
    simp only [hσΦ]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hJ.exp.ennreal_ofReal hτm (hΦ.measurable hs)]
    simp only [Pi.mul_apply, hexp]
    conv_lhs => rw [hκρ]
    exact withDensity_apply _ (hΦ.measurable hs)
  have hac : κ.map Φ ≪ volume := by rw [hmap]; exact withDensity_absolutelyContinuous _ _
  refine ⟨hac, ?_⟩
  have h3 : ∀ᵐ y ∂(κ.map Φ), (κ.map Φ).rnDeriv volume y = σ y := by
    refine hac ?_
    rw [hmap]
    exact Measure.rnDeriv_withDensity volume hσm
  have h4 := ae_of_ae_map hΦ.measurable.aemeasurable h3
  have h5 : ∀ᵐ x ∂κ, 0 < ρ x := Measure.rnDeriv_pos hκ
  have h6 : ∀ᵐ x ∂κ, ρ x < ⊤ := hκ (Measure.rnDeriv_lt_top κ volume)
  filter_upwards [h4, h5, h6] with x w4 w5 w6
  rw [logDensity, w4, logDensity, hσΦ]
  simp only [hτ]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (ENNReal.toReal_pos w5.ne' w6.ne).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- comparison with a Gaussian: the entropy is bounded by the second moment -/
theorem neg_integral_logDensity_le {κ : Measure V} [IsProbabilityMeasure κ] (hκ : κ ≪ volume) (hi : Integrable (logDensity κ) κ)
    (h2 : Integrable (fun x => ‖x‖ ^ 2) κ) : -∫ x, logDensity κ x ∂κ ≤ ∫ x, ‖x‖ ^ 2 ∂κ + ∫ x : V, Real.exp (-‖x‖ ^ 2) := by
  set ρ := κ.rnDeriv volume with hρ
  have hρm : Measurable ρ := κ.measurable_rnDeriv volume
  have hκρ : κ = volume.withDensity ρ := (Measure.withDensity_rnDeriv_eq κ volume hκ).symm
  set G : V → ℝ := fun x => Real.exp (-‖x‖ ^ 2) with hG
  have hGi : Integrable G := integrable_exp_neg_norm_sq
  have h5 : ∀ᵐ x ∂κ, 0 < ρ x := Measure.rnDeriv_pos hκ
  have h6 : ∀ᵐ x ∂κ, ρ x < ⊤ := hκ (Measure.rnDeriv_lt_top κ volume)
  have hG0 (x : V) : 0 < G x := Real.exp_pos _
  -- the integral of the quotient
  have hq : ∫⁻ x, ENNReal.ofReal (G x / (ρ x).toReal) ∂κ ≤ ENNReal.ofReal (∫ x, G x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun x => (hG0 x).le)]
    conv_lhs => rw [hκρ]
    rw [lintegral_withDensity_eq_lintegral_mul _ hρm (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top κ volume] with x hx
    rw [Pi.mul_apply]
    by_cases h0 : ρ x = 0
    · rw [h0, zero_mul]; exact zero_le
    · have h7 : 0 < (ρ x).toReal := ENNReal.toReal_pos h0 hx.ne
      rw [ENNReal.ofReal_div_of_pos h7, ENNReal.ofReal_toReal hx.ne, ENNReal.mul_div_cancel h0 hx.ne]
  have hqm : AEStronglyMeasurable (fun x => G x / (ρ x).toReal) κ :=
    ((by fun_prop : Measurable G).div hρm.ennreal_toReal).aestronglyMeasurable
  have hqi : Integrable (fun x => G x / (ρ x).toReal) κ :=
    (lintegral_ofReal_ne_top_iff_integrable hqm (ae_of_all _ fun x => div_nonneg (hG0 x).le ENNReal.toReal_nonneg)).1
      (hq.trans_lt ENNReal.ofReal_lt_top).ne
  have hq' : ∫ x, G x / (ρ x).toReal ∂κ ≤ ∫ x, G x := by
    rw [← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ fun x => div_nonneg (hG0 x).le ENNReal.toReal_nonneg)] at hq
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => (hG0 x).le)).1 hq
  have hle : ∀ᵐ x ∂κ, -logDensity κ x ≤ ‖x‖ ^ 2 + G x / (ρ x).toReal := by
    filter_upwards [h5, h6] with x w5 w6
    have h7 : 0 < (ρ x).toReal := ENNReal.toReal_pos w5.ne' w6.ne
    have h8 := Real.log_le_sub_one_of_pos (div_pos (hG0 x) h7)
    rw [Real.log_div (hG0 x).ne' h7.ne', hG, Real.log_exp] at h8
    rw [logDensity]
    linarith
  rw [← integral_neg]
  refine (integral_mono_ae hi.neg (h2.add hqi) hle).trans ?_
  refine (integral_add h2 hqi).trans_le ?_
  linarith

end SGF.CoolText
