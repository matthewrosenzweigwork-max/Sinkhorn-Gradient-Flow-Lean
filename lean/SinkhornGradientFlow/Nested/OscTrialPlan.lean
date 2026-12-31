module
public import SinkhornGradientFlow.Nested.OscDensity

/-! # The trial plan of the oscillating density, l. 4653–4668 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}

/-- pointwise bound for the entropy of the trial plan -/
theorem trial_entropy_le {K w F δ : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) (hw2 : w ≤ 2) (hF : 0 < F) (hF2 : F ≤ 2) :
    F * ((Real.exp K + δ * w) / (1 + δ)) * Real.log (F * ((Real.exp K + δ * w) / (1 + δ)) / (F * Real.exp K)) -
      F * ((Real.exp K + δ * w) / (1 + δ)) + F * Real.exp K ≤ δ * (4 + 4 * |K| + 2 * Real.exp K) := by
  have hK := Real.exp_pos K
  set s := w / Real.exp K with hs
  have hs0 : 0 ≤ s := by positivity
  have hw' : w = Real.exp K * s := by rw [hs]; field_simp
  have h1δ : 0 < 1 + δ := by linarith
  have h1 := convexOn_klFun.2 (show (1 : ℝ) ∈ Ici 0 from mem_Ici.2 zero_le_one) (show s ∈ Ici (0 : ℝ) from hs0)
    (show 0 ≤ 1 / (1 + δ) by positivity) (show 0 ≤ δ / (1 + δ) by positivity) (by field_simp)
  rw [klFun_one, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
  have e1 : F * ((Real.exp K + δ * w) / (1 + δ)) / (F * Real.exp K) = 1 / (1 + δ) * 1 + δ / (1 + δ) * s := by
    rw [hw']; field_simp
  have e2 : F * ((Real.exp K + δ * w) / (1 + δ)) = F * Real.exp K * (1 / (1 + δ) * 1 + δ / (1 + δ) * s) := by
    rw [hw']; field_simp
  rw [e1, e2]
  set r := 1 / (1 + δ) * 1 + δ / (1 + δ) * s with hr
  have e3 : F * Real.exp K * r * Real.log r - F * Real.exp K * r + F * Real.exp K = F * Real.exp K * klFun r := by
    rw [klFun_apply]; ring
  rw [e3]
  have h2 : Real.exp K * klFun s ≤ 2 + 2 * |K| + Real.exp K := by
    rcases eq_or_lt_of_le hw with h0 | h0
    · have : s = 0 := by rw [hs, ← h0, zero_div]
      rw [this, klFun_zero]; nlinarith [abs_nonneg K]
    · have e4 : Real.exp K * klFun s = w * Real.log w - w * K + Real.exp K - w := by
        rw [klFun_apply, hs, Real.log_div h0.ne' hK.ne', Real.log_exp]; field_simp
      have h3 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos h0
      have h4 : w * Real.log w ≤ w * (w - 1) := mul_le_mul_of_nonneg_left h3 hw
      have h5 : -(w * K) ≤ 2 * |K| := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le K) hw
        nlinarith [abs_nonneg K]
      rw [e4]; nlinarith
  have h3 : 0 ≤ klFun s := klFun_nonneg hs0
  have h4 : δ / (1 + δ) ≤ δ := div_le_self hδ.le (by linarith)
  calc _ ≤ F * Real.exp K * (δ / (1 + δ) * klFun s) := by gcongr
    _ ≤ 2 * Real.exp K * (δ * klFun s) := by gcongr
    _ = 2 * δ * (Real.exp K * klFun s) := by ring
    _ ≤ 2 * δ * (2 + 2 * |K| + Real.exp K) := by gcongr
    _ = _ := by ring

variable (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
include hγ hρ

/-- the trial plan, l. 4653–4668 -/
theorem osc_trialPlan : ∃ C : ℝ, ∀ F : E d → ℝ, Measurable F → (∀ x, 1 / 2 ≤ F x ∧ F x ≤ 2) → ∀ q : PTwo (E d),
    (q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (F x)) → ∀ δ > 0, (∀ x, |gaussAverage ε ρ F x - 1| ≤ δ) →
    ∀ (π₀ π : Measure (E d × E d)) (w : E d → ℝ),
      π₀ = (γ.meas ⊗ₘ gaussRowKernel ε ρ).withDensity (fun z => ENNReal.ofReal (F z.2)) →
      (w = fun x => (1 + δ - gaussAverage ε ρ F x) / δ) →
      π = ENNReal.ofReal (1 / (1 + δ)) • (π₀ + ENNReal.ofReal δ • (γ.meas.withDensity fun x => ENNReal.ofReal (w x)).prod q.meas) →
      π₀.fst = γ.meas.withDensity (fun x => ENNReal.ofReal (gaussAverage ε ρ F x)) ∧ π₀.snd = q.meas ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ 2) ∧ ∫ x, w x ∂γ.meas = 1 ∧ IsCoupling π γ.meas q.meas ∧
      klDiv π π₀ ≤ ENNReal.ofReal (C * δ) := by
  have hKm : Measurable (planLog ε (gaussPot (d := d) ε ρ)) := measurable_planLog measurable_gaussPot
  have hkm : Measurable fun z => Real.exp (planLog ε (gaussPot (d := d) ε ρ) z) := hKm.exp
  have hc := isCoupling_optimalPlan ε γ γ
  rw [optimalPlan_gaussian hγ hρ] at hc
  have iK : Integrable (planLog ε (gaussPot (d := d) ε ρ)) (γ.meas.prod γ.meas) :=
    (integrable_planLog (ε := ε) (integrable_gaussPot (ε := ε) (ρ := ρ) γ) (integrable_gaussPot (ε := ε) (ρ := ρ) γ) (isCoupling_prod _ _)).1
  have mE : ∫⁻ z, ENNReal.ofReal (Real.exp (planLog ε (gaussPot (d := d) ε ρ) z)) ∂(γ.meas.prod γ.meas) = 1 := by
    have h1 : (γ.meas ⊗ₘ gaussRowKernel ε ρ) univ = 1 := by
      have := hc.isProbabilityMeasure; exact measure_univ
    rwa [compProd_planLog hγ hρ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  refine ⟨6 + 4 * ∫ z, |planLog ε (gaussPot ε ρ) z| ∂(γ.meas.prod γ.meas), fun F hFm hFb q hq δ hδ hP π₀ π w hπ₀ hω hπ => ?_⟩
  have h1δ : 0 < 1 + δ := by linarith
  have hF0 : ∀ x, 0 ≤ F x := fun x => by linarith [(hFb x).1]
  have hA := gaussAverage_mem (ε := ε) (ρ := ρ) hFm hFb
  have hAm := measurable_gaussAverage (ε := ε) (ρ := ρ) hFm
  have hωm : Measurable w := by rw [hω]; exact (measurable_const.sub hAm).div_const _
  have hωb : ∀ x, 0 ≤ w x ∧ w x ≤ 2 := fun x => by
    have h1 := abs_le.1 (hP x)
    rw [hω]
    exact ⟨div_nonneg (by linarith) hδ.le, (div_le_iff₀ hδ).2 (by linarith)⟩
  have iF : ∫ x, F x ∂γ.meas = 1 := by
    have h1 : q.meas.real univ = 1 := probReal_univ
    rw [measureReal_def, hq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ hF0) hFm.aestronglyMeasurable] at h1
    exact h1
  have iA : ∫ x, gaussAverage ε ρ F x ∂γ.meas = 1 := by
    rw [integral_gaussAverage hγ hρ hFm (r := 2) fun x => by rw [abs_of_nonneg (hF0 x)]; exact (hFb x).2, iF]
  have hiA : Integrable (gaussAverage ε ρ F) γ.meas := Integrable.of_bound hAm.aestronglyMeasurable 2 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hA x).1])]; exact (hA x).2)
  have iω : ∫ x, w x ∂γ.meas = 1 := by
    rw [hω, integral_div, integral_sub (integrable_const _) hiA, iA, integral_const, probReal_univ, one_smul, add_sub_cancel_left,
      div_self hδ.ne']
  have hiω : Integrable w γ.meas := Integrable.of_bound hωm.aestronglyMeasurable 2 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hωb x).1]; exact (hωb x).2)
  have hωP : IsProbabilityMeasure (γ.meas.withDensity fun x => ENNReal.ofReal (w x)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hiω (ae_of_all _ fun x => (hωb x).1), iω,
      ENNReal.ofReal_one]⟩
  have hfst : π₀.fst = γ.meas.withDensity (fun x => ENNReal.ofReal (gaussAverage ε ρ F x)) := by
    ext A hA'
    rw [Measure.fst_apply hA', hπ₀, withDensity_apply _ (measurable_fst hA'), withDensity_apply _ hA', ← lintegral_indicator (measurable_fst hA'),
      ← lintegral_indicator hA', Measure.lintegral_compProd
        ((show Measurable fun z : E d × E d => ENNReal.ofReal (F z.2) by fun_prop).indicator (measurable_fst hA'))]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, gaussAverage, ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ hF0)]
      · refine lintegral_congr fun y => ?_
        rw [indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' A from hx)]
      · exact Integrable.of_bound hFm.aestronglyMeasurable 2 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact (hFb x).2)
    · rw [indicator_of_notMem hx]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      rw [indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' A from hx)]
  have hsnd : π₀.snd = q.meas := by
    ext A hA'
    have h1 : ∫⁻ y in A, ENNReal.ofReal (F y) ∂γ.meas = ∫⁻ y in A, ENNReal.ofReal (F y) ∂(γ.meas ⊗ₘ gaussRowKernel ε ρ).map Prod.snd := by
      rw [show (γ.meas ⊗ₘ gaussRowKernel ε ρ).map Prod.snd = γ.meas from hc.snd_eq]
    rw [Measure.snd_apply hA', hπ₀, withDensity_apply _ (measurable_snd hA'), hq, withDensity_apply _ hA', h1,
      setLIntegral_map hA' (by fun_prop) measurable_snd]
  have hcp : IsCoupling π γ.meas q.meas := by
    constructor
    · have e1 : π.fst = ENNReal.ofReal (1 / (1 + δ)) • (π₀.fst + ENNReal.ofReal δ • γ.meas.withDensity fun x => ENNReal.ofReal (w x)) := by
        rw [hπ, Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable]
        congr 3
        exact Measure.fst_prod
      rw [e1, hfst, ← withDensity_smul _ hωm.ennreal_ofReal, ← withDensity_add_left hAm.ennreal_ofReal,
        ← withDensity_smul _ (hAm.ennreal_ofReal.add (hωm.ennreal_ofReal.const_smul _))]
      refine (withDensity_congr_ae (ae_of_all _ fun x => ?_)).trans withDensity_one
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.one_apply]
      rw [← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_add (by linarith [(hA x).1]) (mul_nonneg hδ.le (hωb x).1),
        ← ENNReal.ofReal_mul (by positivity), hω]
      rw [show 1 / (1 + δ) * (gaussAverage ε ρ F x + δ * ((1 + δ - gaussAverage ε ρ F x) / δ)) = 1 by field_simp; ring, ENNReal.ofReal_one]
    · have e1 : π.snd = ENNReal.ofReal (1 / (1 + δ)) • (π₀.snd + ENNReal.ofReal δ • q.meas) := by
        rw [hπ, Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable]
        congr 3
        exact Measure.snd_prod
      rw [e1, hsnd]
      nth_rewrite 1 [← one_smul ℝ≥0∞ q.meas]
      rw [← add_smul, smul_smul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hδ.le, ← ENNReal.ofReal_mul (by positivity),
        one_div, inv_mul_cancel₀ h1δ.ne', ENNReal.ofReal_one, one_smul]
  refine ⟨hfst, hsnd, hωb, iω, hcp, ?_⟩
  -- densities with respect to `γ ⊗ γ`
  set K := planLog ε (gaussPot (d := d) ε ρ) with hK
  set a : E d × E d → ℝ := fun z => F z.2 * ((Real.exp (K z) + δ * w z.1) / (1 + δ)) with ha
  set b : E d × E d → ℝ := fun z => F z.2 * Real.exp (K z) with hb
  have ha0 : ∀ z, 0 ≤ a z := fun z => mul_nonneg (hF0 _) (div_nonneg (add_nonneg (Real.exp_pos _).le (mul_nonneg hδ.le (hωb _).1)) h1δ.le)
  have hb0 : ∀ z, 0 < b z := fun z => mul_pos (by linarith [(hFb z.2).1]) (Real.exp_pos _)
  have hbm : Measurable b := (hFm.comp measurable_snd).mul hkm
  have ham : Measurable a := (hFm.comp measurable_snd).mul ((hkm.add ((hωm.comp measurable_fst).const_mul δ)).div_const _)
  have e0 : π₀ = (γ.meas.prod γ.meas).withDensity fun z => ENNReal.ofReal (b z) := by
    rw [hπ₀, compProd_planLog hγ hρ, ← withDensity_mul _ hkm.ennreal_ofReal (by fun_prop)]
    refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.mul_apply, hb]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have e1 : π = (γ.meas.prod γ.meas).withDensity fun z => ENNReal.ofReal (a z) := by
    rw [hπ, e0, hq, prod_withDensity hωm.ennreal_ofReal hFm.ennreal_ofReal, ← withDensity_smul _ (by fun_prop),
      ← withDensity_add_left hbm.ennreal_ofReal, ← withDensity_smul _ (by fun_prop)]
    refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (hωb _).1, ← ENNReal.ofReal_mul hδ.le,
      ← ENNReal.ofReal_add (hb0 z).le (mul_nonneg hδ.le (mul_nonneg (hωb _).1 (hF0 _))), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [ha, hb]; ring
  have hπP : IsProbabilityMeasure π := hcp.isProbabilityMeasure
  have hπ₀P : IsProbabilityMeasure π₀ := ⟨by
    have h1 : π₀.snd univ = 1 := by rw [hsnd]; exact measure_univ
    rwa [Measure.snd_univ] at h1⟩
  have hdm : Measurable fun z => ENNReal.ofReal (a z / b z) := (ham.div hbm).ennreal_ofReal
  have e2 : π = π₀.withDensity fun z => ENNReal.ofReal (a z / b z) := by
    rw [e0, e1, ← withDensity_mul _ hbm.ennreal_ofReal hdm]
    refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hb0 z).le, mul_div_cancel₀ _ (hb0 z).ne']
  have hac : π ≪ π₀ := by rw [e2]; exact withDensity_absolutelyContinuous _ _
  have i3 : Integrable (fun z => Real.exp (K z)) (γ.meas.prod γ.meas) := ⟨hkm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => (Real.exp_pos _).le), mE]; exact ENNReal.one_lt_top⟩
  have i4 : Integrable (fun z => 4 + 4 * |K z|) (γ.meas.prod γ.meas) := (integrable_const _).add (iK.abs.const_mul 4)
  have i2 : Integrable (fun z => δ * (4 + 4 * |K z| + 2 * Real.exp (K z))) (γ.meas.prod γ.meas) := (i4.add (i3.const_mul 2)).const_mul δ
  have e3 : ∫ z, Real.exp (K z) ∂(γ.meas.prod γ.meas) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (Real.exp_pos _).le) hkm.aestronglyMeasurable, mE, ENNReal.toReal_one]
  have hkl : Measurable fun z => ENNReal.ofReal (klFun (a z / b z)) := (measurable_klFun.comp (ham.div hbm)).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc _ = ∫⁻ z, ENNReal.ofReal (klFun (a z / b z)) ∂π₀ := by
        have h2 := Measure.rnDeriv_withDensity π₀ hdm
        rw [← e2] at h2
        refine lintegral_congr_ae ?_
        filter_upwards [h2] with z hz
        rw [hz, ENNReal.toReal_ofReal (div_nonneg (ha0 z) (hb0 z).le)]
    _ = ∫⁻ z, ENNReal.ofReal (b z * klFun (a z / b z)) ∂(γ.meas.prod γ.meas) := by
        rw [e0, lintegral_withDensity_eq_lintegral_mul _ hbm.ennreal_ofReal hkl]
        refine lintegral_congr fun z => ?_
        rw [Pi.mul_apply, ENNReal.ofReal_mul (hb0 z).le]
    _ ≤ ∫⁻ z, ENNReal.ofReal (δ * (4 + 4 * |K z| + 2 * Real.exp (K z))) ∂(γ.meas.prod γ.meas) := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        refine le_trans (le_of_eq ?_) (trial_entropy_le (K := K z) hδ (hωb z.1).1 (hωb z.1).2 (by linarith [(hFb z.2).1]) (hFb z.2).2)
        change b z * klFun (a z / b z) = a z * Real.log (a z / b z) - a z + b z
        have := (hb0 z).ne'
        rw [klFun_apply]; field_simp; ring
    _ = ENNReal.ofReal (∫ z, δ * (4 + 4 * |K z| + 2 * Real.exp (K z)) ∂(γ.meas.prod γ.meas)) :=
        (ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun z => by positivity)).symm
    _ = _ := by
        congr 1
        rw [integral_const_mul, integral_add i4 (i3.const_mul 2), integral_add (integrable_const _) (iK.abs.const_mul 4), integral_const_mul,
          integral_const_mul, e3, integral_const, probReal_univ, one_smul]
        ring

end SGF
