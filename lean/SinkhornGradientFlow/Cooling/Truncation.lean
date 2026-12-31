module
public import SinkhornGradientFlow.Cooling.EntropyIdentity
public import SinkhornGradientFlow.Cooling.RowMoment
public import SinkhornGradientFlow.Cooling.Mesh

/-! # The truncation of the initial density (l. 2357–2365 and 10677–10719) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the normalized restriction of a measure to a set of positive measure -/
@[expose] def normRestrict (ν : Measure V) (A : Set V) : Measure V := (ENNReal.ofReal (ν.real A))⁻¹ • ν.restrict A

theorem isProbabilityMeasure_normRestrict {ν : Measure V} [IsProbabilityMeasure ν] {A : Set V} (hu : 0 < ν.real A) :
    IsProbabilityMeasure (normRestrict ν A) := ⟨by
  rw [normRestrict, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ofReal_measureReal]
  exact ENNReal.inv_mul_cancel (fun h => hu.ne' (by simp [measureReal_def, h])) (measure_ne_top _ _)⟩

theorem integral_normRestrict (ν : Measure V) (A : Set V) (h : V → ℝ) :
    ∫ x, h x ∂(normRestrict ν A) = (ν.real A)⁻¹ * ∫ x in A, h x ∂ν := by
  rw [normRestrict, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul]

theorem Integrable.normRestrict {ν : Measure V} {A : Set V} (hu : 0 < ν.real A) {h : V → ℝ} (hi : Integrable h ν) :
    Integrable h (normRestrict ν A) :=
  hi.integrableOn.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hu).ne')

/-- the logarithm of the density is bounded after the truncation -/
theorem truncation_bound {ν : Measure V} [IsProbabilityMeasure ν] {f : V → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hd : ν = volume.withDensity fun x => ENNReal.ofReal (f x)) {R : ℝ} {A : Set V} (hAm : MeasurableSet A) (hA : ∀ x ∈ A, ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R)
    (hu : 1 / 2 ≤ ν.real A) : normRestrict ν A ≪ volume ∧ (∀ᵐ x ∂(normRestrict ν A), ‖x‖ ≤ R) ∧
      ∃ L : ℝ, ∀ᵐ x ∂(normRestrict ν A), |logDensity (normRestrict ν A) x| ≤ L := by
  set u := ν.real A with hu'
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := measureReal_le_one
  have hκν : normRestrict ν A ≪ ν.restrict A := Measure.smul_absolutelyContinuous
  have hmem : ∀ᵐ x ∂(normRestrict ν A), x ∈ A := hκν (ae_restrict_mem hAm)
  have hac : normRestrict ν A ≪ volume := (hκν.trans Measure.absolutelyContinuous_restrict).trans
    (hd ▸ withDensity_absolutelyContinuous _ _)
  refine ⟨hac, hmem.mono fun x hx => (hA x hx).1, |Real.log (2 * R)| + |Real.log R⁻¹|, ?_⟩
  set σ : V → ℝ≥0∞ := A.indicator fun x => (ENNReal.ofReal u)⁻¹ * ENNReal.ofReal (f x) with hσ
  have hσm : Measurable σ := (measurable_const.mul hf.ennreal_ofReal).indicator hAm
  have hκσ : normRestrict ν A = volume.withDensity σ := by
    rw [hσ, withDensity_indicator hAm, show (fun x => (ENNReal.ofReal u)⁻¹ * ENNReal.ofReal (f x)) = (ENNReal.ofReal u)⁻¹ • fun x => ENNReal.ofReal (f x) from rfl,
      withDensity_smul _ hf.ennreal_ofReal, ← restrict_withDensity hAm, ← hd, normRestrict]
  have h1 : ∀ᵐ x ∂(normRestrict ν A), (normRestrict ν A).rnDeriv volume x = σ x := by
    refine hac ?_
    rw [hκσ]
    exact Measure.rnDeriv_withDensity volume hσm
  filter_upwards [hmem, h1] with x hx h2
  obtain ⟨-, h3, h4⟩ := hA x hx
  rw [logDensity, h2, hσ, indicator_of_mem hx, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hu0.le, ENNReal.toReal_ofReal (hf0 x)]
  rcases (hf0 x).eq_or_lt with h5 | h5
  · rw [← h5, mul_zero, Real.log_zero, abs_zero]; positivity
  have hR : 0 < R := h5.trans_le h4
  have h6 : 0 < u⁻¹ * f x := by positivity
  have h7 : u⁻¹ ≤ 2 := by rw [inv_le_comm₀ hu0 two_pos]; linarith
  have h8 : 1 ≤ u⁻¹ := (one_le_inv₀ hu0).2 hu1
  have h9 : Real.log (u⁻¹ * f x) ≤ Real.log (2 * R) := Real.log_le_log h6 (by gcongr)
  have h10 : Real.log R⁻¹ ≤ Real.log (u⁻¹ * f x) := Real.log_le_log (inv_pos.2 hR) (by nlinarith)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log R⁻¹), abs_nonneg (Real.log (2 * R))]
  · linarith [le_abs_self (Real.log (2 * R)), abs_nonneg (Real.log R⁻¹)]

/-- the weighted integral of the derivative of a function that is bounded above -/
theorem integral_coeff_mul_le {e : ℝ → Coeff} (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {H D : ℝ → ℝ} (hDm : Measurable D)
    (hDB : ∀ T : ℝ, ∃ B : ℝ, ∀ s ∈ Icc 0 T, |D s| ≤ B) (hDi : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable D volume a b)
    (hH : ∀ t ≥ 0, H t = H 0 + ∫ s in (0 : ℝ)..t, D s) {B : ℝ} (hB : ∀ t ≥ 0, H t ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => (e t).1 * D t) volume 0 T ∧ (∫ t in (0 : ℝ)..T, (e t).1 * D t) ≤ (e 0).1 * (B - H 0) := by
  have hcut : ∀ s ∈ Icc 0 T, |(cut e s).1| ≤ (cut e 0).1 := fun s hs => by
    rw [abs_of_pos (cut e s).2]; exact Subtype.coe_le_coe.2 (antitone_cut he hs.1)
  obtain ⟨M, hM⟩ := hDB T
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hae : EqOn (fun t => (cut e t).1 * D t) (fun t => (e t).1 * D t) (uIoc 0 T) := fun t ht => by
    rw [uIoc_of_le hT] at ht
    simp only [cut_of_nonneg e ht.1.le]
  have hcm : Measurable fun t => (cut e t).1 := measurable_subtypeVal.comp (measurable_cut he)
  have hi : IntervalIntegrable (fun t => (cut e t).1 * D t) volume 0 T := by
    refine (intervalIntegrable_const (c := (cut e 0).1 * M)).mono_fun (hcm.mul hDm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hT] at hs
    have h1 : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hcut s h1) (hM s h1) (abs_nonneg _) (cut e 0).2.le).trans (le_abs_self _)
  refine ⟨hi.congr hae, ?_⟩
  have key := mesh_inequality (η := cut e) (measurable_cut he) (countable_jumps he) (E := fun t => (cut e t).1 * (B - H t))
    (g := fun c r => -(c.1 * D r)) (a := 0) (b := T) (B := (cut e 0).1 * M) hT (fun s t hs hst ht => ?_) (fun r => by fun_prop)
    (fun ζ hζ => (((measurable_subtypeVal.comp hζ).mul hDm).neg).aestronglyMeasurable) (fun s hs r hr => by
      rw [abs_neg, abs_mul]; exact mul_le_mul (hcut s hs) (hM r hr) (abs_nonneg _) (cut e 0).2.le)
  · simp only [intervalIntegral.integral_neg] at key
    have h2 : ∫ t in (0 : ℝ)..T, (e t).1 * D t = ∫ t in (0 : ℝ)..T, (cut e t).1 * D t :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => (hae ht).symm)
    rw [h2]
    have h3 : 0 ≤ (cut e T).1 * (B - H T) := mul_nonneg (cut e T).2.le (sub_nonneg.2 (hB T hT))
    have h4 : (cut e 0).1 = (e 0).1 := by rw [cut_of_nonneg e le_rfl]
    rw [h4] at key
    linarith
  · have ht0 : 0 ≤ t := hs.trans hst
    have h1 : H t - H s = ∫ r in s..t, D r := by
      rw [hH t ht0, hH s hs, ← intervalIntegral.integral_add_adjacent_intervals (hDi 0 s le_rfl hs) (hDi s t hs ht0)]; ring
    simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [← h1]
    have h2 : (cut e t).1 ≤ (cut e s).1 := Subtype.coe_le_coe.2 (antitone_cut he hst)
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (hB t ht0))]

end SGF.CoolText
