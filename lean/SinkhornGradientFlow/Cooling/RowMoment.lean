module
public import SinkhornGradientFlow.Flow.RowCov
public import SinkhornGradientFlow.Flow.EntropyFlow
public import SinkhornGradientFlow.Cooling.CrossMonotone

/-! # The divergence on a small set of particles (l. 10700–10711)

The self variance is discarded, and the row variance is bounded by the second moment of the row -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
open CoolStart

/-- Cauchy–Schwarz against the indicator of a set -/
theorem setIntegral_le_sqrt {α : Type*} [MeasurableSpace α] {κ : Measure α} [IsProbabilityMeasure κ] {g : α → ℝ} (hg : MemLp g 2 κ) {B : Set α}
    {S : ℝ} (hS : ∫ x, g x ^ 2 ∂κ ≤ S) : ∫ x in B, g x ∂κ ≤ √(κ.real B) * √S := by
  set s := κ.real B with hs
  set a := ∫ x in B, g x ∂κ with ha
  have hs0 : 0 ≤ s := measureReal_nonneg
  have i1 : Integrable g (κ.restrict B) := (hg.integrable (by norm_num)).integrableOn
  have i2 : Integrable (fun x => g x ^ 2) κ := hg.integrable_sq
  have key (t : ℝ) : 0 ≤ S - 2 * t * a + t ^ 2 * s := by
    have h1 : 0 ≤ ∫ x in B, (g x - t) ^ 2 ∂κ := integral_nonneg fun _ => sq_nonneg _
    have h2 : ∫ x in B, (g x - t) ^ 2 ∂κ = ∫ x in B, g x ^ 2 ∂κ - 2 * t * a + t ^ 2 * s := by
      have e (x : α) : (g x - t) ^ 2 = g x ^ 2 - 2 * t * g x + t ^ 2 := by ring
      simp only [e]
      have i3 : Integrable (fun x => g x ^ 2 - 2 * t * g x) (κ.restrict B) := i2.integrableOn.sub (i1.const_mul _)
      rw [integral_add i3 (integrable_const _), integral_sub i2.integrableOn (i1.const_mul _), integral_const_mul]
      rw [setIntegral_const, smul_eq_mul, ← ha, ← hs]; ring
    have h3 : ∫ x in B, g x ^ 2 ∂κ ≤ ∫ x, g x ^ 2 ∂κ := setIntegral_le_integral i2 (ae_of_all _ fun _ => sq_nonneg _)
    linarith
  rw [← Real.sqrt_mul hs0]
  refine Real.le_sqrt_of_sq_le ?_
  rcases hs0.eq_or_lt with h0 | h0
  · have h4 : a = 0 := by
      have h5 : κ B = 0 := (measureReal_eq_zero_iff).1 h0.symm
      rw [ha, Measure.restrict_eq_zero.2 h5, integral_zero_measure]
    rw [h4, ← h0]; simp
  · have h5 := key (a / s)
    have h6 : S - 2 * (a / s) * a + (a / s) ^ 2 * s = S - a ^ 2 / s := by field_simp; ring
    rw [h6] at h5
    have h7 : a ^ 2 / s ≤ S := by linarith
    rwa [div_le_iff₀ h0, mul_comm] at h7

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p : PTwo V}

theorem sq_integral_norm_sq_le (ρ : Measure V) [IsProbabilityMeasure ρ] :
    ENNReal.ofReal ((∫ y, ‖y‖ ^ 2 ∂ρ) ^ 2) ≤ ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂ρ := by
  by_cases h : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂ρ = ⊤
  · rw [h]; exact le_top
  have hm : AEStronglyMeasurable (fun y : V => ‖y‖ ^ 4) ρ := by fun_prop
  have i4 : Integrable (fun y : V => ‖y‖ ^ 4) ρ := (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ fun _ => by positivity)).1 h
  have h3 : MemLp (fun y : V => ‖y‖ ^ 2) 2 ρ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (i4.congr (ae_of_all _ fun y => by ring))
  have h4 := variance_nonneg (fun y : V => ‖y‖ ^ 2) ρ
  rw [variance_eq_sub h3] at h4
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ y, ((fun y : V => ‖y‖ ^ 2) ^ 2) y ∂ρ = ∫ y, ‖y‖ ^ 4 ∂ρ := integral_congr_ae (ae_of_all _ fun y => by simp only [Pi.pow_apply]; ring)
  rw [e] at h4
  linarith

/-- the bound of the divergence on a set of particles -/
theorem setIntegral_divergence_le (e : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) {κ : Measure V} [IsProbabilityMeasure κ] {Φ : V → V}
    (hΦ : Measurable Φ) (hq : q.meas = κ.map Φ) (B : Set V) :
    e.1 * ∫ x in B, divergence (velocity e q p) (Φ x) ∂κ ≤ √(κ.real B) * √(∫ y, ‖y‖ ^ 4 ∂p.meas) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair e q p
  obtain ⟨f', h'⟩ := exists_isDualPair_self e q
  have hν : HasGaussianMoment p.meas ∨ p = q := Or.inl hp
  have hF : Measurable fun z : V × V => ENNReal.ofReal (‖z.2‖ ^ 2) := by fun_prop
  have hF4 : Measurable fun z : V × V => ENNReal.ofReal (‖z.2‖ ^ 4) := by fun_prop
  have hG4 : Measurable fun y : V => ENNReal.ofReal (‖y‖ ^ 4) := by fun_prop
  set u : V → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(rowLaw e p g x) with hu
  have hum : Measurable u := hF.lintegral_kernel_prod_right' (κ := rowKernel e p h.measurable_right)
  have hur (x : V) : (u x).toReal = ∫ y, ‖y‖ ^ 2 ∂(rowLaw e p g x) := by
    simp only [hu]
    rw [← ofReal_integral_eq_lintegral_ofReal ((h.memLp_id_rowLaw hν x).integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ => sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have i4 : Integrable (fun y : V => ‖y‖ ^ 4) p.meas := (hp.memLp_id 2).integrable_norm_pow (by norm_num)
  have h40 : 0 ≤ ∫ y, ‖y‖ ^ 4 ∂p.meas := integral_nonneg fun _ => by positivity
  -- the second moment of the row is in `L²(q)`
  have h1 : ∫⁻ x, ENNReal.ofReal ((u x).toReal ^ 2) ∂q.meas ≤ ENNReal.ofReal (∫ y, ‖y‖ ^ 4 ∂p.meas) := by
    rw [ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun _ => by positivity),
      ← (isCoupling_optimalPlan e q p).measurePreserving_snd.lintegral_comp hG4, ← h.lintegral_lintegral_rowLaw_prod hF4]
    refine lintegral_mono fun x => ?_
    have := h.isProbabilityMeasure_rowLaw hν x
    simp only [hur]
    exact sq_integral_norm_sq_le _
  have hUm : Measurable fun x => (u x).toReal := hum.ennreal_toReal
  rw [hq, lintegral_map (by fun_prop) hΦ] at h1
  have h2 : MemLp (fun x => (u (Φ x)).toReal) 2 κ := by
    refine (memLp_two_iff_integrable_sq (hUm.comp hΦ).aestronglyMeasurable).2 ?_
    exact (lintegral_ofReal_ne_top_iff_integrable ((hUm.comp hΦ).pow_const 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)).1
      (h1.trans_lt ENNReal.ofReal_lt_top).ne
  have h3 : ∫ x, (u (Φ x)).toReal ^ 2 ∂κ ≤ ∫ y, ‖y‖ ^ 4 ∂p.meas := by
    rw [← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff h40).1 h1
  refine le_trans ?_ (setIntegral_le_sqrt h2 h3)
  have hd := (integral_divergence_velocity e q hp).1
  rw [hq] at hd
  have hd' : Integrable (fun x => divergence (velocity e q p) (Φ x)) κ := hd.comp_measurable hΦ
  rw [← integral_const_mul]
  refine integral_mono (hd'.integrableOn.const_mul _) (h2.integrable (by norm_num)).integrableOn fun x => ?_
  have h5 := h'.divergence_condMean_nonneg (Or.inr rfl) (Φ x)
  have h6 := h.divergence_condMean hν (Φ x)
  simp only [hur, divergence_velocity e q hp]
  nlinarith [mul_nonneg e.2.le h5, sq_nonneg ‖condMean e q p (Φ x)‖]

end SGF.CoolText
