module
public import SinkhornGradientFlow.Independent.SmoothingProduct

/-! # Lemma 8.2 (`sh:inverse`, manuscript line 9890): the smoothing inverse -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real
open scoped ENNReal NNReal
noncomputable section
namespace SGF
open Smoothing

theorem smoothing_inverse (d : ℕ) : ∃ C : ℝ, ∀ (q p q' p' : PTwo (E d)) (a : ℝ) (ε : ℝ≥0), 0 < a → 0 < ε →
    q'.meas = q.meas ∗ multivariateGaussian 0 ((ε : ℝ) • 1) →
    p'.meas = p.meas ∗ multivariateGaussian 0 ((ε : ℝ) • 1) →
    dist q p ≤ C * a + C * Real.exp (C * ε / a ^ 2) * dist q' p' := by
  obtain ⟨C0, hC0, hbounds⟩ := exists_kd_bounds
  set A : ℝ := 2 * √(d * m2) with hA
  set B : ℝ := 8 * (C0 ^ d * √(C0 ^ d)) with hB
  refine ⟨max A (max B (9 * d)), fun q p q' p' a ε ha hε hq' hp' => ?_⟩
  set b : ℝ≥0 := ⟨ε / a ^ 2, by positivity⟩ with hbdef
  have hb : (b : ℝ) = ε / a ^ 2 := rfl
  set M : ℝ := (C0 * Real.exp (6 * b)) ^ d with hMdef
  have hexp : 1 ≤ Real.exp (6 * (b : ℝ)) := one_le_exp (by positivity)
  have hM1 : 1 ≤ M := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC0 hexp)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  -- the three densities
  set J : E d → ℝ := kd a 0 with hJdef
  set K : E d → ℝ := kd a b with hKdef
  have hJc : Continuous J := continuous_kd a 0
  have hKc : Continuous K := continuous_kd a b
  have hJ0 : ∀ x, 0 ≤ J x := kd_zero_nonneg ha
  set lamJ : Measure (E d) := volume.withDensity fun x => ENNReal.ofReal (J x) with hlamJ
  set lamP : Measure (E d) := volume.withDensity fun x => ENNReal.ofReal (K x) with hlamP
  set lamM : Measure (E d) := volume.withDensity fun x => ENNReal.ofReal (-K x) with hlamM
  set γ : Measure (E d) := gam d ε with hγ
  have hγq : q'.meas = q.meas ∗ γ := hq'
  have hγp : p'.meas = p.meas ∗ γ := hp'
  have hJprob : IsProbabilityMeasure lamJ := by
    refine ⟨?_⟩
    rw [hlamJ, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_kd_zero ha) (ae_of_all _ hJ0),
      show ∫ x, J x = 1 from integral_kd_zero ha, ENNReal.ofReal_one]
  -- the Gaussian convolutions of `K^±`
  set gP : E d → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (K (x - z)) ∂γ with hgP
  set gM : E d → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (-K (x - z)) ∂γ with hgM
  have hmeasM : Measurable fun x => ENNReal.ofReal (-K x) := (hKc.neg.measurable).ennreal_ofReal
  have hmeasP : Measurable fun x => ENNReal.ofReal (K x) := hKc.measurable.ennreal_ofReal
  have hgMm : Measurable gM :=
    (hmeasM.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hsplit : ∀ x, gP x = ENNReal.ofReal (J x) + gM x ∧ gM x ≤ ENNReal.ofReal (M * J x) := by
    intro x
    have hi : Integrable (fun z => K (x - z)) γ := integrable_kd_sub_gam a b ha b.2 ε x
    have hP : Integrable (fun z => max (K (x - z)) 0) γ := hi.pos_part
    have hN : Integrable (fun z => max (-K (x - z)) 0) γ := hi.neg_part
    have e : ∀ t : ℝ, ENNReal.ofReal t = ENNReal.ofReal (max t 0) := fun t => by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    have hP' : gP x = ENNReal.ofReal (∫ z, max (K (x - z)) 0 ∂γ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hP (ae_of_all _ fun z => le_max_right _ _)]
      exact lintegral_congr fun z => e _
    have hN' : gM x = ENNReal.ofReal (∫ z, max (-K (x - z)) 0 ∂γ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun z => le_max_right _ _)]
      exact lintegral_congr fun z => e _
    have hdiff : ∫ z, max (K (x - z)) 0 ∂γ - ∫ z, max (-K (x - z)) 0 ∂γ = J x := by
      rw [← integral_sub hP hN, hJdef, ← integral_kd_gam ha (b := b) (ε := ε) hb x]
      exact integral_congr_ae (ae_of_all _ fun z => max_zero_sub_eq_self _)
    constructor
    · have hN0 : 0 ≤ ∫ z, max (-K (x - z)) 0 ∂γ :=
        integral_nonneg fun z => le_max_right (-K (x - z)) 0
      rw [hP', hN', ← ENNReal.ofReal_add (hJ0 x) hN0]
      congr 1
      linarith
    · rw [hN']
      refine ENNReal.ofReal_le_ofReal ?_
      refine (integral_mono hN hi.abs fun z => ?_).trans ((hbounds d a ha ε b hb x).2)
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hγP : γ ∗ lamP = lamJ + γ ∗ lamM := by
    rw [hlamP, hlamM, conv_withDensity_volume volume γ hmeasP,
      conv_withDensity_volume volume γ hmeasM, hlamJ,
      ← withDensity_add_left hJc.measurable.ennreal_ofReal]
    exact congrArg _ (funext fun x => (hsplit x).1)
  have hγM : γ ∗ lamM ≤ ENNReal.ofReal M • lamJ := by
    rw [hlamM, conv_withDensity_volume volume γ hmeasM, hlamJ,
      ← withDensity_smul _ hJc.measurable.ennreal_ofReal]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hM0]
    exact (hsplit x).2
  have hmass : ∀ (σ : ℝ), (∀ x, σ * K x ≤ M * J x) →
      (volume.withDensity fun x => ENNReal.ofReal (σ * K x)) univ ≤ ENNReal.ofReal M := by
    intro σ h
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_kd_zero ha).const_mul M)
      (ae_of_all _ fun x => mul_nonneg hM0 (hJ0 x)), integral_const_mul,
      show ∫ x, J x = 1 from integral_kd_zero ha, mul_one]
  have hPmass : lamP univ ≤ ENNReal.ofReal M := by
    have := hmass 1 fun x => by
      rw [one_mul]; exact (le_abs_self _).trans ((hbounds d a ha ε b hb x).1)
    simpa only [one_mul] using this
  have hMmass : lamM univ ≤ ENNReal.ofReal M := by
    have := hmass (-1) fun x => by
      rw [neg_one_mul]; exact (neg_le_abs _).trans ((hbounds d a ha ε b hb x).1)
    simpa only [neg_one_mul] using this
  have hPfin : IsFiniteMeasure lamP := ⟨hPmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hMfin : IsFiniteMeasure lamM := ⟨hMmass.trans_lt ENNReal.ofReal_lt_top⟩
  -- the smoothed laws `q * J_a`, `p * J_a`
  set N2 : ℝ := d * (a ^ 2 * m2) with hN2
  have hJsq : ∫⁻ x, ‖x‖ₑ ^ 2 ∂lamJ = ENNReal.ofReal N2 := by
    have h1 : Measurable fun x : E d => ‖x‖ₑ ^ 2 := by fun_prop
    rw [hlamJ, lintegral_withDensity_eq_lintegral_mul _ hJc.measurable.ennreal_ofReal h1, hN2,
      hJdef, ← integral_normSq_mul_kd ha, ofReal_integral_eq_lintegral_ofReal
        (integrable_normSq_mul_kd ha) (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hJ0 x))]
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (hJ0 x), mul_comm]
  have hsmooth : ∀ r : PTwo (E d), ∃ μ : PTwo (E d), μ.meas = r.meas ∗ lamJ ∧
      dist r μ ≤ √N2 := by
    intro r
    have hmem : MemLp (id : E d → E d) 2 (r.meas ∗ lamJ) := by
      have hr : MemLp (id : E d → E d) 2 r.meas :=
        hasFiniteMoment_iff_memLp_id.1 (r : WassersteinSpace 2 (E d)).hasFiniteMoment
      have hJm : MemLp (id : E d → E d) 2 lamJ := by
        refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
          ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).2 ?_⟩
        have e : ∀ x : E d, ENNReal.ofReal (‖id x‖ ^ 2) = ‖x‖ₑ ^ 2 := fun x => by
          rw [id_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        simp_rw [e, hJsq]
        exact ENNReal.ofReal_lt_top
      rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
      exact (hr.comp_fst lamJ).add (hJm.comp_snd r.meas)
    have hprob : IsProbabilityMeasure (r.meas ∗ lamJ) := inferInstance
    obtain ⟨ν, hν⟩ : ∃ ν : ProbabilityMeasure (E d), (ν : Measure (E d)) = r.meas ∗ lamJ :=
      ⟨⟨r.meas ∗ lamJ, hprob⟩, rfl⟩
    have hfm : HasFiniteMoment 2 (ν : Measure (E d)) :=
      hasFiniteMoment_iff_memLp_id.2 (hν ▸ hmem)
    obtain ⟨μ, hμ⟩ : ∃ μ : PTwo (E d), μ.meas = r.meas ∗ lamJ :=
      ⟨.mk ν hfm, (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ν hfm)).trans hν⟩
    refine ⟨μ, hμ, ?_⟩
    set P := (r.meas.prod lamJ).map fun w => (w.1, w.1 + w.2) with hP
    have hm : Measurable fun w : E d × E d => (w.1, w.1 + w.2) := by fun_prop
    have hcoup : IsCoupling P r.meas μ.meas := by
      constructor
      · rw [hP, Measure.fst, Measure.map_map measurable_fst hm]
        exact Measure.fst_prod
      · rw [hP, Measure.snd, Measure.map_map measurable_snd hm, hμ]
        rfl
    have h := (dist_sq_isLeast r μ).2 P hcoup
    have hf : Measurable fun z : E d × E d => ‖z.1 - z.2‖ₑ ^ 2 := by
      have : Measurable fun z : E d × E d => z.1 - z.2 := by fun_prop
      exact this.eNorm.pow_const 2
    have hc : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂P = ENNReal.ofReal N2 := by
      rw [hP, lintegral_map hf hm]
      have e : ∀ w : E d × E d, ‖w.1 - (w.1 + w.2)‖ₑ ^ 2 = ‖w.2‖ₑ ^ 2 := fun w => by
        rw [sub_add_cancel_left, eNorm_neg]
      simp_rw [e]
      have h' := lintegral_prod_mul (μ := r.meas) (ν := lamJ) (f := fun _ => 1)
        (g := fun x : E d => ‖x‖ₑ ^ 2) aemeasurable_const (by fun_prop)
      simp only [one_mul, lintegral_one, measure_univ] at h'
      rw [h', hJsq]
    rw [hc] at h
    have hN : 0 ≤ N2 := mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (sq_nonneg a) m2_nonneg)
    rw [ENNReal.ofReal_le_ofReal_iff hN] at h
    exact (le_sqrt dist_nonneg hN).2 h
  obtain ⟨μ, hμ, hqμ⟩ := hsmooth q
  obtain ⟨ν, hν, hpν⟩ := hsmooth p
  -- the cancellation
  obtain ⟨P, hP, hPc⟩ := (dist_sq_isLeast q' p').1
  have hPfin' : IsFiniteMeasure P := hP.isFiniteMeasure
  set D : ℝ := dist q' p' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  set α : Measure (E d) := q.meas ∗ (γ ∗ lamM) with hα
  set β : Measure (E d) := p.meas ∗ (γ ∗ lamM) with hβ
  have hγfin : IsProbabilityMeasure γ := by rw [hγ]; infer_instance
  have hμα : μ.meas + α = q'.meas ∗ lamP := by
    rw [hμ, hα, hγq, Measure.conv_assoc, hγP, Measure.conv_add]
  have hνβ : ν.meas + β = p'.meas ∗ lamP := by
    rw [hν, hβ, hγp, Measure.conv_assoc, hγP, Measure.conv_add]
  set Γp := (P.prod lamP).map fun w => (w.1.1 + w.2, w.1.2 + w.2) with hΓp
  set Γm := (P.prod lamM).map fun w => (w.1.1 + w.2, w.1.2 + w.2) with hΓm
  have hcp : IsCoupling Γp (μ.meas + α) (ν.meas + β) := by
    rw [hμα, hνβ]; exact isCoupling_translate hP
  have hcm : IsCoupling Γm α β := by
    rw [hα, hβ, ← Measure.conv_assoc, ← Measure.conv_assoc, ← hγq, ← hγp]
    exact isCoupling_translate hP
  have hαβ : α univ = β univ := by
    have h : ∀ r : PTwo (E d), (r.meas ∗ (γ ∗ lamM)) univ = (γ ∗ lamM) univ := fun r => by
      rw [Measure.conv, Measure.map_apply (by fun_prop) .univ, preimage_univ, ← univ_prod_univ,
        Measure.prod_prod, measure_univ, one_mul]
    rw [hα, hβ, h, h]
  set Mn : ℝ≥0 := ⟨M, hM0⟩ with hMn
  have hMn0 : 0 < Mn := by
    rw [← NNReal.coe_pos]; exact zero_lt_one.trans_le hM1
  have hαμ : α ≤ Mn • μ.meas := by
    have e : (Mn : ℝ≥0∞) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.coe_nnreal_smul_apply, e, hα, hμ]
    have hind : Measurable (S.indicator (1 : E d → ℝ≥0∞)) := measurable_one.indicator hS
    rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, Measure.lintegral_conv hind,
      Measure.lintegral_conv hind, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have h := lintegral_mono' (μ := γ ∗ lamM) (ν := ENNReal.ofReal M • lamJ) hγM
      (le_refl fun y => S.indicator (1 : E d → ℝ≥0∞) (x + y))
    rwa [lintegral_smul_measure, smul_eq_mul] at h
  have hcost : ∀ lam : Measure (E d), [IsFiniteMeasure lam] → lam univ ≤ ENNReal.ofReal M →
      (∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂((P.prod lam).map fun w => (w.1.1 + w.2, w.1.2 + w.2)))
        ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√M * D) := by
    intro lam _ hlam
    rw [cost_translate, ← hPc]
    refine (ENNReal.rpow_le_rpow (mul_le_mul_left hlam _) (by norm_num)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hM0, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← sqrt_eq_rpow, sqrt_mul hM0, sqrt_sq hD0]
  have h81 := coupling_cancellation hαβ hMn0 hαμ hcp hcm
  have hMn' : (Mn : ℝ) = M := rfl
  rw [hMn'] at h81
  have hθ : M / (1 + M) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hgap : 1 / (2 * (1 + M)) ≤ 1 - √(M / (1 + M)) := by
    have hθ0 : 0 ≤ M / (1 + M) := by positivity
    have h1 : √(M / (1 + M)) ≤ (1 + M / (1 + M)) / 2 := by
      nlinarith [sq_sqrt hθ0, sq_nonneg (√(M / (1 + M)) - 1)]
    have h2 : 1 - (1 + M / (1 + M)) / 2 = 1 / (2 * (1 + M)) := by
      have : (1 + M) ≠ 0 := by positivity
      field_simp
      ring
    linarith
  have hgap0 : 0 < 1 - √(M / (1 + M)) := lt_of_lt_of_le (by positivity) hgap
  have hμν : dist μ ν ≤ 8 * (M * √M) * D := by
    have h1 : edist μ ν ≤ ENNReal.ofReal ((√M * D + √M * D) / (1 - √(M / (1 + M)))) := by
      rw [ENNReal.ofReal_div_of_pos hgap0, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact h81.trans (ENNReal.div_le_div_right
        (add_le_add (hcost lamP hPmass) (hcost lamM hMmass)) _)
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (div_nonneg (by positivity) hgap0.le)] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ hgap0]
    have h2 : 8 * (M * √M) * D * (1 / (2 * (1 + M))) ≤ 8 * (M * √M) * D * (1 - √(M / (1 + M))) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    refine le_trans ?_ h2
    have h3 : √M * D + √M * D ≤ 4 * (M * √M) * D / (1 + M) := by
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ √M * D := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM1 this]
    refine h3.trans_eq ?_
    have : (1 + M) ≠ 0 := by positivity
    field_simp
    ring
  -- assembly
  have htri : dist q p ≤ dist q μ + dist μ ν + dist p ν := by
    rw [dist_comm p ν]; exact dist_triangle4 _ _ _ _
  have hN2sq : √N2 = a * √(d * m2) := by
    have e : N2 = a ^ 2 * (d * m2) := by rw [hN2]; ring
    rw [e, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  have hMB : 8 * (M * √M) = B * Real.exp (9 * d * b) := by
    have h1 : M = C0 ^ d * Real.exp (6 * d * b) := by
      rw [hMdef, mul_pow, ← exp_natCast_mul]; ring_nf
    have h2 : √(Real.exp (6 * d * b)) = Real.exp (3 * d * b) := by
      rw [← exp_half]; congr 1; ring
    have h3 : Real.exp (9 * d * b) = Real.exp (6 * d * b) * Real.exp (3 * d * b) := by
      rw [← exp_add]; ring_nf
    rw [h1, sqrt_mul (pow_nonneg (zero_le_one.trans hC0) d), h2, h3, hB]; ring
  set C := max A (max B (9 * d)) with hC
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h9C : 9 * d ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0' : 0 ≤ C := le_trans (by positivity) hAC
  have hfinal : 8 * (M * √M) * D ≤ C * Real.exp (C * ε / a ^ 2) * D := by
    rw [hMB, mul_div_assoc, ← hb]
    gcongr
  have hAa : a * √(d * m2) + a * √(d * m2) ≤ C * a := by
    have := mul_le_mul_of_nonneg_right hAC ha.le
    rw [hA] at this
    linarith
  rw [hN2sq] at hqμ hpν
  linarith

end SGF
