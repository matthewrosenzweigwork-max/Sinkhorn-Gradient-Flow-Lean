module

public import SinkhornGradientFlow.Violation.ChainBasic

/-! # Bounds for the quantiles before the first violation, samples and reflection

Manuscript, Appendix B, lines 12249 to 12258, 14258 to 14267 and 14664 to 14691. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.QuantileText
open SGF.RankData

/-- **l. 14258–14267**: the averages of the empirical quantiles, by `W₂` on the line; the second bound of the display -/
theorem average_errors (a₀ C₀ : ℝ) : ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ s ∈ Ioo (0 : ℝ) 1,
    Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s →
      |upAvg q₀.meas.quantile s - upAvg Γ.meas.quantile s| + |upAvg ν.meas.quantile s - upAvg S.P.meas.quantile s| ≤
        Real.exp (-(1 / (2 * S.τ ^ 40))) := by
  filter_upwards [tendsto_inv_tau.eventually_ge_atTop 2, big_valid] with S hτ hS Γ q₀ ν h hd s hs hs30
  have t0 := hS.tau_pos
  have d0 : 0 < 1 - s := sub_pos.2 hs.2
  rcases hd.laws with ⟨rfl, rfl⟩ | ⟨-, -, hW, -⟩
  · rw [sub_self, sub_self, abs_zero, add_zero]
    exact (Real.exp_pos _).le
  set e := Real.exp (-(1 / S.τ ^ 40)) with he
  have W1 : ∀ μ ρ : PTwo ℝ, ENNReal.ofReal |upAvg μ.meas.quantile s - upAvg ρ.meas.quantile s|
      ≤ ENNReal.ofReal (1 - s)⁻¹ * wassersteinEDist 4 μ.meas ρ.meas := by
    intro μ ρ
    have iμ : IntegrableOn μ.meas.quantile (Ioo 0 1) :=
      (Measure.integrableOn_quantile_iff _).2 (μ.memLp_id.integrable (by norm_num))
    have iρ : IntegrableOn ρ.meas.quantile (Ioo 0 1) :=
      (Measure.integrableOn_quantile_iff _).2 (ρ.memLp_id.integrable (by norm_num))
    have sub : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hs.1.le
    have ii : ∀ f : ℝ → ℝ, IntegrableOn f (Ioo 0 1) → IntervalIntegrable f volume s 1 := fun f i =>
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).2 (i.mono_set sub)
    have eq : upAvg μ.meas.quantile s - upAvg ρ.meas.quantile s
        = (1 - s)⁻¹ * ∫ t in Ioo s 1, (μ.meas.quantile t - ρ.meas.quantile t) := by
      rw [upAvg, upAvg, ← mul_sub, ← intervalIntegral.integral_sub (ii _ iμ) (ii _ iρ),
        intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
    rw [eq, abs_mul, abs_of_pos (inv_pos.2 d0), ENNReal.ofReal_mul (inv_pos.2 d0).le,
      wassersteinEDist_eq_eLpNorm_quantile_sub (by norm_num)]
    refine mul_le_mul_right ?_ _
    set f := fun t => μ.meas.quantile t - ρ.meas.quantile t with hf
    have mf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) := (iμ.sub iρ).aestronglyMeasurable
    have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 4) (by norm_num))
    rw [eLpNorm_one_eq_lintegral_eNorm mf]
    have i2 : IntegrableOn f (Ioo s 1) := (iμ.sub iρ).mono_set sub
    have h1 : ENNReal.ofReal |∫ t in Ioo s 1, f t| ≤ ∫⁻ t in Ioo s 1, ‖f t‖ₑ := by
      rw [← Real.norm_eq_abs, ofReal_norm]
      exact eNorm_integral_le_lintegral_eNorm _
    exact h1.trans (lintegral_mono_set sub)
  have big40 : (1 - s)⁻¹ * e ≤ Real.exp (-(1 / (2 * S.τ ^ 40))) := by
    have i1 : (1 - s)⁻¹ ≤ Real.exp (1 / S.τ ^ 30) := by
      have h := inv_anti₀ (Real.exp_pos _) hs30
      rwa [Real.exp_neg, inv_inv] at h
    refine (mul_le_mul_of_nonneg_right i1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have t2 : S.τ ≤ 2⁻¹ := by
      have h := inv_anti₀ two_pos hτ
      rwa [inv_inv] at h
    have t10 : S.τ ^ 10 ≤ 2⁻¹ := (pow_le_of_le_one t0.le (t2.trans (by norm_num)) (by norm_num)).trans t2
    have k : 2 * (1 / S.τ ^ 30) ≤ 1 / S.τ ^ 40 := by
      rw [mul_one_div, div_le_div_iff₀ (pow_pos t0 _) (pow_pos t0 _), one_mul]
      have h := mul_le_mul_of_nonneg_left t10 (show 0 ≤ 2 * S.τ ^ 30 from mul_nonneg two_pos.le (pow_nonneg t0.le _))
      linear_combination h
    have e2 : 1 / (2 * S.τ ^ 40) = (1 / S.τ ^ 40) / 2 := by rw [div_div, mul_comm]
    rw [e2]
    linarith
  have h1 := add_le_add (W1 q₀ Γ) (W1 ν S.P)
  rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h1
  have h2 := h1.trans (mul_le_mul_right hW _)
  rw [← ENNReal.ofReal_mul (inv_pos.2 d0).le] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 (h2.trans (ENNReal.ofReal_le_ofReal big40))

/-- the rescaled Gaussian quantile is continuous and odd -/
lemma gauss_quantile {Γ : PTwo ℝ} {τ : ℝ} (τ0 : 0 < τ) (hΓ : Γ.meas = (gaussianReal 0 1).map fun x => x / τ) :
    ContinuousOn Γ.meas.quantile (Ioo 0 1) ∧ negLaw Γ = Γ ∧ ∀ s ∈ Ioo (0 : ℝ) 1, Γ.meas.upperQuantile s = Γ.meas.quantile s := by
  have m : Measurable fun x : ℝ => x / τ := by fun_prop
  have pos : ∀ x y : ℝ, x < y → 0 < Γ.meas (Ioc x y) := by
    intro x y xy
    rw [hΓ, Measure.map_apply m measurableSet_Ioc]
    have e : (fun z : ℝ => z / τ) ⁻¹' Ioc x y = Ioc (x * τ) (y * τ) := by
      ext z
      simp only [mem_preimage, mem_Ioc, lt_div_iff₀ τ0, div_le_iff₀ τ0]
    rw [e, pos_iff_ne_zero]
    intro h
    have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
    have := mul_lt_mul_of_pos_right xy τ0
    linarith
  have sm : StrictMono (cdf Γ.meas) := by
    intro x y xy
    have h : Γ.meas.real (Ioc x y) = cdf Γ.meas y - cdf Γ.meas x := by
      rw [cdf_eq_real, cdf_eq_real, ← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 xy.le) measurableSet_Iic]
    have p : 0 < Γ.meas.real (Ioc x y) := ENNReal.toReal_pos (pos x y xy).ne' (measure_ne_top _ _)
    linarith
  have c := Measure.continuousOn_quantile Γ.meas (sm.strictMonoOn _)
  refine ⟨c, ?_, fun s hs => ?_⟩
  · refine (negLaw_eq (q := Γ) (q' := Γ) ?_).symm
    have n : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by rw [gaussianReal_map_neg, neg_zero]
    have e : (Neg.neg ∘ fun x : ℝ => x / τ) = (fun x => x / τ) ∘ fun x => -x :=
      funext fun x => by simp only [Function.comp_apply, neg_div]
    rw [hΓ, Measure.map_map measurable_neg m, e, ← Measure.map_map m (by fun_prop), n]
  · exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt _
      (c.continuousAt (Ioo_mem_nhds hs.1 hs.2)).continuousWithinAt

/-- **l. 12249–12258, (sc:sample-tolerance)**: the event of the text gives `Data` -/
theorem data_of_tolerance (a₀ C₀ : ℝ) : ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
    HasGaussianMoment ν.meas → (∀ j, CloseCross S a₀ C₀ (orbit ν q₀ h j) ν) →
    wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas +
      (⨆ s ∈ Icc (S.τ ^ 10) (1 - S.τ ^ 10), ENNReal.ofReal |q₀.meas.quantile s - Γ.meas.quantile s|) ≤ ENNReal.ofReal (Real.exp (-(1 / S.τ ^ 40))) →
    Data S a₀ C₀ Γ q₀ ν h := by
  filter_upwards [tendsto_inv_tau.eventually_ge_atTop 2, big_valid] with S hτ hS Γ q₀ ν h hΓ hh hν close hW
  have t0 := hS.tau_pos
  have t2 : S.τ ≤ 2⁻¹ := by
    have h := inv_anti₀ two_pos hτ
    rwa [inv_inv] at h
  have t1 : S.τ < 1 := t2.trans_lt (by norm_num)
  refine ⟨hΓ, hh, .inr ⟨hν, close, le_trans le_self_add hW, fun s hs => ?_⟩⟩
  set e := Real.exp (-(1 / S.τ ^ 40)) with he
  have t10 : S.τ ^ 10 < S.τ ^ 5 := pow_lt_pow_right_of_lt_one₀ t0 t1 (by norm_num)
  have p10 : 0 < S.τ ^ 10 := pow_pos t0 _
  have near : ∀ u ∈ Icc (S.τ ^ 10) (1 - S.τ ^ 10), |q₀.meas.quantile u - Γ.meas.quantile u| ≤ e := by
    intro u hu
    have h1 : ENNReal.ofReal |q₀.meas.quantile u - Γ.meas.quantile u|
        ≤ ⨆ s ∈ Icc (S.τ ^ 10) (1 - S.τ ^ 10), ENNReal.ofReal |q₀.meas.quantile s - Γ.meas.quantile s| :=
      le_iSup₂ (f := fun s (_ : s ∈ Icc (S.τ ^ 10) (1 - S.τ ^ 10)) =>
        ENNReal.ofReal |q₀.meas.quantile s - Γ.meas.quantile s|) u hu
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 ((h1.trans le_add_self).trans hW)
  have p5 : 0 < S.τ ^ 5 := pow_pos t0 _
  have s01 : s ∈ Ioo (0 : ℝ) 1 := ⟨p5.trans_le hs.1, hs.2.trans_lt (by linarith)⟩
  have smem : s ∈ Icc (S.τ ^ 10) (1 - S.τ ^ 10) := ⟨t10.le.trans hs.1, hs.2.trans (by linarith)⟩
  have h1 := near s smem
  refine ⟨h1, abs_le.2 ⟨?_, ?_⟩⟩
  · have := Measure.quantile_le_upperQuantile q₀.meas s01.1 s01.2
    have := (abs_le.1 h1).1
    linarith
  · have c := (gauss_quantile t0 hΓ).1
    have lim : Tendsto (fun u => Γ.meas.quantile u + e) (𝓝[>] s) (𝓝 (Γ.meas.quantile s + e)) :=
      ((c.continuousAt (Ioo_mem_nhds s01.1 s01.2)).tendsto.mono_left nhdsWithin_le_nhds).add_const _
    have ev : ∀ᶠ u in 𝓝[>] s, q₀.meas.upperQuantile s ≤ Γ.meas.quantile u + e := by
      have lt : s < 1 - S.τ ^ 10 := hs.2.trans_lt (by linarith)
      filter_upwards [Ioo_mem_nhdsGT lt] with u hu
      have h2 := near u ⟨smem.1.trans hu.1.le, hu.2.le⟩
      have h3 := Measure.upperQuantile_le_quantile q₀.meas s01.1 hu.1 (hu.2.trans (by linarith))
      have := (abs_le.1 h2).2
      linarith
    have := ge_of_tendsto lim ev
    linarith

/-- the data and the bounds are preserved by reflection -/
theorem data_neg {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (hr : S.IsReflection S') {a₀ C₀ h : ℝ} {Γ q₀ ν : PTwo ℝ} (hd : Data S a₀ C₀ Γ q₀ ν h) :
    Data S' a₀ C₀ Γ (negLaw q₀) (negLaw ν) h := by
  have t0 := hS.tau_pos
  obtain ⟨c, nΓ, up⟩ := gauss_quantile t0 hd.gauss
  have eP : S'.P = negLaw S.P := hr.P_eq
  have eτ : S'.τ = S.τ := hr.2.1
  refine ⟨by rw [eτ]; exact hd.gauss, hd.step, ?_⟩
  rcases hd.laws with ⟨rfl, rfl⟩ | ⟨hν, close, hW, hq⟩
  · exact .inl ⟨nΓ, eP.symm⟩
  refine .inr ⟨hasGaussianMoment_neg hν, fun j => ?_, ?_, ?_⟩
  · rw [orbit_neg]
    exact (close j).neg hS hr
  · have w : ∀ μ ρ : PTwo ℝ, wassersteinEDist 4 (negLaw μ).meas (negLaw ρ).meas = wassersteinEDist 4 μ.meas ρ.meas := by
      intro μ ρ
      have h : ∀ μ ρ : PTwo ℝ, wassersteinEDist 4 (negLaw μ).meas (negLaw ρ).meas ≤ wassersteinEDist 4 μ.meas ρ.meas := by
        intro μ ρ
        rw [negLaw_meas, negLaw_meas]
        have := wassersteinEDist_map_le_mul_of_ne_zero (p := 4) (f := fun x : ℝ => -x) (K := 1) (by fun_prop)
          measurable_neg LipschitzWith.id.neg one_ne_zero μ.meas ρ.meas
        rwa [ENNReal.coe_one, one_mul] at this
      refine le_antisymm (h μ ρ) ?_
      have h2 := h (negLaw μ) (negLaw ρ)
      rwa [negLaw_negLaw, negLaw_negLaw] at h2
    have e1 : wassersteinEDist 4 (negLaw q₀).meas Γ.meas = wassersteinEDist 4 q₀.meas Γ.meas := by
      conv_lhs => rw [← nΓ]
      exact w _ _
    rw [eP, w, e1]
    rw [eτ]
    exact hW
  · rw [eτ]
    intro s hs
    have p5 : 0 < S.τ ^ 5 := pow_pos t0 _
    have s01 : s ∈ Ioo (0 : ℝ) 1 := ⟨p5.trans_le hs.1, hs.2.trans_lt (by linarith)⟩
    have r01 : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 s01.2, by linarith [s01.1]⟩
    have h := hq (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have q1 : (negLaw q₀).meas.quantile s = -q₀.meas.upperQuantile (1 - s) := by
      have h := negLaw_quantile q₀ r01
      rwa [sub_sub_cancel] at h
    have q2 : (negLaw q₀).meas.upperQuantile s = -q₀.meas.quantile (1 - s) := by
      have h := negLaw_quantile (negLaw q₀) s01
      rw [negLaw_negLaw] at h
      rw [h, neg_neg]
    have g : Γ.meas.quantile s = -Γ.meas.quantile (1 - s) := by
      have h := negLaw_quantile Γ r01
      rw [nΓ, sub_sub_cancel, up _ r01] at h
      exact h
    rw [q1, q2, g, neg_sub_neg, neg_sub_neg, abs_sub_comm, abs_sub_comm (Γ.meas.quantile (1 - s))]
    exact ⟨h.2, h.1⟩

end SGF.QuantileText
