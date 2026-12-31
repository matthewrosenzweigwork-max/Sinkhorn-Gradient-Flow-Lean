module
public import SinkhornGradientFlow.Strict.Labels
public import TauCeti.Probability.Distributions.Gaussian.Density

/-! # Positive analytic densities near a finite law

Gaussian smoothing of a finite law, with `W₂(s * N(0,σ²I), s) ≤ C σ`; manuscript l. 5875–5880. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ}

/-- the density of a mixture of Gaussians -/
@[expose] def mixtureDensity (a : Weights n) (z : Fin n → V) (σ : ℝ) (x : V) : ℝ :=
  ∑ i, a.1 i * ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2)))

theorem analyticOnNhd_mixtureDensity (a : Weights n) (z : Fin n → V) (σ : ℝ) : AnalyticOnNhd ℝ (mixtureDensity a z σ) univ := by
  refine ContDiff.analyticOnNhd (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_const.mul ?_))
  exact Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const _)

theorem mixtureDensity_pos (a : Weights n) (z : Fin n → V) {σ : ℝ} (hσ : 0 < σ) (x : V) : 0 < mixtureDensity a z σ x := by
  have h1 : ∀ i, 0 < (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2)) :=
    fun i => mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  obtain ⟨i, hi⟩ : ∃ i, 0 < a.1 i := by
    by_contra! h
    have h2 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
    rw [a.2.2] at h2
    exact absurd h2 (by norm_num)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (a.2.1 i) (h1 i).le) ⟨i, Finset.mem_univ i, mul_pos hi (h1 i)⟩

/-- the law of `z_I + σ G` -/
theorem map_label_add_gaussian (a : Weights n) (z : Fin n → V) {σ : ℝ} (hσ : 0 < σ) :
    ((weightLaw a).prod (stdGaussian V)).map (fun w => z w.1 + σ • w.2) =
      volume.withDensity fun x => ENNReal.ofReal (mixtureDensity a z σ x) := by
  have hz : Measurable z := measurable_of_finite z
  have hT : Measurable fun w : Fin n × V => z w.1 + σ • w.2 := by fun_prop
  have hρ : Measurable (mixtureDensity a z σ) := (analyticOnNhd_mixtureDensity a z σ).continuous.measurable
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hd : ∀ i, Measurable fun x : V => ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2))) := fun i => by fun_prop
  have h1 : ∀ i, ∫⁻ y, F (z i + σ • y) ∂(stdGaussian V) = ∫⁻ x, ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^
      (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2))) * F x := fun i => by
    have h2 : ∫⁻ y, F (z i + σ • y) ∂(stdGaussian V) = ∫⁻ x, F (z i + x) ∂((stdGaussian V).map (σ • ·)) :=
      (lintegral_map (f := fun x => F (z i + x)) (by fun_prop) (by fun_prop)).symm
    rw [h2, Probability.map_smul_stdGaussian_eq_withDensity_norm V hσ.ne', lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_sub_right_eq_self _ (z i)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, add_sub_cancel]
  rw [lintegral_map hF hT, lintegral_prod (fun w : Fin n × V => F (z w.1 + σ • w.2)) (hF.comp hT).aemeasurable, weightLaw,
    lintegral_weightedPoints a.1 id (F := fun i => ∫⁻ y, F (z i + σ • y) ∂(stdGaussian V)) (measurable_of_finite _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
  simp only [id, h1, Pi.mul_apply, mixtureDensity]
  have h3 : ∀ i, ENNReal.ofReal (a.1 i) * ∫⁻ x, ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2))) * F x = ∫⁻ x, ENNReal.ofReal (a.1 i) * (ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^
        (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2))) * F x) := fun i =>
    (lintegral_const_mul _ ((hd i).mul hF)).symm
  simp only [h3]
  have hm : ∀ i, Measurable fun x => ENNReal.ofReal (a.1 i) * (ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^
      (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2))) * F x) := fun i =>
    ((hd i).mul hF).const_mul _
  rw [← lintegral_finsetSum _ fun i _ => hm i]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (a.2.1 i) (by positivity), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (a.2.1 i), mul_assoc (ENNReal.ofReal (a.1 i))]

/-- every `W₂` ball about a finite law contains a law with positive analytic density -/
theorem exists_analytic_near_discrete (a : Weights n) (z : Fin n → V) {r : ℝ} (hr : 0 < r) :
    ∃ q₀ : PTwo V, dist q₀ (discrete a z) < r ∧ HasAnalyticDensity q₀.meas := by
  have hz : Measurable z := measurable_of_finite z
  have hG : MemLp (fun w : Fin n × V => w.2) 2 ((weightLaw a).prod (stdGaussian V)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian V)).comp_measurePreserving measurePreserving_snd
  have hZ : MemLp (fun w : Fin n × V => z w.1) 2 ((weightLaw a).prod (stdGaussian V)) :=
    (MemLp.of_discrete (f := z) (μ := weightLaw a)).comp_measurePreserving measurePreserving_fst
  set σ := r / (2 * (‖hG.toLp _‖ + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hd := dist_lawOf_le (hZ.toLp _ + σ • hG.toLp _) (hZ.toLp _)
  have e1 : lawOf (hZ.toLp _) = discrete a z := by
    refine PTwo.ext_meas ?_
    have h1 := lawOf_labelMap a z
    rw [lawOf_meas, Measure.map_congr hZ.coeFn_toLp, ← h1, lawOf_meas, Measure.map_congr (coeFn_labelMap a z),
      show (fun w : Fin n × V => z w.1) = z ∘ Prod.fst from rfl, ← Measure.map_map hz measurable_fst, measurePreserving_fst.map_eq]
  refine ⟨lawOf (hZ.toLp _ + σ • hG.toLp _), ?_, mixtureDensity a z σ, analyticOnNhd_mixtureDensity a z σ, mixtureDensity_pos a z hσ0, ?_⟩
  · rw [e1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0.le] at hd
    refine hd.trans_lt ?_
    rw [hσ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (hG.toLp _)]
  · rw [lawOf_meas, ← map_label_add_gaussian a z hσ0]
    refine Measure.map_congr ?_
    filter_upwards [Lp.coeFn_add (hZ.toLp _) (σ • hG.toLp _), Lp.coeFn_smul σ (hG.toLp _), hZ.coeFn_toLp, hG.coeFn_toLp]
      with w h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]

end SGF
