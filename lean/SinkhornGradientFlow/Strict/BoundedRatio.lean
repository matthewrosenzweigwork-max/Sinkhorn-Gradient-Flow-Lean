module
public import SinkhornGradientFlow.Strict.AnalyticApprox
public import SinkhornGradientFlow.Strict.TargetBounds
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Strict.CenterOperator

/-! # Initial laws comparable to the target (Corollary 5.3, l. 6032–6035)

The law `(1-δ)(s * N(0,σ²I)) + δ p` is weakly close to `s` for small `σ, δ`, and its density with respect to `p` lies between `δ` and a
constant if `σ` is small compared with `L^{-1/2}`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ} {m L : ℝ}

/-- the Gaussian mixtures converge to the finite law in `W₂` -/
theorem exists_mixture_law (a : Weights n) (z : Fin n → V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → ∃ q : PTwo V,
    dist q (discrete a z) ≤ C * σ ∧ q.meas = volume.withDensity fun x => ENNReal.ofReal (mixtureDensity a z σ x) := by
  have hz : Measurable z := measurable_of_finite z
  have hG : MemLp (fun w : Fin n × V => w.2) 2 ((weightLaw a).prod (stdGaussian V)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian V)).comp_measurePreserving measurePreserving_snd
  have hZ : MemLp (fun w : Fin n × V => z w.1) 2 ((weightLaw a).prod (stdGaussian V)) :=
    (MemLp.of_discrete (f := z) (μ := weightLaw a)).comp_measurePreserving measurePreserving_fst
  have e1 : lawOf (hZ.toLp _) = discrete a z := by
    refine PTwo.ext_meas ?_
    have h1 := lawOf_labelMap a z
    rw [lawOf_meas, Measure.map_congr hZ.coeFn_toLp, ← h1, lawOf_meas, Measure.map_congr (coeFn_labelMap a z),
      show (fun w : Fin n × V => z w.1) = z ∘ Prod.fst from rfl, ← Measure.map_map hz measurable_fst, measurePreserving_fst.map_eq]
  refine ⟨‖hG.toLp _‖, norm_nonneg _, fun σ hσ => ⟨lawOf (hZ.toLp _ + σ • hG.toLp _), ?_, ?_⟩⟩
  · have hd := dist_lawOf_le (hZ.toLp _ + σ • hG.toLp _) (hZ.toLp _)
    rwa [e1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le, mul_comm] at hd
  · rw [lawOf_meas, ← map_label_add_gaussian a z hσ]
    refine Measure.map_congr ?_
    filter_upwards [Lp.coeFn_add (hZ.toLp _) (σ • hG.toLp _), Lp.coeFn_smul σ (hG.toLp _), hZ.coeFn_toLp, hG.coeFn_toLp]
      with w h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]

/-- the mixture is bounded by a multiple of the target -/
theorem exists_mixtureDensity_le (hL : 0 < L) {U : V → ℝ} (hU : ContDiff ℝ 2 U) (h : HessianLE L U)
    (hI : Integrable fun x => Real.exp (-U x)) (a : Weights n) (z : Fin n → V) {σ : ℝ} (hσ : 0 < σ) (hσL : 4 * L * σ ^ 2 ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, mixtureDensity a z σ x ≤ B * Real.exp (-U x) := by
  have hJ : 0 < ∫ z : V, Real.exp (-(L / 2) * ‖z‖ ^ 2) := integral_exp_pos (integrable_exp_neg_mul_sq_norm (half_pos hL))
  set D := (∫ y, Real.exp (-U y)) / ∫ z : V, Real.exp (-(L / 2) * ‖z‖ ^ 2) with hD
  have hD0 : 0 ≤ D := div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) hJ.le
  have h1 : ∀ x, Real.exp (-U x) ≤ D := fun x => (le_div_iff₀ hJ).2 (exp_neg_mul_integral_le hU h hL hI x)
  set N := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ V : ℝ) / 2) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨∑ i, a.1 i * (N * (D * Real.exp (2 * U 0 + 2 * L * ‖z i‖ ^ 2))),
    Finset.sum_nonneg fun i _ => mul_nonneg (a.2.1 i) (by positivity), fun x => ?_⟩
  rw [mixtureDensity, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc (a.1 i), mul_assoc N]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hN0) (a.2.1 i)
  -- `U(x) ≤ 2 U(0) + L |x|² - U(-x)`
  have h2 := h.midpoint hU 0 x
  rw [zero_add, zero_sub] at h2
  have h3 : ‖x‖ ^ 2 ≤ 2 * ‖x - z i‖ ^ 2 + 2 * ‖z i‖ ^ 2 := by
    have := norm_le_norm_sub_add x (z i)
    nlinarith [norm_nonneg x, sq_nonneg (‖x - z i‖ - ‖z i‖), norm_nonneg (x - z i), norm_nonneg (z i)]
  have h4 : 2 * L * ‖x - z i‖ ^ 2 ≤ ‖x - z i‖ ^ 2 / (2 * σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖x - z i‖]
  calc Real.exp (-‖x - z i‖ ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-U (-x)) * Real.exp (2 * U 0 + 2 * L * ‖z i‖ ^ 2) * Real.exp (-U x) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [neg_div]
        nlinarith
    _ ≤ _ := by gcongr; exact h1 _

/-- convex combinations of laws -/
theorem exists_convexComb (μ p : PTwo V) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ r : PTwo V, r.meas = ENNReal.ofReal (1 - δ) • μ.meas + ENNReal.ofReal δ • p.meas := by
  have hP : IsProbabilityMeasure (ENNReal.ofReal (1 - δ) • μ.meas + ENNReal.ofReal δ • p.meas) := ⟨by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hI : ∀ q : PTwo V, Integrable (fun x => ‖x‖ ^ 2) q.meas := fun q =>
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 q.memLp_id
  have hM : HasFiniteMoment 2 (ENNReal.ofReal (1 - δ) • μ.meas + ENNReal.ofReal δ • p.meas) :=
    hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
      (((hI μ).smul_measure ENNReal.ofReal_ne_top).add_measure ((hI p).smul_measure ENNReal.ofReal_ne_top)))
  exact ⟨WassersteinSpace.mk ⟨_, hP⟩ hM, PTwo.meas_mk _ _⟩

theorem withDensity_convexComb {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ENNReal.ofReal (1 - δ) • (volume.withDensity fun x => ENNReal.ofReal (f x)) +
      ENNReal.ofReal δ • (volume.withDensity fun x => ENNReal.ofReal (g x)) =
        volume.withDensity fun x => ENNReal.ofReal ((1 - δ) * f x + δ * g x) := by
  rw [← withDensity_smul _ hf.ennreal_ofReal, ← withDensity_smul _ hg.ennreal_ofReal,
    ← withDensity_add_left (hf.ennreal_ofReal.const_smul _)]
  congr 1
  funext x
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (hf0 x)) (mul_nonneg h0 (hg0 x))]

/-- **an initial law with density with respect to the target between two positive constants** -/
theorem exists_bounded_ratio (hm : 0 < m) (hL : 0 < L) {p : PTwo V} (hp : p ∈ targetClass ⊤ m L) (a : Weights n) (z : Fin n → V)
    {G : Set (ProbabilityMeasure V)} (hG : IsOpen G) (hs : ((discrete a z : PTwo V) : ProbabilityMeasure V) ∈ G) :
    ∃ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G ∧
      (∃ (ρ : V → ℝ) (b B : ℝ), 0 < b ∧ Measurable ρ ∧ (∀ x, b ≤ ρ x ∧ ρ x ≤ B) ∧
        q₀.meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
      (HasAnalyticDensity p.meas → HasAnalyticDensity q₀.meas) := by
  obtain ⟨U, hUi, hm', hL', hpU⟩ := hp
  have hU : ContDiff ℝ 2 U := hUi.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hI := (target_moments hm hU hm').1
  obtain ⟨C, hC, H⟩ := exists_mixture_law a z
  obtain ⟨ρ₀, hρ₀, hball⟩ : ∃ ρ > 0, ∀ q ∈ Metric.ball (discrete a z) ρ, ((q : PTwo V) : ProbabilityMeasure V) ∈ G :=
    Metric.mem_nhds_iff.1 ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).continuousAt.preimage_mem_nhds
      (hG.mem_nhds hs))
  set σ := min (ρ₀ / (2 * (C + 1))) (1 / (1 + 4 * L)) with hσ
  have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ1 : C * σ < ρ₀ := by
    have h1 : σ ≤ ρ₀ / (2 * (C + 1)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hσ2 : 4 * L * σ ^ 2 ≤ 1 := by
    have h1 : σ ≤ 1 / (1 + 4 * L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨μ, hμ1, hμ2⟩ := H σ hσ0
  have hμG : (μ : ProbabilityMeasure V) ∈ G := hball μ (Metric.mem_ball.2 (hμ1.trans_lt hσ1))
  -- a small multiple of the target
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) ≤ 1 := fun k =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  choose r hr using fun k => exists_convexComb μ p (hδ k).1.le (hδ k).2
  have hlim : Tendsto (fun k => ((r k : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have e : ∀ k, ∫ x, f x ∂(r k).meas = (1 - 1 / ((k : ℝ) + 2)) * ∫ x, f x ∂μ.meas + 1 / ((k : ℝ) + 2) * ∫ x, f x ∂p.meas := fun k => by
      rw [hr k, integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (by linarith [(hδ k).2]), ENNReal.toReal_ofReal (hδ k).1.le, smul_eq_mul, smul_eq_mul]
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (∫ x, f x ∂μ.meas) |>.add (h0.mul_const (∫ x, f x ∂p.meas))
    rw [sub_zero, one_mul, zero_mul, add_zero] at h1
    exact h1.congr fun k => (e k).symm
  obtain ⟨k, hk⟩ := (hlim.eventually (hG.mem_nhds hμG)).exists
  obtain ⟨hδ0, hδ1⟩ := hδ k
  set δ := 1 / ((k : ℝ) + 2) with hδd
  have hmix0 := fun x => (mixtureDensity_pos a z hσ0 x)
  have hmixm : Measurable (mixtureDensity a z σ) := (analyticOnNhd_mixtureDensity a z σ).continuous.measurable
  refine ⟨r k, hk, ?_, fun hA => ?_⟩
  · obtain ⟨B, hB, hB1⟩ := exists_mixtureDensity_le hL hU hL' hI a z hσ0 hσ2
    have hZ : 0 < ∫ y, Real.exp (-U y) := integral_exp_pos hI
    set Z := ∫ y, Real.exp (-U y) with hZd
    have hUm : Measurable U := hU.continuous.measurable
    refine ⟨fun x => (1 - δ) * (mixtureDensity a z σ x * (Z * Real.exp (U x))) + δ, δ, (1 - δ) * (B * Z) + δ, hδ0, by fun_prop,
      fun x => ⟨?_, ?_⟩, ?_⟩
    · have := mul_nonneg (sub_nonneg.2 hδ1) (mul_nonneg (hmix0 x).le (mul_nonneg hZ.le (Real.exp_pos (U x)).le))
      linarith
    · refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hδ1)) δ
      calc _ ≤ B * Real.exp (-U x) * (Z * Real.exp (U x)) := mul_le_mul_of_nonneg_right (hB1 x) (by positivity)
        _ = B * Z * (Real.exp (-U x) * Real.exp (U x)) := by ring
        _ = B * Z := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · have hpd : p.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x) / Z) := hpU
      rw [hr k, hμ2, hpd, withDensity_convexComb hmixm (by fun_prop) (fun x => (hmix0 x).le) (fun x => by positivity) hδ0.le hδ1,
        ← withDensity_mul _ (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e2 : Real.exp (-U x) * Real.exp (U x) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp
      linear_combination (-(Z * mixtureDensity a z σ x * (1 - δ))) * e2
  · obtain ⟨ρ, h1, h2, h3⟩ := hA
    refine ⟨fun x => (1 - δ) * mixtureDensity a z σ x + δ * ρ x,
      (analyticOnNhd_const.mul (analyticOnNhd_mixtureDensity a z σ)).add (analyticOnNhd_const.mul h1), fun x => ?_, ?_⟩
    · have := mul_nonneg (sub_nonneg.2 hδ1) (hmix0 x).le
      linarith [mul_pos hδ0 (h2 x)]
    · rw [hr k, hμ2, h3, withDensity_convexComb hmixm h1.continuous.measurable (fun x => (hmix0 x).le) (fun x => (h2 x).le) hδ0.le hδ1]

/-- the forcing constant of a strict equilibrium is positive -/
theorem IsStrictEquilibrium.forceBound_pos [Nontrivial V] {ε : Coeff} {p : PTwo V} {a : Weights n} {z : Fin n → V} {κ : ℝ}
    (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) : 0 < forceBound ε p a z := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simpa using a.2.2
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv0 := norm_pos_iff.2 hv
  have h1 := hs.strict ⟨0, hn⟩ v
  have h2 := (abs_le.1 ((abs_real_inner_le_norm (fderiv ℝ (velocity ε (discrete a z) p) (z ⟨0, hn⟩) v) v).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) hv0.le))).1
  refine lt_of_lt_of_le (hs.rate_pos.trans_le ?_) (norm_fderiv_velocity_le ε p a z ⟨0, hn⟩)
  have h3 : κ * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (velocity ε (discrete a z) p) (z ⟨0, hn⟩)‖ * ‖v‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h3 (by positivity)

end SGF
