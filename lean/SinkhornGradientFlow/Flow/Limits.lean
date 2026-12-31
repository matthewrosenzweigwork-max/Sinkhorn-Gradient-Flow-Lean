module
public import SinkhornGradientFlow.Flow.Orbit

/-! # Compactness of the orbit and stationarity of the limits

Two clauses of Theorem 2.1 of the manuscript (lines 3143–3199). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V} {ε : Coeff} {q : ℝ → PTwo V}

/-- the laws with a bounded Gaussian moment form a closed set in `W₂` -/
theorem isClosed_setOf_lintegral_exp_sq_le (b : ℝ) (M : ℝ≥0∞) :
    IsClosed {q : PTwo V | ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas ≤ M} := by
  have hfc (n : ℕ) : Continuous fun x : V => min (Real.exp (b * ‖x‖ ^ 2)).toNNReal (n : ℝ≥0) :=
    (continuous_real_toNNReal.comp (by fun_prop : Continuous fun x : V => Real.exp (b * ‖x‖ ^ 2))).min continuous_const
  let f : ℕ → BoundedContinuousFunction V ℝ≥0 := fun n =>
    BoundedContinuousFunction.mkOfBound ⟨_, hfc n⟩ n fun x y => by
      change dist (min (Real.exp (b * ‖x‖ ^ 2)).toNNReal (n : ℝ≥0)) (min (Real.exp (b * ‖y‖ ^ 2)).toNNReal (n : ℝ≥0)) ≤ n
      have h (z : V) : ((min (Real.exp (b * ‖z‖ ^ 2)).toNNReal (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ n :=
        (NNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (NNReal.coe_natCast n)
      rw [NNReal.dist_eq, abs_le]
      constructor
      · linarith [h y, NNReal.coe_nonneg (min (Real.exp (b * ‖x‖ ^ 2)).toNNReal (n : ℝ≥0))]
      · linarith [h x, NNReal.coe_nonneg (min (Real.exp (b * ‖y‖ ^ 2)).toNNReal (n : ℝ≥0))]
  have hf (n : ℕ) (x : V) : (f n x : ℝ≥0∞) = min (ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2))) n := by
    change ((min (Real.exp (b * ‖x‖ ^ 2)).toNNReal (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = _
    rw [ENNReal.coe_min]; rfl
  have key (n : ℕ) : IsClosed {q : PTwo V | ∫⁻ x, f n x ∂q.meas ≤ M} := by
    refine isClosed_le (continuous_iff_continuousAt.2 fun q => ?_) continuous_const
    exact (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1
      ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto q)) (f n)
  convert isClosed_iInter key using 1
  ext q
  simp only [mem_ofPred_eq, mem_iInter]
  have hsup (x : V) : ⨆ n, (f n x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) := by
    simp only [hf]
    refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.ofReal_ne_top (r := Real.exp (b * ‖x‖ ^ 2)))
    exact le_iSup_of_le n (le_min le_rfl hn.le)
  have hmono : Monotone fun n x => (f n x : ℝ≥0∞) := fun i j hij x => by
    simp only [hf]
    exact min_le_min_left _ (by exact_mod_cast hij)
  simp only [← hsup]
  rw [lintegral_iSup (fun n => ((f n).continuous.measurable.coe_nnreal_ennreal)) hmono, iSup_le_iff]

/-- the orbit in the form used below -/
theorem IsFlow.exists_decomposition (hq : IsFlow (fun _ => ε) p q) {b : ℝ} (hb : 0 < b) (hb' : 4 * b < 1 / (2 * ε.1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ → Lp V 2 P),
      (∀ t ≥ 0, q t = lawOf (X t)) ∧ ∀ t ≥ 0, X t - Real.exp (-t) • X 0 ∈ expBall P b (sourceBound ε p b) := by
  obtain ⟨Ω, _, P, _, X, hX, h⟩ := hq
  exact ⟨Ω, _, P, _, X, h, fun t ht => hX.sub_exp_smul_mem hb hb' ht⟩

/-- **the orbit is relatively compact in `W₂`** -/
theorem IsFlow.isCompact_closure (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) :
    IsCompact (closure (q '' Ici 0)) := by
  obtain ⟨b, hb, hb', hM⟩ := exists_sourceBound_ne_top ε hp
  set M := sourceBound ε p b
  obtain ⟨Ω, _, P, _, X, hXq, hXZ⟩ := hq.exists_decomposition hb hb'
  refine (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top (0 : V)).2
    fun η hη => ?_
  -- tail of the initial law
  obtain ⟨R₁, hR₁⟩ := (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top
    (0 : V) (S := {q 0})).1 (by rw [closure_singleton]; exact isCompact_singleton) (η / 8)
    (ENNReal.div_pos hη.ne' (by simp))
  have hR₁' := hR₁ _ rfl
  -- the radius
  have hlim : Tendsto (fun R : ℝ≥0 => ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ≥0 => 32 / (b ^ 2 * (R : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ≥0 => (R : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
      exact (((tendsto_pow_atTop two_ne_zero).comp h0).const_mul_atTop (by positivity : 0 < b ^ 2)).const_div_atTop 32
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (.inr hM) (b := M)
    simpa using h2
  obtain ⟨R, hR, hR2, hR0⟩ := ((hlim.eventually (ge_mem_nhds (ENNReal.half_pos hη.ne'))).and
    ((eventually_ge_atTop (2 * R₁)).and (eventually_gt_atTop 0))).exists
  have hR0' : (0 : ℝ) < R := hR0
  have hR2' : (R₁ : ℝ) ≤ R / 2 := by
    have : ((2 * R₁ : ℝ≥0) : ℝ) ≤ R := hR2
    push_cast at this; linarith
  refine ⟨R, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [setLIntegral_edist_eq] at hR₁' ⊢
  have hs (r : ℝ) : MeasurableSet {y : V | r ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  have hT (r : ℝ) : Measurable fun y : V => ENNReal.ofReal ({y : V | r ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) y) :=
    ((by fun_prop : Measurable fun y : V => ‖y‖ ^ 2).indicator (hs r)).ennreal_ofReal
  rw [hXq t ht, ← (measurePreserving_lawOf (X t)).lintegral_comp (hT R)]
  rw [hXq 0 le_rfl, ← (measurePreserving_lawOf (X 0)).lintegral_comp (hT R₁)] at hR₁'
  set Z := X t - Real.exp (-t) • X 0 with hZ
  have hZm := mem_expBall.1 (hXZ t ht)
  have m1 : Measurable fun w => ENNReal.ofReal ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (X 0 w)) :=
    (hT R₁).comp (Lp.stronglyMeasurable (X 0)).measurable
  have m2 : Measurable fun w => ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2)) :=
    (measurable_expSq b).comp (Lp.stronglyMeasurable Z).measurable
  calc ∫⁻ w, ENNReal.ofReal ({y : V | (R : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (X t w)) ∂P
      ≤ ∫⁻ w, (4 * ENNReal.ofReal ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (X 0 w)) +
          ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2))) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [Lp.coeFn_sub (X t) (Real.exp (-t) • X 0), Lp.coeFn_smul (Real.exp (-t)) (X 0)] with w h1 h2
        have e : X t w = Real.exp (-t) • X 0 w + Z w := by
          rw [hZ, h1, Pi.sub_apply, h2, Pi.smul_apply, add_sub_cancel]
        have h3 := indicator_sq_add_le (x := X 0 w) (z := Z w) (Real.exp_pos (-t)).le
          (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) hb hR0'
        have h4 : ({y : V | (R : ℝ) / 2 ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (X 0 w) : ℝ) ≤
            {y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (X 0 w) :=
          indicator_le_indicator_of_subset (fun y hy => hR2'.trans hy) (fun _ => sq_nonneg _) _
        have h0 : 0 ≤ ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (X 0 w) : ℝ) :=
          indicator_nonneg (fun _ _ => sq_nonneg _) _
        rw [e, ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h3.trans (by gcongr))
    _ = 4 * ∫⁻ w, ENNReal.ofReal ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (X 0 w)) ∂P +
          ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2)) ∂P := by
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2]
    _ ≤ 4 * (η / 8) + ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * M := by gcongr
    _ ≤ η / 2 + η / 2 := by
        gcongr
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ← mul_div_assoc,
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    _ = η := ENNReal.add_halves η

/-- every limit of the orbit has a Gaussian moment -/
theorem IsFlow.hasGaussianMoment_of_mapClusterPt (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q)
    {s : PTwo V} (hs : MapClusterPt s atTop q) : HasGaussianMoment s.meas := by
  obtain ⟨b, hb, hb', hM⟩ := exists_sourceBound_ne_top ε hp
  obtain ⟨Ω, _, P, _, X, hXq, hXZ⟩ := hq.exists_decomposition hb hb'
  obtain ⟨U, hU, hUs⟩ := mapClusterPt_iff_ultrafilter.1 hs
  have h1 : Tendsto (fun t => lawOf (X t - Real.exp (-t) • X 0)) U (𝓝 s) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun t => Real.exp (-t) * ‖X 0‖ + dist (q t) s)
      (.of_forall fun _ => dist_nonneg) ?_ ?_)
    · filter_upwards [hU (eventually_ge_atTop 0)] with t ht
      refine (dist_triangle _ (q t) _).trans (add_le_add_left ?_ _)
      rw [hXq t ht]
      refine (dist_lawOf_le _ _).trans (le_of_eq ?_)
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    · simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.mono_left hU).mul_const ‖X 0‖).add
        (tendsto_iff_dist_tendsto_zero.1 hUs)
  have h2 := (isClosed_setOf_lintegral_exp_sq_le b (sourceBound ε p b)).mem_of_tendsto h1
    (by filter_upwards [hU (eventually_ge_atTop 0)] with t ht using mem_expBall_iff_lawOf.1 (hXZ t ht))
  exact ⟨b, hb, (lintegral_ofReal_ne_top_iff_integrable (by fun_prop : Continuous fun x : V =>
    Real.exp (b * ‖x‖ ^ 2)).aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top hM h2)⟩

/-- **every limit of the orbit is stationary** -/
theorem IsFlow.isStationary_of_mapClusterPt (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hp' : HasGaussianMoment p.meas)
    (hq : IsFlow (fun _ => ε) p q) {s : PTwo V} (hs : MapClusterPt s atTop q) : IsStationary ε s p := by
  obtain ⟨U, hU, hUs⟩ := mapClusterPt_iff_ultrafilter.1 hs
  have hS := continuous_sinkhornDiv ε p
  -- the divergence along the flow stays above its value at the limit
  have hlow : ∀ t ≥ 0, sinkhornDiv ε s p ≤ sinkhornDiv ε (q t) p := fun t ht => by
    refine le_of_tendsto ((hS.tendsto s).comp hUs) ?_
    filter_upwards [hU (eventually_ge_atTop t)] with r hr
    exact hq.antitoneOn_sinkhornDiv ht (ht.trans hr) hr
  -- the flow from the limit
  obtain ⟨σ, hσ, hσ0⟩ := exists_isFlow (continuous_const (y := ε)) hm hp s
  have hconst : ∀ u ≥ 0, sinkhornDiv ε (σ u) p = sinkhornDiv ε s p := fun u hu => by
    refine le_antisymm (hσ0 ▸ hσ.antitoneOn_sinkhornDiv (mem_Ici.2 le_rfl) hu hu) ?_
    have h0 : Tendsto (fun t => Real.exp (u / (m * ε.1)) * dist (q t) s) U (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hUs).const_mul (Real.exp (u / (m * ε.1)))
      rwa [mul_zero] at this
    have h1 : Tendsto (fun t => q (t + u)) U (𝓝 (σ u)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h0)
      filter_upwards [hU (eventually_ge_atTop 0)] with t ht
      have := (hq.shift continuous_const ht).dist_le hm hp hσ hu
      rwa [hσ0, add_zero] at this
    refine ge_of_tendsto ((hS.tendsto _).comp h1) ?_
    filter_upwards [hU (eventually_ge_atTop 0)] with t ht using hlow _ (add_nonneg ht hu)
  -- the derivative at time zero vanishes
  have h1 := hσ.hasDerivWithinAt_sinkhornDiv le_rfl
  have h2 : HasDerivWithinAt (fun u => sinkhornDiv ε (σ u) p) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (sinkhornDiv ε s p)).congr (fun u hu => hconst u hu) (hconst 0 le_rfl)
  have h3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
  rw [hσ0, neg_eq_zero] at h3
  rw [isStationary_iff ε hp']
  have hi : Integrable (fun x => ‖velocity ε s p x‖ ^ 2) s.meas := (memLp_velocity ε s p).integrable_norm_pow two_ne_zero
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 h3] with x hx
  simpa using hx

end SGF
