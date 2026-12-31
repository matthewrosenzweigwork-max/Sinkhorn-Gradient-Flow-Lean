module
public import SinkhornGradientFlow.Cooling.Prescribed
public import SinkhornGradientFlow.Flow.Orbit
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-! # Compactness and uniform convergence for the delayed curves (l. 10452–10467) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : PTwo V}

/-- the laws of variables dominated by one function in `L²` are relatively compact in `W₂` -/
theorem isCompact_closure_dominated {g : Ω → ℝ} (hg : MemLp g 2 P) :
    IsCompact (closure {q : PTwo V | ∃ Z : Lp V 2 P, lawOf Z = q ∧ ∀ᵐ w ∂P, ‖Z w‖ ≤ g w}) := by
  refine (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top (0 : V)).2
    fun η hη => ?_
  obtain ⟨M, hM⟩ := hg.eLpNorm_indicator_norm_ge_le (ε := η ^ (2⁻¹ : ℝ)) (ENNReal.rpow_pos_of_nonneg hη (by norm_num))
  set A : Set Ω := {x | M ≤ ‖g x‖₊} with hA
  have hgA : AEStronglyMeasurable (A.indicator g) P :=
    hg.aestronglyMeasurable.indicator₀ (nullMeasurableSet_le aemeasurable_const hg.aestronglyMeasurable.nnNorm.aemeasurable.coe_nnreal_real)
  refine ⟨M.toNNReal, ?_⟩
  rintro _ ⟨Z, rfl, hZ⟩
  rw [setLIntegral_edist_eq]
  have hs (r : ℝ) : MeasurableSet {y : V | r ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  rw [← (measurePreserving_lawOf Z).lintegral_comp
    (((by fun_prop : Measurable fun y : V => ‖y‖ ^ 2).indicator (hs M.toNNReal)).ennreal_ofReal)]
  calc ∫⁻ w, ENNReal.ofReal ({y : V | ((M.toNNReal : ℝ≥0) : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (Z w)) ∂P
      ≤ ∫⁻ w, ‖A.indicator g w‖ₑ ^ 2 ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hZ] with w hw
        by_cases h : Z w ∈ {y : V | ((M.toNNReal : ℝ≥0) : ℝ) ≤ ‖y‖}
        · have h1 : w ∈ A := by
            have h2 : ((M.toNNReal : ℝ≥0) : ℝ) ≤ ‖Z w‖ := h
            exact (Real.le_coe_toNNReal M).trans (h2.trans (hw.trans (le_abs_self _)))
          rw [indicator_of_mem h, indicator_of_mem h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hw.trans (le_abs_self _)) 2)
        · rw [indicator_of_notMem h, ENNReal.ofReal_zero]; exact zero_le
    _ = eLpNorm (A.indicator g) 2 P ^ 2 := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hgA, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ (η ^ (2⁻¹ : ℝ)) ^ 2 := by gcongr
    _ = η := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- a variable that is small off the tail of a function in `L²` is small in `L²` -/
theorem norm_le_of_tail {g : Ω → ℝ} {A : Set Ω} {η : ℝ} (hη : 0 ≤ η)
    (hA : eLpNorm (A.indicator g) 2 P ≤ ENNReal.ofReal η) {Z : Lp V 2 P} (hZ : ∀ᵐ w ∂P, ‖Z w‖ ≤ η + A.indicator g w) :
    ‖Z‖ ≤ 2 * η := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc eLpNorm Z 2 P ≤ eLpNorm ((fun _ => η) + A.indicator g) 2 P := eLpNorm_mono_ae_real (Lp.aestronglyMeasurable Z) hZ
    _ ≤ eLpNorm (fun _ : Ω => η) 2 P + eLpNorm (A.indicator g) 2 P := eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := by
        gcongr
        rw [eLpNorm_const η two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hη]
    _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη hη, two_mul]

/-- **l. 10459–10463**: the velocity depends uniformly on the law, near a compact set of coefficients and laws -/
theorem exists_field_close (hp : HasGaussianMoment p.meas) {S : Set (Coeff × PTwo V)} (hS : IsCompact S) (R : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ η > 0, ∀ (c : Coeff) (r r' : PTwo V), (c, r) ∈ S → dist r r' < η → ∀ x : V, ‖x‖ ≤ R →
      ‖velocity c r' p x - velocity c r p x‖ ≤ δ := by
  have hc : Continuous (Function.uncurry fun (z : Coeff × PTwo V) => velocity z.1 z.2 p) :=
    continuous_uncurry_velocity (T := Coeff × PTwo V) (ε := Prod.fst) (q := Prod.snd) continuous_fst continuous_snd hp
  have h := (hS.prod (isCompact_closedBall (0 : V) R)).uniformContinuousAt_of_continuousAt _
    (fun z _ => hc.continuousAt) (Metric.dist_mem_uniformity hδ)
  obtain ⟨η, hη, h1⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨η, hη, fun c r r' hr hrr x hx => ?_⟩
  have h2 : dist (((c, r), x) : (Coeff × PTwo V) × V) ((c, r'), x) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    exact max_lt (max_lt hη hrr) hη
  have h3 : dist (velocity c r p x) (velocity c r' p x) < δ := h1 h2 ⟨hr, mem_closedBall_zero_iff.2 hx⟩
  rw [dist_comm, dist_eq_norm] at h3
  exact h3.le

/-- pointwise convergence of equally Lipschitz curves is uniform on bounded intervals -/
theorem eventually_forall_dist_le {M : Type*} [PseudoMetricSpace M] {L : Filter ℕ} {f : ℕ → ℝ → M} {g : ℝ → M} {C T : ℝ}
    (hf : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (f n s) (f n t) ≤ C * |s - t|)
    (hg : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (g s) (g t) ≤ C * |s - t|)
    (h : ∀ t ∈ Icc 0 T, Tendsto (fun n => f n t) L (𝓝 (g t))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in L, ∀ t ∈ Icc 0 T, dist (f n t) (g t) ≤ η := by
  set ρ := η / (3 * (|C| + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨N, hN, hNf, hcov⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := (0 : ℝ)) (b := T)) hρ0
  have h1 : ∀ᶠ n in L, ∀ t ∈ N, dist (f n t) (g t) < η / 3 :=
    (eventually_all_finite hNf).2 fun t ht => (tendsto_iff_dist_tendsto_zero.1 (h t (hN ht))).eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1] with n hn t ht
  obtain ⟨s, hs, hst⟩ := mem_iUnion₂.1 (hcov ht)
  have h2 : C * |t - s| ≤ η / 3 := by
    have h3 : |t - s| ≤ ρ := (mem_ball_iff_norm.1 hst).le
    calc C * |t - s| ≤ (|C| + 1) * ρ := by
          gcongr
          linarith [le_abs_self C]
      _ = η / 3 := by rw [hρ]; field_simp
  have h4 := hf n t ht s (hN hs)
  have h5 := hg s (hN hs) t ht
  rw [abs_sub_comm] at h5
  linarith [dist_triangle4 (f n t) (f n s) (g s) (g t), hn s hs]

/-- a curve that is Lipschitz on bounded intervals is continuous -/
theorem continuousOn_of_lipschitz {M : Type*} [PseudoMetricSpace M] {f : ℝ → M}
    (hf : ∀ T ≥ 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (f s) (f t) ≤ B * |s - t|) : ContinuousOn f (Ici 0) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  obtain ⟨B, hB, h⟩ := hf (t + 1) (by linarith)
  have h1 : LipschitzOnWith B.toNNReal f (Icc 0 (t + 1)) := LipschitzOnWith.of_dist_le_mul fun s hs r hr => by
    rw [Real.coe_toNNReal _ hB, Real.dist_eq]; exact h s hs r hr
  refine (h1.continuousOn t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t))] with s hs
  exact ⟨hs.1, (mem_Iio.1 hs.2).le⟩

end SGF.CoolStart
