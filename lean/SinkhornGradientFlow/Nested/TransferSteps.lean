module
public import SinkhornGradientFlow.Strict.Closeness
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.Strict.SampleBounds
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-! # N133 (eq:strict-error), l. 5791, with the probability of `X ≠ A` -/
/-! Also the Gaussian smoothing, l. 5871–5873, the rounding to a finite set, l. 5895–5908, and the fourth moment of an average,
l. 5918–5919. -/

public section
open TopologicalSpace MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q s : PTwo V}

/-- (eq:strict-error), l. 5791, with the probability of `X ≠ A` -/
theorem exists_velocity_close (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ≥0)
    {e : ℝ} (he : 0 < e) : ∃ δ > 0, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X A : Lp V 2 P)
      (ε' : Coeff) (p' : PTwo V), (∀ᵐ w ∂P, ‖A w‖ ≤ R) → ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p'.meas ≤ K →
      P.real {w | X w ≠ A w} + dist p' p + |ε'.1 - ε.1| ≤ δ → ∀ x ∈ Metric.closedBall (0 : V) R,
        ‖velocity ε' (lawOf X) p' x - velocity ε (lawOf A) p x‖ ≤ e ∧
        ‖fderiv ℝ (velocity ε' (lawOf X) p') x - fderiv ℝ (velocity ε (lawOf A) p) x‖ ≤ e := by
  obtain ⟨δ, hδ, H⟩ := exists_uniform_velocity_close ε hp R hb K he
  refine ⟨δ / 2, half_pos hδ, fun Ω _ P _ X A ε' p' hA hp' hs => ?_⟩
  have h1 : 0 ≤ P.real {w | X w ≠ A w} := measureReal_nonneg
  have h2 : 0 ≤ dist p' p := dist_nonneg
  have h3 := abs_nonneg (ε'.1 - ε.1)
  refine H ε' p' (lawOf X) (lawOf A) (by linarith) (by linarith) hp' ?_ fun φ hφ hL => ?_
  · have : ∀ᵐ x ∂(lawOf A).meas, x ∈ Metric.closedBall (0 : V) R := by
      rw [lawOf_meas]
      refine (ae_map_iff (p := fun x => x ∈ Metric.closedBall (0 : V) R) (Lp.aestronglyMeasurable A).aemeasurable
        Metric.isClosed_closedBall.measurableSet).2 ?_
      filter_upwards [hA] with w hw
      simpa using hw
    exact this
  · have mφ := hL.continuous.measurable
    have mX := (Lp.stronglyMeasurable X).measurable
    have mA := (Lp.stronglyMeasurable A).measurable
    have iX : Integrable (fun w => φ (X w)) P := Integrable.of_bound (mφ.comp mX).aestronglyMeasurable 1 (ae_of_all _ fun w => hφ _)
    have iA : Integrable (fun w => φ (A w)) P := Integrable.of_bound (mφ.comp mA).aestronglyMeasurable 1 (ae_of_all _ fun w => hφ _)
    have mS : MeasurableSet {w | X w ≠ A w} := (measurableSet_eq_fun mX mA).compl
    rw [lawOf_meas, lawOf_meas, integral_map mX.aemeasurable hL.continuous.aestronglyMeasurable,
      integral_map mA.aemeasurable hL.continuous.aestronglyMeasurable, ← integral_sub iX iA]
    calc |∫ w, (φ (X w) - φ (A w)) ∂P| ≤ ∫ w, |φ (X w) - φ (A w)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ w, {w | X w ≠ A w}.indicator (fun _ => (2 : ℝ)) w ∂P := by
          refine integral_mono (iX.sub iA).abs ((integrable_const 2).indicator mS) fun w => ?_
          by_cases hw : X w = A w
          · simp [hw]
          · rw [indicator_of_mem (show w ∈ {w | X w ≠ A w} from hw)]
            have := hφ (X w); have := hφ (A w)
            exact (abs_sub _ _).trans (by linarith)
      _ = 2 * P.real {w | X w ≠ A w} := by rw [integral_indicator_const _ mS, smul_eq_mul, mul_comm]
      _ ≤ δ := by linarith

/-- l. 5871–5873 -/
theorem dist_gaussian_smoothing_le {s q : PTwo V} {σ : ℝ} (hσ : 0 ≤ σ) (hq : q.meas = s.meas ∗ (stdGaussian V).map (σ • ·)) :
    dist q s ≤ σ * √(Module.finrank ℝ V) := by
  have mG : MemLp (fun x : V => x) 2 (stdGaussian V) := IsGaussian.memLp_two_id
  have hG : MemLp (fun w : V × V => w.2) 2 (s.meas.prod (stdGaussian V)) := mG.comp_measurePreserving measurePreserving_snd
  have hZ : MemLp (fun w : V × V => w.1) 2 (s.meas.prod (stdGaussian V)) := s.memLp_id.comp_measurePreserving measurePreserving_fst
  have e1 : lawOf (hZ.toLp _) = s := PTwo.ext_meas (by
    rw [lawOf_meas, Measure.map_congr hZ.coeFn_toLp]; exact measurePreserving_fst.map_eq)
  have e2 : lawOf (hZ.toLp _ + σ • hG.toLp _) = q := PTwo.ext_meas (by
    have h0 : (hZ.toLp _ + σ • hG.toLp _ : Lp V 2 _) =ᵐ[s.meas.prod (stdGaussian V)] fun w => w.1 + σ • w.2 := by
      filter_upwards [Lp.coeFn_add (hZ.toLp _) (σ • hG.toLp _), Lp.coeFn_smul σ (hG.toLp _), hZ.coeFn_toLp, hG.coeFn_toLp]
        with w h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
    rw [lawOf_meas, Measure.map_congr h0, hq, Measure.conv]
    have h5 : s.meas.prod ((stdGaussian V).map (σ • ·)) = (s.meas.prod (stdGaussian V)).map (Prod.map id (σ • ·)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    rw [h5, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl)
  have hd := dist_lawOf_le (hZ.toLp _ + σ • hG.toLp _) (hZ.toLp _)
  rw [e1, e2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ] at hd
  refine hd.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hσ)
  rw [norm_sq_eq_integral_lawOf, lawOf_meas, Measure.map_congr hG.coeFn_toLp]
  rw [show (s.meas.prod (stdGaussian V)).map (fun w : V × V => w.2) = stdGaussian V from measurePreserving_snd.map_eq]
  have b := stdOrthonormalBasis ℝ V
  have h6 : ∀ x : V, ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := fun x => by
    rw [← b.sum_sq_norm_inner_right x]; simp
  have h7 : ∀ i, MemLp (fun x : V => ⟪b i, x⟫) 2 (stdGaussian V) := fun i => mG.const_inner (b i)
  simp only [h6]
  rw [integral_finsetSum _ fun i _ => (h7 i).integrable_sq]
  have h8 : ∀ i, ∫ x, ⟪b i, x⟫ ^ 2 ∂(stdGaussian V) = 1 := fun i => by
    have h9 := TauCeti.Probability.covariance_inner_stdGaussian (E := V) (b i) (b i)
    have h10 : ∫ x, ⟪b i, x⟫ ∂(stdGaussian V) = 0 := by
      rw [integral_inner (mG.integrable one_le_two), integral_id_stdGaussian, inner_zero_right]
    rw [covariance_self (by fun_prop), variance_of_integral_eq_zero (by fun_prop) h10] at h9
    simpa using h9
  simp [h8]

theorem exists_coupling_of_common {p q : PTwo V} {κ α β : Measure V} (hq : q.meas = κ + α) (hp : p.meas = κ + β) :
    ∃ Q : Measure (V × V), IsCoupling Q q.meas p.meas ∧ ∀ D : ℝ≥0∞, (∀ᵐ x ∂α, ∀ᵐ y ∂β, ‖x - y‖ₑ ^ 2 ≤ D) →
      ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂Q ≤ D * α univ := by
  have hκ : IsFiniteMeasure κ := ⟨by
    have : κ univ ≤ q.meas univ := by rw [hq]; exact Measure.le_add_right le_rfl univ
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hα : IsFiniteMeasure α := ⟨by
    have : α univ ≤ q.meas univ := by rw [hq]; exact Measure.le_add_left le_rfl univ
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hβ : IsFiniteMeasure β := ⟨by
    have : β univ ≤ p.meas univ := by rw [hp]; exact Measure.le_add_left le_rfl univ
    exact this.trans_lt (measure_lt_top _ _)⟩
  have hαβ : α univ = β univ := by
    have h1 : κ univ + α univ = κ univ + β univ := by
      rw [← add_apply, ← add_apply, ← hq, ← hp, measure_univ, measure_univ]
    exact (ENNReal.add_right_inj (measure_ne_top κ univ)).1 h1
  set t := α univ with ht
  have htt : t ≠ ⊤ := measure_ne_top α univ
  have hs : ∀ ρ : Measure V, ρ univ = t → t⁻¹ • t • ρ = ρ := by
    intro ρ hρ
    rcases eq_or_ne t 0 with h0 | h0
    · rw [h0] at hρ
      rw [Measure.measure_univ_eq_zero.1 hρ, smul_zero, smul_zero]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 htt, one_smul]
  have hdiag : Measurable fun x : V => (x, x) := by fun_prop
  refine ⟨κ.map (fun x => (x, x)) + t⁻¹ • α.prod β, ⟨?_, ?_⟩, fun D hD => ?_⟩
  · rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
      Measure.map_smul, Measure.map_fst_prod, ← hαβ, hs α rfl, hq]
    · congr 1
      exact Measure.map_id
    · exact measurable_fst.aemeasurable
  · rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
      Measure.map_smul, Measure.map_snd_prod, hs β hαβ.symm, hp]
    · congr 1
      exact Measure.map_id
    · exact measurable_snd.aemeasurable
  · have hf : Measurable fun z : V × V => ‖z.1 - z.2‖ₑ ^ 2 := by
      have : Measurable fun z : V × V => z.1 - z.2 := by fun_prop
      exact this.eNorm.pow_const 2
    rw [lintegral_add_measure, lintegral_map hf hdiag, lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hf.aemeasurable]
    have h1 : ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ 2 ∂β ∂α ≤ D * t * t := by
      calc _ ≤ ∫⁻ _, D * t ∂α := by
            refine lintegral_mono_ae ?_
            filter_upwards [hD] with x hx
            refine (lintegral_mono_ae hx).trans ?_
            rw [lintegral_const, ← hαβ]
        _ = _ := by rw [lintegral_const]
    calc _ ≤ 0 + t⁻¹ * (D * t * t) := by gcongr; simp
      _ = t⁻¹ * t * (D * t) := by ring
      _ ≤ 1 * (D * t) := by gcongr; exact ENNReal.inv_mul_le_one t
      _ = _ := one_mul _

/-- l. 5903–5908: rounding to a finite set -/
theorem dist_le_of_finite_range {T : V → V} (hT : Measurable T) {Z : Finset V} (hZ : ∀ y, T y ∈ Z) (q p : PTwo V) :
    dist q p ≤ √(∫ y, ‖y - T y‖ ^ 2 ∂q.meas) +
      Metric.diam (Z : Set V) * √(1 / 2 * ∑ z ∈ Z, |(q.meas.map T).real {z} - (p.meas.map T).real {z}|) +
      √(∫ y, ‖y - T y‖ ^ 2 ∂p.meas) := by
  classical
  obtain ⟨B, hB⟩ := (Z.finite_toSet.isBounded).exists_norm_le
  have mT : ∀ r : PTwo V, MemLp T 2 r.meas := fun r =>
    MemLp.of_bound hT.aestronglyMeasurable B (ae_of_all _ fun y => hB _ (hZ y))
  have h1 : ∀ r : PTwo V, dist r (lawOf (mT r).toLp) ≤ √(∫ y, ‖y - T y‖ ^ 2 ∂r.meas) := fun r => by
    have a := dist_lawOf_le (r.memLp_id.toLp _) ((mT r).toLp)
    have e1 : lawOf (r.memLp_id.toLp _) = r := PTwo.ext_meas (by
      rw [lawOf_meas, Measure.map_congr r.memLp_id.coeFn_toLp]; exact Measure.map_id)
    rw [e1] at a
    refine a.trans (Real.le_sqrt_of_sq_le ?_)
    rw [← MemLp.toLp_sub, norm_sq_eq_integral_lawOf, lawOf_meas, Measure.map_congr (MemLp.coeFn_toLp _),
      integral_map ((measurable_id'.sub hT).aemeasurable) (by fun_prop)]
    exact le_rfl
  have em : ∀ r : PTwo V, (lawOf (mT r).toLp).meas = r.meas.map T := fun r => by
    rw [lawOf_meas, Measure.map_congr (mT r).coeFn_toLp]
  have hTZ : ∀ r : PTwo V, ∀ᵐ y ∂(r.meas.map T), y ∈ (Z : Set V) := fun r =>
    (ae_map_iff hT.aemeasurable (Z.finite_toSet.measurableSet)).2 (ae_of_all _ hZ)
  -- the masses of the finite range
  set a : V → ℝ := fun z => (q.meas.map T).real {z} with ha
  set b : V → ℝ := fun z => (p.meas.map T).real {z} with hb
  have hsum : ∀ r : PTwo V, r.meas.map T = ∑ z ∈ Z, ENNReal.ofReal ((r.meas.map T).real {z}) • Measure.dirac z := fun r => by
    have hr : IsProbabilityMeasure (r.meas.map T) := inferInstance
    ext A hA
    rw [sum_apply]
    have h2 : (r.meas.map T) A = (r.meas.map T) (⋃ z ∈ Z, A ∩ {z}) := by
      refine measure_congr ?_
      filter_upwards [hTZ r] with y hy
      have hy' : y ∈ Z := hy
      change y ∈ A ↔ y ∈ ⋃ z ∈ Z, A ∩ {z}
      simp [hy']
    rw [h2, measure_biUnion_finset (fun x _ y _ hxy => (disjoint_singleton.2 hxy).mono inter_subset_right inter_subset_right)
      fun z _ => hA.inter (measurableSet_singleton z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [smul_apply, Measure.dirac_apply' _ hA, ofReal_measureReal, smul_eq_mul]
    by_cases hz : z ∈ A
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hz), indicator_of_mem hz, Pi.one_apply, mul_one]
    · rw [inter_singleton_eq_empty.2 hz, indicator_of_notMem hz, measure_empty, mul_zero]
  have hone : ∀ r : PTwo V, ∑ z ∈ Z, (r.meas.map T).real {z} = 1 := fun r => by
    have hr : IsProbabilityMeasure (r.meas.map T) := inferInstance
    have h2 := congrArg (fun μ : Measure V => (μ univ).toReal) (hsum r)
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.toReal_one] at h2
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top] at h2
    simpa only [ENNReal.toReal_ofReal measureReal_nonneg] using h2.symm
  have ha0 : ∀ z, 0 ≤ a z := fun z => measureReal_nonneg
  have hb0 : ∀ z, 0 ≤ b z := fun z => measureReal_nonneg
  have split : ∀ u w : V → ℝ, (∀ z, 0 ≤ u z) → (∀ z, 0 ≤ w z) → ∑ z ∈ Z, ENNReal.ofReal (u z) • Measure.dirac z =
      ∑ z ∈ Z, ENNReal.ofReal (min (u z) (w z)) • Measure.dirac z +
        ∑ z ∈ Z, ENNReal.ofReal (u z - min (u z) (w z)) • Measure.dirac z := fun u w hu hw => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← add_smul, ← ENNReal.ofReal_add (le_min (hu z) (hw z)) (sub_nonneg.2 (min_le_left _ _)), add_sub_cancel]
  have q1 := (em q).trans ((hsum q).trans (split a b ha0 hb0))
  have p1 := (em p).trans ((hsum p).trans (split b a hb0 ha0))
  have hmin : ∀ z, min (b z) (a z) = min (a z) (b z) := fun z => min_comm _ _
  simp only [hmin] at p1
  obtain ⟨Q, hQ, hQ2⟩ := exists_coupling_of_common q1 p1
  have hmem : ∀ u : V → ℝ, ∀ᵐ x ∂(∑ z ∈ Z, ENNReal.ofReal (u z) • Measure.dirac z), x ∈ (Z : Set V) := fun u => by
    rw [ae_iff, sum_apply]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hc : MeasurableSet {x : V | x ∉ (Z : Set V)} := Z.finite_toSet.measurableSet.compl
    rw [smul_apply, Measure.dirac_apply' _ hc]
    simp [hz]
  have h3 := (dist_sq_isLeast _ _).2 Q hQ |>.trans (hQ2 (ENNReal.ofReal (Metric.diam (Z : Set V) ^ 2)) (by
    filter_upwards [hmem _] with x hx
    filter_upwards [hmem _] with y hy
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem Z.finite_toSet.isBounded hx hy))
  have ht : (∑ z ∈ Z, ENNReal.ofReal (a z - min (a z) (b z)) • Measure.dirac z) univ =
      ENNReal.ofReal (1 / 2 * ∑ z ∈ Z, |a z - b z|) := by
    rw [sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => sub_nonneg.2 (min_le_left _ _)]
    congr 1
    have h4 : ∀ z, a z - min (a z) (b z) = 1 / 2 * |a z - b z| + 1 / 2 * (a z - b z) := fun z => by
      rcases le_total (a z) (b z) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [h4]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hone q, hone p]
    ring
  have hS : 0 ≤ 1 / 2 * ∑ z ∈ Z, |a z - b z| := by positivity
  rw [ht, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h5 : dist (lawOf (mT q).toLp) (lawOf (mT p).toLp) ≤ Metric.diam (Z : Set V) * √(1 / 2 * ∑ z ∈ Z, |a z - b z|) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg Metric.diam_nonneg (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hS]; exact h3
  have h6 := dist_triangle4 q (lawOf (mT q).toLp) (lawOf (mT p).toLp) p
  have h7 := h1 p
  rw [dist_comm] at h7
  linarith [h1 q]

/-- l. 5895–5900: one rounding for all laws with a common Gaussian moment bound -/
theorem exists_rounding {b : ℝ} (hb : 0 < b) (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : V → V, Measurable T ∧ (range T).Finite ∧ (∃ R : ℝ, ∀ y, R < ‖y‖ → T y = 0) ∧
      ∀ p ∈ gaussianSet V b (K : ℝ≥0∞), Integrable (fun y => ‖y - T y‖ ^ 2) p.meas ∧ ∫ y, ‖y - T y‖ ^ 2 ∂p.meas < δ ^ 2 := by
  classical
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ 2 * K / (b ^ 2 * R ^ 2) < δ ^ 2 / 2 := by
    have h1 : Tendsto (fun R : ℝ => 2 * K / (b ^ 2 * R ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity))
    exact ((eventually_gt_atTop 0).and (h1.eventually (gt_mem_nhds (by positivity)))).exists
  set η := δ / 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y ∈ Metric.closedBall (0 : V) R, ∃ k ≤ N, dist (denseSeq V k) y < η := by
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : V) R).elim_finite_subcover (fun k : ℕ => Metric.ball (denseSeq V k) η)
      (fun k => Metric.isOpen_ball) fun y _ => by
        obtain ⟨k, hk⟩ := (denseRange_denseSeq V).exists_dist_lt y hη0
        exact mem_iUnion.2 ⟨k, by simpa [Metric.mem_ball] using hk⟩
    refine ⟨t.sup id, fun y hy => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨k, Finset.le_sup (f := id) hk1, by rw [dist_comm]; exact hk2⟩
  set e := SimpleFunc.nearestPt (denseSeq V) N with he
  have hB := (Metric.isClosed_closedBall (x := (0 : V)) (ε := R)).measurableSet
  refine ⟨(Metric.closedBall (0 : V) R).piecewise e 0, e.measurable.piecewise hB measurable_const, ?_, ⟨R, fun y hy => ?_⟩, fun p hp => ?_⟩
  · refine ((e.finite_range).union (finite_singleton (0 : V))).subset ?_
    rintro _ ⟨y, rfl⟩
    by_cases h : y ∈ Metric.closedBall (0 : V) R
    · rw [piecewise_eq_of_mem _ _ _ h]; exact .inl ⟨y, rfl⟩
    · rw [piecewise_eq_of_notMem _ _ _ h]; exact .inr rfl
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using hy)]; rfl
  · have hG : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂p.meas ≤ K := hp
    have iG : Integrable (fun x : V => Real.exp (b * ‖x‖ ^ 2)) p.meas :=
      ⟨by fun_prop, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
        exact hG.trans_lt ENNReal.coe_lt_top⟩
    have eG : ∫ x, Real.exp (b * ‖x‖ ^ 2) ∂p.meas ≤ K := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop)]
      exact ENNReal.toReal_le_coe_of_le_coe hG
    have hpt : ∀ y : V, ‖y - (Metric.closedBall (0 : V) R).piecewise e 0 y‖ ^ 2 ≤
        η ^ 2 + 2 / (b ^ 2 * R ^ 2) * Real.exp (b * ‖y‖ ^ 2) := fun y => by
      have h0 : 0 ≤ 2 / (b ^ 2 * R ^ 2) * Real.exp (b * ‖y‖ ^ 2) := by positivity
      by_cases h : y ∈ Metric.closedBall (0 : V) R
      · rw [piecewise_eq_of_mem _ _ _ h]
        obtain ⟨k, hk, hk2⟩ := hN y h
        have h1 := SimpleFunc.edist_nearestPt_le (denseSeq V) y hk
        rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← he] at h1
        have h2 : ‖y - e y‖ ≤ η := by rw [← dist_eq_norm, dist_comm]; exact h1.trans hk2.le
        linarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]
      · rw [piecewise_eq_of_notMem _ _ _ h, Pi.zero_apply, sub_zero]
        have h1 : R ≤ ‖y‖ := by
          rw [mem_closedBall_zero_iff, not_le] at h; exact h.le
        have h2 := Real.quadratic_le_exp_of_nonneg (x := b * ‖y‖ ^ 2) (by positivity)
        have h3 : (b * ‖y‖ ^ 2) ^ 2 / 2 ≤ Real.exp (b * ‖y‖ ^ 2) := by nlinarith [mul_nonneg hb.le (sq_nonneg ‖y‖)]
        have h4 : R ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hR0.le h1 2
        have h5 : ‖y‖ ^ 2 ≤ 2 / (b ^ 2 * R ^ 2) * ((b * ‖y‖ ^ 2) ^ 2 / 2) := by
          rw [show 2 / (b ^ 2 * R ^ 2) * ((b * ‖y‖ ^ 2) ^ 2 / 2) = ‖y‖ ^ 2 * ‖y‖ ^ 2 / R ^ 2 by field_simp, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / (b ^ 2 * R ^ 2) by positivity)
        nlinarith [sq_nonneg η]
    have iT : Integrable (fun y : V => ‖y - (Metric.closedBall (0 : V) R).piecewise e 0 y‖ ^ 2) p.meas := by
      refine ((integrable_const (η ^ 2)).add (iG.const_mul (2 / (b ^ 2 * R ^ 2)))).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact ((measurable_id.sub (e.measurable.piecewise hB measurable_const)).norm.pow_const 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]; exact hpt y
    refine ⟨iT, ?_⟩
    calc _ ≤ ∫ y, (η ^ 2 + 2 / (b ^ 2 * R ^ 2) * Real.exp (b * ‖y‖ ^ 2)) ∂p.meas :=
          integral_mono iT ((integrable_const _).add (iG.const_mul _)) hpt
      _ = η ^ 2 + 2 / (b ^ 2 * R ^ 2) * ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂p.meas := by
          rw [integral_add (integrable_const _) (iG.const_mul _), integral_const_mul]; simp
      _ ≤ η ^ 2 + 2 / (b ^ 2 * R ^ 2) * K := by gcongr
      _ = η ^ 2 + 2 * K / (b ^ 2 * R ^ 2) := by ring
      _ < _ := by rw [hη]; nlinarith [sq_nonneg δ, pow_pos hδ 2]

/-- l. 5918–5919: the fourth moment of an average -/
theorem integral_average_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m₂ m₄ : ℝ} (hi : iIndepFun X P) (h4 : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ w, X i w ∂P = 0)
    (h2 : ∀ i, ∫ w, X i w ^ 2 ∂P = m₂) (hM : ∀ i, ∫ w, X i w ^ 4 ∂P = m₄) (N : ℕ) :
    ∫ w, ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i w) ^ 4 ∂P = (N * m₄ + 3 * N * (N - 1) * m₂ ^ 2) / N ^ 4 := by
  have key : ∀ n : ℕ, ∫ w, (∑ i ∈ Finset.range n, X i w) ^ 2 ∂P = n * m₂ ∧
      ∫ w, (∑ i ∈ Finset.range n, X i w) ^ 4 ∂P = n * m₄ + 3 * n * (n - 1) * m₂ ^ 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ih2, ih4⟩ := ih
      set S : Ω → ℝ := fun w => ∑ i ∈ Finset.range n, X i w with hS
      have hS4 : MemLp S 4 P := memLp_finsetSum _ fun i _ => h4 i
      have hind : IndepFun S (X n) P := by
        have := hi.indepFun_finsetSum_of_notMem₀ (fun i => (h4 i).aestronglyMeasurable.aemeasurable) (s := Finset.range n) (i := n) (by simp)
        convert this using 1
        funext w; simp [hS]
      have key : ∀ j k : ℕ, j ≤ 4 → k ≤ 4 → Integrable (fun w => S w ^ j * X n w ^ k) P ∧
          ∫ w, S w ^ j * X n w ^ k ∂P = (∫ w, S w ^ j ∂P) * ∫ w, X n w ^ k ∂P := fun j k hj hk => by
        have h8 : IndepFun (fun w => S w ^ j) (fun w => X n w ^ k) P :=
          hind.comp (φ := fun t : ℝ => t ^ j) (ψ := fun t : ℝ => t ^ k) (by fun_prop) (by fun_prop)
        exact ⟨h8.integrable_mul (integrable_pow_of_memLp_four hS4 hj) (integrable_pow_of_memLp_four (h4 n) hk),
          h8.integral_mul_eq_mul_integral (integrable_pow_of_memLp_four hS4 hj).1 (integrable_pow_of_memLp_four (h4 n) hk).1⟩
      have e1 : ∫ w, X n w ^ 1 ∂P = 0 := by simpa using h0 n
      have es : ∀ w, ∑ i ∈ Finset.range (n + 1), X i w = S w + X n w := fun w => Finset.sum_range_succ _ _
      simp only [es]
      constructor
      · have e : ∀ w, (S w + X n w) ^ 2 = S w ^ 2 + 2 * (S w ^ 1 * X n w ^ 1) + X n w ^ 2 := fun w => by ring
        have k1 := (key 1 1 (by norm_num) (by norm_num))
        have i1 := integrable_pow_of_memLp_four hS4 (by norm_num : 2 ≤ 4)
        have i2 := integrable_pow_of_memLp_four (h4 n) (by norm_num : 2 ≤ 4)
        simp only [e]
        have j1 : Integrable (fun w => S w ^ 2 + 2 * (S w ^ 1 * X n w ^ 1)) P := i1.add (k1.1.const_mul 2)
        rw [integral_add j1 i2, integral_add i1 (k1.1.const_mul 2), integral_const_mul, k1.2, e1, ih2, h2]
        push_cast; ring
      · have e : ∀ w, (S w + X n w) ^ 4 = S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1) + 6 * (S w ^ 2 * X n w ^ 2) +
            4 * (S w ^ 1 * X n w ^ 3) + X n w ^ 4 := fun w => by ring
        have k1 := (key 3 1 (by norm_num) (by norm_num))
        have k2 := (key 2 2 (by norm_num) (by norm_num))
        have k3 := (key 1 3 (by norm_num) (by norm_num))
        have i1 := integrable_pow_of_memLp_four hS4 le_rfl
        have i2 := integrable_pow_of_memLp_four (h4 n) le_rfl
        have e2 : ∫ w, S w ^ 1 ∂P = 0 := by
          simp only [pow_one, hS]
          rw [integral_finsetSum _ fun i _ => (h4 i).integrable (by norm_num)]
          exact Finset.sum_eq_zero fun i _ => h0 i
        simp only [e]
        have j1 : Integrable (fun w => S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1)) P := i1.add (k1.1.const_mul 4)
        have j2 : Integrable (fun w => S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1) + 6 * (S w ^ 2 * X n w ^ 2)) P :=
          j1.add (k2.1.const_mul 6)
        have j3 : Integrable (fun w => S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1) + 6 * (S w ^ 2 * X n w ^ 2) +
          4 * (S w ^ 1 * X n w ^ 3)) P := j2.add (k3.1.const_mul 4)
        rw [integral_add j3 i2, integral_add j2 (k3.1.const_mul 4), integral_add j1 (k2.1.const_mul 6), integral_add i1 (k1.1.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul, k1.2, k2.2, k3.2, e1, e2, ih2, ih4, h2, hM]
        push_cast; ring
  simp only [mul_pow]
  rw [integral_const_mul, (key N).2, inv_pow, inv_mul_eq_div]

end SGF
