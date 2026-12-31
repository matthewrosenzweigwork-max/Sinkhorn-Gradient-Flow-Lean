module
public import SinkhornGradientFlow.Cooling.TruncatedEntropy
public import SinkhornGradientFlow.Cooling.DistanceSplit
public import SinkhornGradientFlow.Cooling.Action
public import SinkhornGradientFlow.Flow.Average

/-! # The time average of the squared distance vanishes (l. 2366 and 10720–10733) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the truncation sets exhaust the space -/
theorem tendsto_truncation {ν : Measure V} [IsProbabilityMeasure ν] {f : V → ℝ} (hf : Measurable f)
    (hd : ν = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    Tendsto (fun n : ℕ => ν.real {x | ‖x‖ ≤ (n : ℝ) + 1 ∧ ((n : ℝ) + 1)⁻¹ ≤ f x ∧ f x ≤ (n : ℝ) + 1}) atTop (𝓝 1) := by
  set A : ℕ → Set V := fun n => {x | ‖x‖ ≤ (n : ℝ) + 1 ∧ ((n : ℝ) + 1)⁻¹ ≤ f x ∧ f x ≤ (n : ℝ) + 1} with hA
  have hmono : Monotone A := fun m n hmn x hx => by
    have h1 : (m : ℝ) + 1 ≤ n + 1 := by have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
                                        linarith
    exact ⟨hx.1.trans h1, (inv_anti₀ (by positivity) h1).trans hx.2.1, hx.2.2.trans h1⟩
  have h2 : ν (⋃ n, A n) = 1 := by
    refine (prob_compl_eq_zero_iff ?_).1 ?_
    · exact MeasurableSet.iUnion fun n => (measurableSet_le measurable_norm measurable_const).inter
        ((measurableSet_le measurable_const hf).inter (measurableSet_le hf measurable_const))
    have h3 : (⋃ n, A n)ᶜ ⊆ {x | ENNReal.ofReal (f x) = 0} := fun x hx => by
      by_contra h4
      have h5 : 0 < f x := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h4)
      obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ (max (f x)⁻¹ (f x)))
      refine hx (mem_iUnion.2 ⟨n, ?_, ?_, ?_⟩)
      · linarith [(le_max_left _ _).trans hn]
      · rw [inv_le_comm₀ (by positivity) h5]; linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hn]
      · linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hn]
    refine measure_mono_null h3 ?_
    rw [hd, withDensity_apply_eq_zero hf.ennreal_ofReal]
    refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
    exact hx.1 hx.2
  have h3 := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [h2] at h3
  exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h3

/-- the averages of a convergent function converge to its limit -/
theorem tendsto_average {g : ℝ → ℝ} (hg : ∀ T ≥ 0, IntervalIntegrable g volume 0 T) {l : ℝ} (hl : Tendsto g atTop (𝓝 l)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 l) := by
  have hint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable g volume a b := (hg a ha).symm.trans (hg b hb)
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hl (η / 2) (half_pos hη)
  set R := max S 0
  have hR : 0 ≤ R := le_max_right _ _
  set C := |∫ t in (0 : ℝ)..R, (g t - l)|
  refine ⟨max (R + 1) (2 * C / η + 1), fun T hT => ?_⟩
  have h1 : R + 1 ≤ T := (le_max_left _ _).trans hT
  have h2 : 2 * C / η + 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h3 : |∫ t in R..T, (g t - l)| ≤ η / 2 * |T - R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - l) fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    exact (hS t ((le_max_left _ _).trans ht.1.le)).le
  have h4 : 2 * C < η * T := by
    have : 2 * C / η < T := by linarith
    rw [div_lt_iff₀ hη] at this
    linarith
  have h5 : T⁻¹ * (∫ t in (0 : ℝ)..T, g t) - l = T⁻¹ * ∫ t in (0 : ℝ)..T, (g t - l) := by
    rw [intervalIntegral.integral_sub (hg T hT0.le) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  rw [Real.dist_eq, h5, abs_mul, abs_inv, abs_of_pos hT0, inv_mul_lt_iff₀ hT0,
    ← intervalIntegral.integral_add_adjacent_intervals ((hint le_rfl hR).sub intervalIntegrable_const) ((hint hR hT0.le).sub intervalIntegrable_const)]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ T - R)] at h3
  nlinarith

/-- **l. 2366 and 10720–10733**: the time average of the squared distance vanishes for an initial density -/
theorem average_distance {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0))
    (hlim : Tendsto (fun t => (e t).1) atTop (𝓝 0)) {q : ℝ → PTwo V} (hq : IsFlow e p q) (hd : (q 0).meas ≪ volume) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, dist (q t) p ^ 2) atTop (𝓝 0) := by
  have hq' := hq
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq'
  have hqc : ContinuousOn q (Ici 0) := (continuous_lawOf.comp_continuousOn hX.continuousOn).congr hqX
  obtain ⟨C, -, hC⟩ := corrected_action hp e he hq
  obtain ⟨hv, hv2, hv3, hv4⟩ := hC C le_rfl
  obtain ⟨l, hl, -⟩ := hv4 hlim
  set v2 : ℝ → ℝ := fun t => ∫ x, ‖velocity (e t) (q t) p x‖ ^ 2 ∂(q t).meas with hv2'
  have hv0 (t : ℝ) : 0 ≤ v2 t := integral_nonneg fun _ => sq_nonneg _
  set d : ℝ := (Module.finrank ℝ V : ℝ) with hdd
  set M4 := ∫ y, ‖y‖ ^ 4 ∂p.meas with hM4
  have hl2 : Tendsto (fun t => dist (q t) p ^ 2) atTop (𝓝 (2 * l)) := by
    refine (hl.const_mul 2).congr fun t => ?_
    ring
  have hdi (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable (fun t => dist (q t) p ^ 2) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact ((continuous_id.dist continuous_const : Continuous fun r : PTwo V => dist r p).comp_continuousOn
      (hqc.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))).pow 2
  have hei (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable (fun t => (e t).1) volume 0 T := by
    refine AntitoneOn.intervalIntegrable (he.mono ?_)
    rw [uIcc_of_le hT]
    exact fun t ht => ht.1
  have hvi (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable v2 volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (hv2.mono_set fun t ht => ht.1)
  have hvT (T : ℝ) (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, v2 t ≤ corrected C e p q 0 := by
    refine le_trans ?_ hv3
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hv2 (ae_of_all _ hv0) (Eventually.of_forall fun t ht => ht.1.le)
  have a1 := tendsto_average hdi hl2
  have a2 := tendsto_average hei hlim
  -- a density
  set f : V → ℝ := fun x => ((q 0).meas.rnDeriv volume x).toReal with hf
  have hfm : Measurable f := ((q 0).meas.measurable_rnDeriv volume).ennreal_toReal
  have hf0 (x : V) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hd' : (q 0).meas = volume.withDensity fun x => ENNReal.ofReal (f x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hd]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (q 0).meas volume] with x hx
    rw [hf, ENNReal.ofReal_toReal hx.ne]
  obtain ⟨Φ, -, -, -, hΦ⟩ := truncated_entropy hp e he hq hfm hf0 hd'
  -- the bound for one truncation
  have key (R : ℝ) (hR : 1 / 2 ≤ (q 0).meas.real {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R}) :
      2 * l ≤ √(1 - (q 0).meas.real {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R}) * √M4 := by
    obtain ⟨-, h2, B, -, h3⟩ := hΦ R hR
    set u := (q 0).meas.real {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R} with hu
    set D : ℝ → ℝ := fun t => ∫ x, divergence (velocity (e t) (q t) p) x ∂((ENNReal.ofReal u)⁻¹ • (q 0).meas.restrict {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R}).map (Φ t) with hD
    set K := (e 0).1 * (B - -∫ x, Real.log ((((ENNReal.ofReal u)⁻¹ • (q 0).meas.restrict {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R}).map (Φ 0)).rnDeriv volume x).toReal
      ∂((ENNReal.ofReal u)⁻¹ • (q 0).meas.restrict {x | ‖x‖ ≤ R ∧ R⁻¹ ≤ f x ∧ f x ≤ R}).map (Φ 0)) with hK
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hR
    have h4 (t : ℝ) (ht : 0 ≤ t) : dist (q t) p ^ 2 ≤ 2 * v2 t + 2 * d * (e t).1 + (√(1 - u) * √M4 + u * ((e t).1 * D t)) := by
      have h5 := distance_split (e t) (q t) hp
      have h6 : (e t).1 * ∫ x, divergence (velocity (e t) (q t) p) x ∂(q t).meas - u * (e t).1 * D t ≤ √(1 - u) * √M4 := h2 t ht
      rw [← mul_assoc]
      linarith
    have h5 (T : ℝ) (hT : 0 < T) : T⁻¹ * ∫ t in (0 : ℝ)..T, dist (q t) p ^ 2 ≤
        T⁻¹ * (2 * corrected C e p q 0 + u * K) + 2 * d * (T⁻¹ * ∫ t in (0 : ℝ)..T, (e t).1) + √(1 - u) * √M4 := by
      obtain ⟨i1, i2⟩ : IntervalIntegrable (fun t => (e t).1 * D t) volume 0 T ∧ (∫ t in (0 : ℝ)..T, (e t).1 * D t) ≤ K := h3 T hT.le
      have j1 := (hvi T hT.le).const_mul 2
      have j2 := (hei T hT.le).const_mul (2 * d)
      have j3 : IntervalIntegrable (fun _ : ℝ => √(1 - u) * √M4) volume 0 T := intervalIntegrable_const
      have j4 := i1.const_mul u
      have h6 := intervalIntegral.integral_mono_on hT.le (hdi T hT.le) ((j1.add j2).add (j3.add j4)) fun t ht => h4 t ht.1
      have h10 : ∫ _ in (0 : ℝ)..T, √(1 - u) * √M4 = T * (√(1 - u) * √M4) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [intervalIntegral.integral_add (j1.add j2) (j3.add j4), intervalIntegral.integral_add j1 j2, intervalIntegral.integral_add j3 j4, h10,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h6
      have h7 := hvT T hT.le
      have h8 := mul_le_mul_of_nonneg_left i2 hu0.le
      have h9 : ∫ t in (0 : ℝ)..T, dist (q t) p ^ 2 ≤ (2 * corrected C e p q 0 + u * K) + 2 * d * (∫ t in (0 : ℝ)..T, (e t).1) + T * (√(1 - u) * √M4) := by
        linarith
      refine (mul_le_mul_of_nonneg_left h9 (inv_pos.2 hT).le).trans (le_of_eq ?_)
      field_simp
    have h6 : Tendsto (fun T : ℝ => T⁻¹ * (2 * corrected C e p q 0 + u * K) + 2 * d * (T⁻¹ * ∫ t in (0 : ℝ)..T, (e t).1) + √(1 - u) * √M4) atTop
        (𝓝 (0 * (2 * corrected C e p q 0 + u * K) + 2 * d * 0 + √(1 - u) * √M4)) :=
      ((tendsto_inv_atTop_zero.mul_const _).add (a2.const_mul _)).add_const _
    have h7 := le_of_tendsto_of_tendsto a1 h6 ((eventually_gt_atTop 0).mono h5)
    simpa using h7
  -- the truncations exhaust
  have b1 := tendsto_truncation (ν := (q 0).meas) hfm hd'
  have b2 := (((b1.const_sub 1).sqrt).mul_const (√M4))
  have b3 : 2 * l ≤ √(1 - 1) * √M4 :=
    ge_of_tendsto b2 ((b1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun n hn => key _ hn.le)
  have b4 : 0 ≤ 2 * l := ge_of_tendsto' hl2 fun t => sq_nonneg _
  have b5 : 2 * l = 0 := le_antisymm (by simpa using b3) b4
  rw [b5] at a1
  exact a1

end SGF.CoolText
