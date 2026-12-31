module
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Empirical.ConditionalGrowth
import SinkhornGradientFlow.Empirical.ConditionalCovariance
import SinkhornGradientFlow.Plans.ConditionalMeanSpec
import SinkhornGradientFlow.Flow.Continuity
import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Flow.Energy
import SinkhornGradientFlow.Flow.MeanDivergence
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Flow.Realize

/-! # Growth of the velocity on laws with a common Gaussian moment

Manuscript, Section 7.2, lines 8915–8932: (ng:growth), and its consequences: continuity of the squared speed and of the
mean divergence, and compactness of `𝒲_ε(p)`. The constants depend only on the space, `ε` and the moment bound. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {a : ℝ} {M : ℝ≥0}

theorem hasGaussianMoment_of_mem_gaussianSet (ha : 0 < a) {q : PTwo V} (hq : q ∈ gaussianSet V a M) :
    HasGaussianMoment q.meas :=
  ⟨a, ha, (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (ne_top_of_le_ne_top ENNReal.coe_ne_top hq)⟩

/-- (rowgrowth), l. 8916, for all laws of the class at once -/
theorem exists_row_moment (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ gaussianSet V a M, ∀ ν ∈ gaussianSet V a M, ∀ f g, IsDualPair ε q ν f g → ∀ x,
      Integrable (fun y => ‖y‖ ^ j) (rowLaw ε ν g x) ∧ ∫ y, ‖y‖ ^ j ∂(rowLaw ε ν g x) ≤ C * (1 + ‖x‖ ^ j) := by
  have hc := isCompact_gaussianSet (V := V) ha (M := (M : ℝ≥0∞)) ENNReal.coe_ne_top
  have ht : IsTightMeasureSet ((fun q : PTwo V => q.meas) '' gaussianSet V a M) := by
    refine (WassersteinSpace.isTightMeasureSet_of_isCompact_closure (p := 2) (S := gaussianSet V a M)
      (by rwa [hc.isClosed.closure_eq])).subset ?_
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  obtain ⟨C, hC⟩ := exists_rowLaw_moment_le ht ha (M := (M : ℝ≥0∞)) ENNReal.coe_ne_top (e₀ := ε.1) (e₁ := ε.1) ε.2 j
  refine ⟨max C 0, le_max_right _ _, fun q hq ν hν f g h x => ?_⟩
  obtain ⟨h1, h2⟩ := (hC ε ⟨le_rfl, le_rfl⟩ q hq).1 ν hν f g h x
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

/-- **(ng:growth)**, l. 8917, for each conditional mean -/
theorem exists_condMean_growth (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ gaussianSet V a M, ∀ ν ∈ gaussianSet V a M, ∀ x,
      ‖condMean ε q ν x‖ ≤ C * (1 + ‖x‖) ∧ ‖fderiv ℝ (condMean ε q ν) x‖ ≤ C * (1 + ‖x‖ ^ 2) := by
  have hε := ε.2
  obtain ⟨C1, h1, H1⟩ := exists_row_moment V ε ha M 1
  obtain ⟨C2, h2, H2⟩ := exists_row_moment V ε ha M 2
  refine ⟨max C1 (2 * C2 / ε.1), le_max_of_le_left h1, fun q hq ν hν x => ?_⟩
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have hν' := hasGaussianMoment_of_mem_gaussianSet ha hν
  obtain ⟨-, b1⟩ := H1 q hq ν hν f g h x
  obtain ⟨i2, b2⟩ := H2 q hq ν hν f g h x
  haveI := h.isProbabilityMeasure_rowLaw (.inl hν') x
  constructor
  · rw [h.condMean_eq]
    simp only [pow_one] at b1
    exact (norm_integral_le_integral_norm _).trans (b1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · set S := ∫ y, ‖y‖ ^ 2 ∂(rowLaw ε ν g x) with hS
    have hB : ‖condMean ε q ν x‖ ^ 2 ≤ S := by
      have h3 := h.divergence_condMean (.inl hν') x
      have h4 := h.divergence_condMean_nonneg (.inl hν') x
      nlinarith
    have hS0 : 0 ≤ S := integral_nonneg fun _ => by positivity
    have key : ‖fderiv ℝ (condMean ε q ν) x‖ ≤ 2 * S / ε.1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      set w := fderiv ℝ (condMean ε q ν) x v with hw
      rcases eq_or_ne w 0 with h0 | h0
      · rw [h0, norm_zero]; positivity
      have h5 := (h.inner_fderiv_condMean_eq_covariance (.inl hν') x v w).1
      rw [← hw, real_inner_self_eq_norm_sq] at h5
      have h6 : |∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(rowLaw ε ν g x)| ≤ S * (‖v‖ * ‖w‖) := by
        rw [hS, ← integral_mul_const]
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (i2.mul_const _) (ae_of_all _ fun y => ?_))
        change |⟪y, v⟫ * ⟪y, w⟫| ≤ ‖y‖ ^ 2 * (‖v‖ * ‖w‖)
        rw [abs_mul]
        calc _ ≤ (‖y‖ * ‖v‖) * (‖y‖ * ‖w‖) := by gcongr <;> exact abs_real_inner_le_norm _ _
          _ = _ := by ring
      have h7 : |⟪condMean ε q ν x, v⟫ * ⟪condMean ε q ν x, w⟫| ≤ S * (‖v‖ * ‖w‖) := by
        rw [abs_mul]
        calc _ ≤ (‖condMean ε q ν x‖ * ‖v‖) * (‖condMean ε q ν x‖ * ‖w‖) := by
              gcongr <;> exact abs_real_inner_le_norm _ _
          _ = ‖condMean ε q ν x‖ ^ 2 * (‖v‖ * ‖w‖) := by ring
          _ ≤ _ := by gcongr
      have h8 : ε.1 * ‖w‖ ^ 2 ≤ 2 * S * ‖v‖ * ‖w‖ := by
        linarith [le_abs_self (∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂(rowLaw ε ν g x)),
          neg_abs_le (⟪condMean ε q ν x, v⟫ * ⟪condMean ε q ν x, w⟫)]
      have h9 : 0 < ‖w‖ := norm_pos_iff.2 h0
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
    refine key.trans ?_
    calc 2 * S / ε.1 ≤ 2 * (C2 * (1 + ‖x‖ ^ 2)) / ε.1 := by gcongr
      _ = 2 * C2 / ε.1 * (1 + ‖x‖ ^ 2) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **(ng:growth)**, l. 8917 -/
theorem velocity_growth (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ gaussianSet V a M, ∀ p ∈ gaussianSet V a M, ∀ x,
      ‖velocity ε q p x‖ ≤ C * (1 + ‖x‖) ∧
      ‖fderiv ℝ (velocity ε q p) x‖ + ‖fderiv ℝ (condMean ε q q) x‖ ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨C, hC, H⟩ := exists_condMean_growth V ε ha M
  refine ⟨3 * C, by positivity, fun q hq p hp x => ?_⟩
  obtain ⟨a1, a2⟩ := H q hq p hp x
  obtain ⟨b1, b2⟩ := H q hq q hq x
  have e : velocity ε q p = condMean ε q p - condMean ε q q := rfl
  have d1 := (analyticOnNhd_condMean ε (.inl (hasGaussianMoment_of_mem_gaussianSet ha hp)) (q := q) x (mem_univ x)).differentiableAt
  have d2 := (analyticOnNhd_condMean ε (.inr rfl) (q := q) (ν := q) x (mem_univ x)).differentiableAt
  constructor
  · have := norm_sub_le (condMean ε q p x) (condMean ε q q x)
    change ‖condMean ε q p x - condMean ε q q x‖ ≤ _
    nlinarith [norm_nonneg x]
  · rw [e, fderiv_sub d1 d2]
    have := norm_sub_le (fderiv ℝ (condMean ε q p) x) (fderiv ℝ (condMean ε q q) x)
    nlinarith [norm_nonneg x]

/-- l. 8922: `q ↦ ∫ |V_{q,p}|² dq` is continuous -/
theorem continuous_integral_norm_velocity_sq (ε : Coeff) (p : PTwo V) :
    Continuous fun q : PTwo V => ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas := by
  suffices h : Continuous fun q : PTwo V => √(∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas) from
    (h.pow 2).congr fun q => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  choose π hπ X X' _ _ _ hX hX' hd using fun q : PTwo V => exists_isCoupling_norm_eq_dist q₀ q
  have dX : Tendsto (fun q => ‖X q - X' q‖) (𝓝 q₀) (𝓝 0) := by
    simp only [hd]
    simpa using (tendsto_const_nhds (x := q₀)).dist (tendsto_id (x := 𝓝 q₀))
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_condMean_sub (l₁ := π) (l₂ := fun _ => p.meas) (Y := fun _ => idLp p) (Y' := fun _ => idLp p)
      (tendsto_const_nhds (x := ε) (f := 𝓝 q₀)) hX (fun _ => lawOf_idLp p) dX (by simp))
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_condMean_sub (l₁ := π) (l₂ := π) (tendsto_const_nhds (x := ε) (f := 𝓝 q₀)) hX hX dX dX)
  have h3 := h1.add h2
  simp only [ENNReal.toReal_zero, add_zero] at h3
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h3
  have n1 : √(∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas) = ‖drift ε p (X' q)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (drift ε p (X' q))), norm_drift_sq, hX']
  have n2 : √(∫ x, ‖velocity ε q₀ p x‖ ^ 2 ∂q₀.meas) = ‖drift ε p (X q)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (drift ε p (X q))), norm_drift_sq, hX]
  have m1 : ‖condMeanLp ε p (X q) - condMeanLp ε p (X' q)‖ = (eLpNorm (fun w => condMean ε q₀ p (X q w) -
      condMean ε (lawOf (X' q)) (lawOf (idLp p)) (X' q w)) 2 (π q)).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (condMeanLp ε p (X q)) (condMeanLp ε p (X' q)), coeFn_condMeanLp ε p (X q),
      coeFn_condMeanLp ε p (X' q)] with w a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3, hX, lawOf_idLp]
  have m2 : ‖condMeanLp ε (lawOf (X q)) (X q) - condMeanLp ε (lawOf (X' q)) (X' q)‖ = (eLpNorm (fun w =>
      condMean ε q₀ q₀ (X q w) - condMean ε (lawOf (X' q)) (lawOf (X' q)) (X' q w)) 2 (π q)).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (condMeanLp ε (lawOf (X q)) (X q)) (condMeanLp ε (lawOf (X' q)) (X' q)),
      coeFn_condMeanLp ε (lawOf (X q)) (X q), coeFn_condMeanLp ε (lawOf (X' q)) (X' q)] with w a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3, hX]
  change dist (√(∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas)) (√(∫ x, ‖velocity ε q₀ p x‖ ^ 2 ∂q₀.meas)) ≤ _
  rw [n1, n2, dist_comm, Real.dist_eq, Function.comp_apply, Function.comp_apply, ← m1, ← m2]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [drift, drift, sub_sub_sub_comm]
  exact norm_sub_le _ _

/-- l. 8925: the zero set is the set of stationary laws -/
theorem integral_norm_velocity_sq_eq_zero_iff (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (q : PTwo V) :
    ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas = 0 ↔ IsStationary ε q p := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ => by positivity) ((memLp_velocity ε q p).integrable_norm_pow two_ne_zero),
    isStationary_iff ε hp]
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  simp

/-- l. 8926: compactness of `𝒲_ε(p)` -/
theorem isCompact_stationaryAbove {ε : Coeff} {p : PTwo V} (hp : HasGaussianMoment p.meas) (ha : 0 < a)
    (h : ∀ s, IsStationary ε s p → s ∈ gaussianSet V a M) : IsCompact (stationaryAbove ε p) := by
  have e : stationaryAbove ε p = {s | ∫ x, ‖velocity ε s p x‖ ^ 2 ∂s.meas = 0} ∩
      {s | ∫ x, divergence (velocity ε s p) x ∂s.meas ≤ 0} := by
    ext s
    simp only [stationaryAbove, mem_setOf_eq, mem_inter_iff, integral_norm_velocity_sq_eq_zero_iff ε hp]
    refine and_congr_right fun hs => ?_
    have h1 := hs.integral_divergence_eq hp
    have hε := ε.2
    constructor <;> intro h2 <;> nlinarith
  refine (isCompact_gaussianSet (V := V) ha (M := (M : ℝ≥0∞)) ENNReal.coe_ne_top).of_isClosed_subset ?_ fun s hs => h s hs.1
  rw [e]
  exact (isClosed_eq (continuous_integral_norm_velocity_sq ε p) continuous_const).inter
    (isClosed_le (continuous_integral_divergence ε hp) continuous_const)

end SGF
