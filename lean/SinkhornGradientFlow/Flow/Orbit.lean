module
public import SinkhornGradientFlow.Flow.ExpMoment
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-! # Orbits are relatively compact, and their limits are stationary

The last part of the proof of Theorem 2.1 of the manuscript (lines 3118–3199). Stationarity of the limits is proved by
an invariance argument: the divergence is constant along the flow starting at a limit, so its derivative at time zero
vanishes. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- averages with exponential weights stay in a closed convex set containing zero -/
theorem exp_average_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : Convex ℝ K) (hc : IsClosed K) (h0 : (0 : E) ∈ K) {B : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hB : ContinuousOn B (Icc 0 t)) (hBK : ∀ s ∈ Icc 0 t, B s ∈ K) :
    Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • B s ∈ K := by
  rcases ht.eq_or_lt with rfl | ht0
  · simpa using h0
  let w : ℝ → ℝ≥0 := fun s => (Real.exp s).toNNReal
  have hw : Measurable w := Real.measurable_exp.real_toNNReal
  have hws (s : ℝ) (x : E) : w s • x = Real.exp s • x := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos s).le]
  set μ := (volume.restrict (Ioc 0 t)).withDensity fun s => (w s : ℝ≥0∞) with hμ
  have hexp : IntegrableOn Real.exp (Ioc 0 t) :=
    (Real.continuous_exp.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self
  have hint : IntegrableOn (fun s => Real.exp s • B s) (Ioc 0 t) :=
    ((Real.continuous_exp.continuousOn.smul hB).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    have := hexp.2
    rw [hasFiniteIntegral_iff_eNorm] at this
    refine (lt_of_le_of_lt (lintegral_mono fun s => ?_) this).ne
    rw [Real.eNorm_eq_ofReal (Real.exp_pos s).le]
    exact le_rfl
  have hmass : μ.real univ = Real.exp t - 1 := by
    have h1 := integral_withDensity_eq_integral_smul (μ := volume.restrict (Ioc 0 t)) hw (fun _ => (1 : ℝ))
    rw [integral_const, smul_eq_mul, mul_one] at h1
    have h2 : ∀ s, w s • (1 : ℝ) = Real.exp s := fun s => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos s).le, smul_eq_mul, mul_one]
    simp only [h2] at h1
    rw [hμ, h1, ← intervalIntegral.integral_of_le ht, integral_exp, Real.exp_zero]
  have hm0 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht0.ne']
  have hne : NeZero μ := ⟨fun h => by rw [h] at hmass; simp at hmass; linarith⟩
  have hmem := hK.average_mem (μ := μ) hc (f := B) ?_ ?_
  · rw [average_eq, hmass, hμ, integral_withDensity_eq_integral_smul hw] at hmem
    simp only [hws] at hmem
    have h2 := hK.smul_mem_of_zero_mem h0 hmem (t := 1 - Real.exp (-t))
      ⟨by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)], by linarith [Real.exp_pos (-t)]⟩
    rw [smul_smul] at h2
    have e : (1 - Real.exp (-t)) * (Real.exp t - 1)⁻¹ = Real.exp (-t) := by
      rw [← div_eq_mul_inv, div_eq_iff hm0.ne', mul_sub, ← Real.exp_add]; simp
    rw [e] at h2
    rw [intervalIntegral.integral_of_le ht]
    exact h2
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hBK s ⟨hs.1.le, hs.2⟩
  · rw [hμ, integrable_withDensity_iff_integrable_smul hw]
    simp only [hws]
    exact hint

/-- (duhamel), for any differentiable curve -/
theorem sub_exp_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X F : ℝ → E} {t : ℝ}
    (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) (hX : ∀ s ∈ Icc 0 t, HasDerivWithinAt X (F s) (Ici 0) s) :
    X t - Real.exp (-t) • X 0 = Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • (X s + F s) := by
  have hXc : ContinuousOn X (Icc 0 t) := fun s hs => (hX s hs).continuousWithinAt.mono Icc_subset_Ici_self
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun s => Real.exp s • X s)
    (f' := fun s => Real.exp s • (X s + F s)) ht (Real.continuous_exp.continuousOn.smul hXc) (fun s hs => ?_) ?_
  · rw [h1, Real.exp_zero, one_smul, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · have := (Real.hasDerivAt_exp s).hasDerivWithinAt.smul
      ((hX s ⟨hs.1.le, hs.2.le⟩).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 hs.1.le)))
    rwa [← smul_add, add_comm] at this
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact Real.continuous_exp.continuousOn.smul (hXc.add hF)

/-- a differentiable curve whose Duhamel source lies in a closed convex set containing zero -/
theorem sub_exp_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : Convex ℝ K) (hc : IsClosed K) (h0 : (0 : E) ∈ K) {X F : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hF : ContinuousOn F (Icc 0 t)) (hX : ∀ s ∈ Icc 0 t, HasDerivWithinAt X (F s) (Ici 0) s)
    (hB : ∀ s ∈ Icc 0 t, X s + F s ∈ K) : X t - Real.exp (-t) • X 0 ∈ K := by
  rw [sub_exp_smul_eq ht hF hX]
  exact exp_average_mem hK hc h0 ht
    (ContinuousOn.add (fun s hs => (hX s hs).continuousWithinAt.mono Icc_subset_Ici_self) hF) hB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V} {ε : Coeff}

/-- the bound of (moment:integral) -/
def sourceBound (ε : Coeff) (p : PTwo V) (b : ℝ) : ℝ≥0∞ :=
  1 + (∫⁻ y, ENNReal.ofReal (Real.exp (4 * b * ‖y‖ ^ 2)) ∂p.meas +
    ENNReal.ofReal ((1 - 2 * (4 * b) * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2)))

/-- **(moment:integral)**: up to `e^{-t} X_0`, a characteristic curve has a Gaussian moment bounded uniformly in time;
the bound depends only on the coefficient and the target -/
theorem IsCharacteristicCurve.sub_exp_smul_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve (fun _ => ε) p X) {b : ℝ} (hb : 0 < b)
    (hb' : 4 * b < 1 / (2 * ε.1)) {t : ℝ} (ht : 0 ≤ t) :
    X t - Real.exp (-t) • X 0 ∈ expBall P b (sourceBound ε p b) := by
  have hF : ContinuousOn (fun s => drift ε p (X s)) (Icc 0 t) :=
    (hX.continuousOn_drift continuous_const).mono Icc_subset_Ici_self
  have hB : ∀ s ∈ Icc 0 t, X s + drift ε p (X s) ∈ expBall P b (sourceBound ε p b) := fun s _ =>
    mem_expBall.2 <| (lintegral_exp_sq_add_drift_le ε p (X s) hb hb').trans le_add_self
  have c1 := convex_expBall (P := P) (V := V) hb.le (sourceBound ε p b)
  have c2 := isClosed_expBall (P := P) (V := V) b (sourceBound ε p b)
  have c3 : (0 : Lp V 2 P) ∈ expBall P b (sourceBound ε p b) := zero_mem_expBall b le_self_add
  have c4 : ∀ s ∈ Icc 0 t, HasDerivWithinAt X (drift ε p (X s)) (Ici 0) s := fun s hs =>
    hX.hasDerivWithinAt continuous_const hs.1
  exact SGF.sub_exp_smul_mem (E := Lp V 2 P) (X := X) (F := fun s => drift ε p (X s)) c1 c2 c3 ht hF c4 hB

/-- admissible exponents exist -/
theorem exists_sourceBound_ne_top (ε : Coeff) (hp : HasGaussianMoment p.meas) :
    ∃ b > 0, 4 * b < 1 / (2 * ε.1) ∧ sourceBound ε p b ≠ ⊤ := by
  obtain ⟨a, ha, hi⟩ := hp
  have hε := ε.2
  have hb : 0 < min (a / 4) (1 / (16 * ε.1)) := by positivity
  refine ⟨min (a / 4) (1 / (16 * ε.1)), hb, ?_, ?_⟩
  · have h1 : min (a / 4) (1 / (16 * ε.1)) ≤ 1 / (16 * ε.1) := min_le_right _ _
    have h2 : 4 * (1 / (16 * ε.1)) = 1 / (2 * ε.1) / 2 := by field_simp; norm_num
    have h3 : 0 < 1 / (2 * ε.1) := by positivity
    linarith
  · have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p.meas ≠ ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 hi
    have h2 : 4 * min (a / 4) (1 / (16 * ε.1)) ≤ a := by linarith [min_le_left (a / 4) (1 / (16 * ε.1))]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩⟩
    refine ne_top_of_le_ne_top h1 (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- pointwise bound of the tail of a sum -/
theorem indicator_sq_add_le {x z : V} {c b R : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hb : 0 < b) (hR : 0 < R) :
    ({y : V | R ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (c • x + z) : ℝ) ≤
      4 * {y : V | R / 2 ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) x + 32 / (b ^ 2 * R ^ 2) * Real.exp (b * ‖z‖ ^ 2) := by
  have h1 : 0 ≤ ({y : V | R / 2 ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) x : ℝ) := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have h2 : 0 ≤ 32 / (b ^ 2 * R ^ 2) * Real.exp (b * ‖z‖ ^ 2) := by positivity
  by_cases hy : c • x + z ∈ {y : V | R ≤ ‖y‖}
  swap
  · rw [indicator_of_notMem hy]; linarith
  rw [indicator_of_mem hy]
  have hy' : R ≤ ‖c • x + z‖ := hy
  have hn : ‖c • x + z‖ ≤ ‖x‖ + ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hc]
    have := mul_le_mul_of_nonneg_right hc1 (norm_nonneg x)
    linarith
  rcases le_total ‖z‖ ‖x‖ with h | h
  · have hx : x ∈ {y : V | R / 2 ≤ ‖y‖} := by simp only [mem_ofPred_eq]; linarith
    rw [indicator_of_mem hx]
    have : ‖c • x + z‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by gcongr; linarith
    nlinarith
  · have hz : R / 2 ≤ ‖z‖ := by linarith
    have h3 : ‖c • x + z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by gcongr; linarith
    have h4 : (b * ‖z‖ ^ 2) ^ 2 / 2 ≤ Real.exp (b * ‖z‖ ^ 2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := b * ‖z‖ ^ 2) (by positivity)
      nlinarith [mul_nonneg hb.le (sq_nonneg ‖z‖)]
    have h5 : 4 * ‖z‖ ^ 2 ≤ 32 / (b ^ 2 * R ^ 2) * ((b * ‖z‖ ^ 2) ^ 2 / 2) := by
      have : 32 / (b ^ 2 * R ^ 2) * ((b * ‖z‖ ^ 2) ^ 2 / 2) = 16 * ‖z‖ ^ 4 / R ^ 2 := by field_simp; ring
      rw [this, le_div_iff₀ (by positivity)]
      have h6 : R ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖z‖)]
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 32 / (b ^ 2 * R ^ 2))
    nlinarith

/-- the squared norm outside a ball, in the form used by the compactness criterion -/
theorem setLIntegral_edist_eq (q : PTwo V) (R : ℝ≥0) :
    ∫⁻ y in {y | R ≤ nnDist (0 : V) y}, edist (0 : V) y ^ (2 : ℝ≥0∞).toReal ∂((q : ProbabilityMeasure V) : Measure V) =
      ∫⁻ y, ENNReal.ofReal ({y : V | (R : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) y) ∂q.meas := by
  have hs : MeasurableSet {y : V | (R : ℝ) ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  have e : {y : V | R ≤ nnDist (0 : V) y} = {y : V | (R : ℝ) ≤ ‖y‖} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [← NNReal.coe_le_coe, coe_nnDist, dist_zero_left]
  rw [e, ← lintegral_indicator hs]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ {y : V | (R : ℝ) ≤ ‖y‖}
  · rw [indicator_of_mem hy, indicator_of_mem hy, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, edist_zero_left]
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by simp, ENNReal.rpow_natCast]
    rfl
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]

end SGF
