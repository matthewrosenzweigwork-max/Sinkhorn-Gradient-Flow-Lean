module
public import SinkhornGradientFlow.Flow.TimeIntegralFunctional
public import SinkhornGradientFlow.Flow.StationaryDensity
public import SinkhornGradientFlow.Flow.MeanMotion
public import SinkhornGradientFlow.Flow.Tracking
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # N113 (entropy-escape), l. 4943, with its steps, l. 4947–4963 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {γ p : PTwo (E d)} {q : ℝ → PTwo (E d)} {m : ℝ} {b : E d} {S : Matrix (Fin d) (Fin d) ℝ}

/-- along a flow every continuous function of the law is bounded -/
theorem IsFlow.exists_abs_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {q : ℝ → PTwo V} (hp : HasGaussianMoment p.meas)
    (hq : IsFlow (fun _ => ε) p q) {F : PTwo V → ℝ} (hF : Continuous F) : ∃ C : ℝ, ∀ t ≥ 0, |F (q t)| ≤ C := by
  obtain ⟨C, hC⟩ := (hq.isCompact_closure hp).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun t ht => hC _ (subset_closure (mem_image_of_mem q ht))⟩

/-- l. 4941–4958: if `KL(q_0|γ) < ∞` and `W_2(q_t,p)` does not tend to zero, then `KL(q_T|γ) → ∞` -/
theorem IsFlow.tendsto_klDiv_atTop (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (hq : IsFlow (fun _ => ε) p q) (hKL : klDiv (q 0).meas γ.meas ≠ ⊤)
    (hne : ¬ Tendsto q atTop (𝓝 p)) :
    (∀ T ≥ 0, klDiv (q T).meas γ.meas ≠ ⊤) ∧ Tendsto (fun T => (klDiv (q T).meas γ.meas).toReal) atTop atTop := by
  have hp' := hp.hasGaussianMoment hm
  have hfin : ∀ T ≥ 0, klDiv (q T).meas γ.meas ≠ ⊤ := fun T hT => by
    obtain ⟨Φ, hΦ0, hΦ, -⟩ := (characteristic_flow.{0} continuous_const hp' hq).2
    exact (entropy_flow continuous_const hp' hq hS hγ hKL hΦ0 hΦ hT).2.2.1
  refine ⟨hfin, ?_⟩
  by_contra hcon
  rw [tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hcon
  have hfr : ∃ᶠ T in atTop, (klDiv (q T).meas γ.meas).toReal < C := by
    refine hC.mono fun T hT => ?_
    simpa using hT
  obtain ⟨τ, hτ, hτC⟩ := exists_seq_forall_of_frequently hfr
  have hτ0 : ∀ᶠ n in atTop, q (τ n) ∈ closure (q '' Ici 0) := by
    filter_upwards [hτ.eventually_ge_atTop 0] with n hn using subset_closure (mem_image_of_mem q hn)
  obtain ⟨s, -, k, hk, hs⟩ := (hq.isCompact_closure hp').tendsto_subseq' (x := fun n => q (τ n)) hτ0.frequently
  refine hne (hq.tendsto_of_limit_absolutelyContinuous hm hp (hτ.comp hk.tendsto_atTop) hs ?_)
  have hc : Continuous fun q : PTwo (E d) => (q : ProbabilityMeasure (E d)) :=
    WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := E d)
  have hw : Tendsto (fun n => ((q (τ (k n)) : ProbabilityMeasure (E d)), (γ : ProbabilityMeasure (E d)))) atTop
      (𝓝 ((s : ProbabilityMeasure (E d)), (γ : ProbabilityMeasure (E d)))) :=
    ((hc.tendsto s).comp hs).prodMk_nhds tendsto_const_nhds
  have hs1 : klDiv s.meas γ.meas ≠ ⊤ := by
    intro htop
    have h1 := lowerSemicontinuous_klDiv_probabilityMeasure ((s : ProbabilityMeasure (E d)), (γ : ProbabilityMeasure (E d)))
      (ENNReal.ofReal C) (by change ENNReal.ofReal C < klDiv s.meas γ.meas; rw [htop]; exact ENNReal.ofReal_lt_top)
    obtain ⟨n, hn, hn0⟩ := ((hw.eventually h1).and ((hτ.comp hk.tendsto_atTop).eventually_ge_atTop 0)).exists
    have h2 : ENNReal.ofReal C < klDiv (q (τ (k n))).meas γ.meas := hn
    exact absurd (hτC (k n)) (not_lt.2 ((ENNReal.ofReal_le_iff_le_toReal (hfin _ hn0)).1 h2.le))
  exact (klDiv_ne_top_iff.1 hs1).1.trans (gaussian_absolutelyContinuous hS hγ)

/-- the payoff is continuous in `W₂` ((Acont)) -/
theorem continuous_payoff_left {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (p : PTwo V) :
    (Continuous fun q => payoff ε q p) ∧ Continuous fun q : PTwo V => payoff ε q q := by
  have h1 : Continuous fun q => payoff ε q p :=
    (LipschitzWith.of_dist_le_mul (K := (√(∫ y, ‖y‖ ^ 2 ∂p.meas)).toNNReal) fun q q' => by
      rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]; exact abs_payoff_sub_le ε p q q').continuous
  refine ⟨h1, ?_⟩
  have h2 : (fun q : PTwo V => payoff ε q q) = fun q => 2 * (sinkhornDiv ε q p - payoff ε p p / 2 + payoff ε q p) := by
    funext q; rw [sinkhornDiv_eq_payoff]; ring
  rw [h2]
  exact continuous_const.mul (((continuous_sinkhornDiv ε p).sub continuous_const).add h1)

/-- `∫ log γ dq` is bounded by the second moment of `q`; hence `H(q_T) → ∞` if and only if `KL(q_T|γ) → ∞`, l. 4947 -/
theorem abs_integral_gaussLog_le (b : E d) (S : Matrix (Fin d) (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ q : PTwo (E d), |∫ x, gaussLog b S x ∂q.meas| ≤ C * (1 + ∫ x, ‖x‖ ^ 2 ∂q.meas) := by
  set T := LinearMap.toContinuousLinearMap (S⁻¹.toEuclideanLin) with hT
  set c := Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) with hc
  have h1 (x : E d) : |gaussLog b S x| ≤ (|c| + ‖T‖ * ‖b‖ ^ 2) + ‖T‖ * ‖x‖ ^ 2 := by
    have a1 : |⟪x - b, T (x - b)⟫| ≤ ‖T‖ * ‖x - b‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (T.le_opNorm (x - b)) (norm_nonneg (x - b))
      refine this.trans_eq (by ring)
    have a2 : ‖x - b‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖b‖ ^ 2) := by
      have := norm_sub_le x b
      nlinarith [norm_nonneg (x - b), sq_nonneg (‖x‖ - ‖b‖)]
    have a3 := mul_le_mul_of_nonneg_left a2 (norm_nonneg T)
    have a4 : gaussLog b S x = c - ⟪x - b, T (x - b)⟫ / 2 := rfl
    rw [a4]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two]
    linarith
  refine ⟨|c| + ‖T‖ * ‖b‖ ^ 2 + ‖T‖, by positivity, fun q => ?_⟩
  have i2 : Integrable (fun x : E d => ‖x‖ ^ 2) q.meas := q.memLp_id.integrable_norm_pow (by norm_num)
  refine (abs_integral_le_integral_abs).trans ((integral_mono (integrable_gaussLog b S q).abs
    ((integrable_const _).add (i2.const_mul _)) h1).trans ?_)
  rw [integral_add' (integrable_const _) (i2.const_mul _), integral_const_mul]
  have h0 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂q.meas := integral_nonneg fun x => sq_nonneg _
  simp only [integral_const, probReal_univ, one_smul]
  have h2 : 0 ≤ (|c| + ‖T‖ * ‖b‖ ^ 2) * ∫ x, ‖x‖ ^ 2 ∂q.meas := by positivity
  nlinarith [norm_nonneg T]

/-- l. 4959–4963: the mean of a flow with a centred target, and the difference between the second moment and the variance -/
theorem IsFlow.integral_sq_sub_totalVar {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) (hc : ∫ y, y ∂p.meas = 0) :
    (∀ t ≥ 0, HasDerivWithinAt (fun t => ∫ x, x ∂(q t).meas) (-∫ x, x ∂(q t).meas) (Ici 0) t) ∧
    ∀ T ≥ 0, IntervalIntegrable (fun t => ∫ x, ‖x‖ ^ 2 ∂(q t).meas) volume 0 T ∧ IntervalIntegrable (fun t => totalVar (q t)) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, (∫ x, ‖x‖ ^ 2 ∂(q t).meas - totalVar (q t)) = 2⁻¹ * (1 - Real.exp (-(2 * T))) * ‖∫ x, x ∂(q 0).meas‖ ^ 2 := by
  refine ⟨fun t ht => by simpa [hc] using hq.hasDerivWithinAt_mean continuous_const ht, fun T hT => ?_⟩
  have i1 := hq.intervalIntegrable_sq hT
  have i2 : IntervalIntegrable (fun t => totalVar (q t)) volume 0 T :=
    ((continuous_totalVar.comp_continuousOn hq.continuousOn).mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
  refine ⟨i1, i2, ?_⟩
  rw [intervalIntegral.integral_sub i1 i2]
  rcases hT.eq_or_lt with rfl | hT'
  · simp
  have h := (hq.average_integral_norm_sub_sq_eq continuous_const hT').2
  simp only [hc, sub_zero] at h
  have hT0 := hT'.ne'
  field_simp at h
  rw [mul_comm T 2] at h
  linarith

/-- **(entropy-escape), l. 4943**, with `KL(q_T|γ) → ∞` (l. 4948) -/
theorem IsFlow.entropy_escape (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hc : ∫ y, y ∂p.meas = 0) (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (hq : IsFlow (fun _ => ε) p q) (hKL : klDiv (q 0).meas γ.meas ≠ ⊤)
    (hne : ¬ Tendsto q atTop (𝓝 p)) :
    (∀ T ≥ 0, (q T).meas ≪ volume ∧ Integrable (logDensity (q T).meas) (q T).meas) ∧
    Tendsto (fun T => (klDiv (q T).meas γ.meas).toReal) atTop atTop ∧
    Tendsto (fun T => negEntropy (q T).meas) atTop atTop ∧
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, (totalVar (q t) - totalVar p)) atTop atTop := by
  have hp' := hp.hasGaussianMoment hm
  obtain ⟨h1, h2⟩ := hq.tendsto_klDiv_atTop hm hp hS hγ hKL hne
  have h3 : ∀ T ≥ 0, (q T).meas ≪ volume ∧ Integrable (logDensity (q T).meas) (q T).meas :=
    fun T hT => (klDiv_gaussian_ne_top_iff hS hγ).1 (h1 T hT)
  obtain ⟨C, hC0, hC⟩ := abs_integral_gaussLog_le b S
  obtain ⟨M, hM⟩ := hq.exists_abs_le hp' continuous_integral_norm_sq
  have h4 : Tendsto (fun T => negEntropy (q T).meas) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(C * (1 + M))) h2)
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [toReal_klDiv_gaussian hS hγ (h3 T hT).1 (h3 T hT).2]
    have a1 := (abs_le.1 (hC (q T))).1
    have a2 := mul_le_mul_of_nonneg_left (add_le_add_right ((le_abs_self _).trans (hM T hT)) 1) hC0
    linarith
  refine ⟨h3, h2, h4, ?_⟩
  obtain ⟨A, hA⟩ := hq.exists_abs_le hp' (((continuous_payoff_left ε p).1).add ((continuous_payoff_left ε p).2.div_const 2))
  have hv : ∫ y, ‖y‖ ^ 2 ∂p.meas = totalVar p := by rw [totalVar_eq, hc]; simp
  have hε := ε.2
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(ε.1 * negEntropy (q 0).meas) - 2 * A -
    2⁻¹ * ‖∫ x, x ∂(q 0).meas‖ ^ 2) (h4.const_mul_atTop hε))
  filter_upwards [eventually_ge_atTop 0] with T hT
  have k1 := hq.entropy_second_moments hp' hS hγ hKL hT
  obtain ⟨i1, i2, k2⟩ := (hq.integral_sq_sub_totalVar hc).2 T hT
  have i3 : IntervalIntegrable (fun _ : ℝ => totalVar p) volume 0 T := intervalIntegrable_const
  rw [hv, intervalIntegral.integral_sub i1 i3] at k1
  rw [intervalIntegral.integral_sub i1 i2] at k2
  rw [intervalIntegral.integral_sub i2 i3]
  have hA' : ∀ t ≥ 0, |payoff ε (q t) p + payoff ε (q t) (q t) / 2| ≤ A := hA
  have k3 := abs_le.1 (hA' T hT)
  have k4 := abs_le.1 (hA' 0 le_rfl)
  have k5 : 2⁻¹ * (1 - Real.exp (-(2 * T))) * ‖∫ x, x ∂(q 0).meas‖ ^ 2 ≤ 2⁻¹ * ‖∫ x, x ∂(q 0).meas‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [Real.exp_pos (-(2 * T))]
  linarith [k3.1, k3.2, k4.1, k4.2]

end SGF
