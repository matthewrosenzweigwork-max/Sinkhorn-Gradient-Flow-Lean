module
public import SinkhornGradientFlow.Strict.UnboundedSupport
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Steps of the proof of Corollary 5.3, l. 6007–6011, 6028–6032 and 6037–6048 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section entropy
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem mul_log_div_le_setIntegral_klFun (h : μ ≪ ν) (hi : Integrable (llr μ ν) μ) {A : Set Ω} :
    μ.real A * Real.log (μ.real A / ν.real A) + ν.real A - μ.real A ≤ ∫ x in A, klFun (μ.rnDeriv ν x).toReal ∂ν := by
  rcases eq_or_ne (ν A) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, measureReal_def, measureReal_def, h0, h h0]; simp
  have hb : 0 < ν.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have h1 := convexOn_klFun.map_set_average_le (μ := ν) (t := A) (f := fun x => (μ.rnDeriv ν x).toReal)
    continuous_klFun.continuousOn isClosed_Ici h0 (measure_ne_top _ _) (ae_of_all _ fun x => ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv.integrableOn ((integrable_klFun_rnDeriv_iff h).2 hi).integrableOn
  rw [setAverage_eq, setAverage_eq, Measure.setIntegral_toReal_rnDeriv h, smul_eq_mul, smul_eq_mul, klFun_apply] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le
  rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [show (ν.real A)⁻¹ * μ.real A = μ.real A / ν.real A by ring]
  field_simp

/-- l. 6007–6011: the relative entropy and the masses of one set -/
theorem klDiv_two_sets (hK : klDiv μ ν ≠ ⊤) {A : Set Ω} (hA : MeasurableSet A) :
    μ.real A * Real.log (μ.real A / ν.real A) + (1 - μ.real A) * Real.log ((1 - μ.real A) / (1 - ν.real A)) ≤
        (klDiv μ ν).toReal ∧
      μ.real A * Real.log (1 / ν.real A) - Real.log 2 ≤
        μ.real A * Real.log (μ.real A / ν.real A) + (1 - μ.real A) * Real.log ((1 - μ.real A) / (1 - ν.real A)) := by
  obtain ⟨h, hi⟩ := klDiv_ne_top_iff.1 hK
  constructor
  · rw [toReal_klDiv_eq_integral_klFun h, ← integral_add_compl hA ((integrable_klFun_rnDeriv_iff h).2 hi)]
    have h1 := mul_log_div_le_setIntegral_klFun h hi (A := A)
    have h2 := mul_log_div_le_setIntegral_klFun h hi (A := Aᶜ)
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h2
    linarith
  · have a0 : 0 ≤ μ.real A := measureReal_nonneg
    have a1 : μ.real A ≤ 1 := measureReal_le_one
    have b0 : 0 ≤ ν.real A := measureReal_nonneg
    have b1 : ν.real A ≤ 1 := measureReal_le_one
    have h3 := Real.binEntropy_le_log_two (p := μ.real A)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog] at h3
    have e1 : μ.real A * Real.log (μ.real A / ν.real A) = μ.real A * Real.log (μ.real A) + μ.real A * Real.log (1 / ν.real A) := by
      rcases eq_or_lt_of_le a0 with h4 | h4
      · rw [← h4]; simp
      have h5 : ν.real A ≠ 0 := fun h6 => h4.ne' (by
        rw [measureReal_def, h ((ENNReal.toReal_eq_zero_iff _).1 h6 |>.resolve_right (measure_ne_top _ _)), ENNReal.toReal_zero])
      rw [Real.log_div h4.ne' h5, Real.log_div one_ne_zero h5, Real.log_one]; ring
    have e2 : (1 - μ.real A) * Real.log (1 - μ.real A) ≤ (1 - μ.real A) * Real.log ((1 - μ.real A) / (1 - ν.real A)) := by
      rcases eq_or_lt_of_le a1 with h4 | h4
      · rw [h4]; simp
      have h5 : ν.real A ≠ 1 := fun h6 => by
        have h7 : ν.real Aᶜ = 0 := by rw [probReal_compl_eq_one_sub hA, h6, sub_self]
        have h8 : μ.real Aᶜ = 0 := by
          rw [measureReal_def, h ((ENNReal.toReal_eq_zero_iff _).1 h7 |>.resolve_right (measure_ne_top _ _)), ENNReal.toReal_zero]
        rw [probReal_compl_eq_one_sub hA] at h8
        linarith
      have h6 : 0 < 1 - ν.real A := sub_pos.2 (lt_of_le_of_ne b1 h5)
      rw [Real.log_div (sub_pos.2 h4).ne' h6.ne']
      have h7 := Real.log_nonpos h6.le (by linarith)
      nlinarith
    linarith
end entropy

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p q s : PTwo V} {ε : Coeff} {f g : V → ℝ}

theorem IsFlow.meas_eq_of_curve {q : ℝ → PTwo V} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Lp V 2 P} (hqX : ∀ t ≥ 0, q t = lawOf (X t)) {t : ℝ} (ht : 0 ≤ t) {S : Set V} (hS : MeasurableSet S) :
    (q t).meas S = P (X t ⁻¹' S) := by
  rw [hqX t ht, ← (measurePreserving_lawOf (X t)).measure_preimage hS.nullMeasurableSet]

/-- l. 6028–6032: the support of `q_t` is unbounded at each finite time -/
theorem IsFlow.unbounded_support (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (h0 : ∀ R : ℝ, 0 < (q 0).meas (Metric.closedBall 0 R)ᶜ) {t : ℝ} (ht : 0 ≤ t) (R : ℝ) :
    0 < (q t).meas (Metric.closedBall 0 R)ᶜ := by
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq
  have hvc := hX.continuous_curveField continuous_const hp
  have hS : ∀ r : ℝ, MeasurableSet (Metric.closedBall (0 : V) r)ᶜ := fun r => Metric.isClosed_closedBall.measurableSet.compl
  rw [pos_iff_ne_zero]
  intro hz
  obtain ⟨A, hA, hg⟩ := hX.exists_growth hp t
  obtain ⟨Y, hY1, hY2, hY3⟩ := hX.exists_isPath_version continuous_const hp t
  refine (h0 (√(Real.exp (4 * A * t) * (1 + R ^ 2)))).ne' ?_
  rw [IsFlow.meas_eq_of_curve hqX le_rfl (hS _)]
  rw [IsFlow.meas_eq_of_curve hqX ht (hS _)] at hz
  have h2 : ∀ᵐ w ∂P, X t w ∈ Metric.closedBall (0 : V) R := ae_iff.2 hz
  suffices h : ∀ᵐ w ∂P, X 0 w ∈ Metric.closedBall (0 : V) (√(Real.exp (4 * A * t) * (1 + R ^ 2))) from ae_iff.1 h
  filter_upwards [h2, hY1 t ⟨ht, le_rfl⟩, hY3] with w w1 w2 w3
  rw [mem_closedBall_zero_iff, ← hY2 w]
  refine Real.le_sqrt_of_sq_le ?_
  have h3 := w3.start_le hvc ht hA hg
  have h4 : ‖Y w t‖ ^ 2 ≤ R ^ 2 := by
    rw [← w2]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 w1) 2
  have h5 := mul_le_mul_of_nonneg_left (add_le_add_right h4 1) (Real.exp_pos (4 * A * t)).le
  linarith

/-- l. 6041–6042: a common lower bound for `β{y : θ·y > M}`, `β = e^{-g/ε} p` -/
theorem IsDualPair.exists_halfspace_mass_ge (hm : 0 < m) (hp : IsStronglyLogConcave m p) (h : IsDualPair ε s p f g) (M : ℝ) :
    ∃ δ > 0, ∀ θ : V, ‖θ‖ = 1 → δ ≤ ∫ y in {y | M < ⟪θ, y⟫}, Real.exp (-g y / ε.1) ∂p.meas := by
  have hI : Integrable (fun y => Real.exp (-g y / ε.1)) p.meas := by
    simpa using (h.rowFinite (.inl (hp.hasGaussianMoment hm)) 0).1
  suffices H : ∃ δ > 0, ∀ θ ∈ Metric.sphere (0 : V) 1, δ ≤ ∫ y in {y | M < ⟪θ, y⟫}, Real.exp (-g y / ε.1) ∂p.meas by
    obtain ⟨δ, h0, h1⟩ := H
    exact ⟨δ, h0, fun θ hθ => h1 θ (mem_sphere_zero_iff_norm.2 hθ)⟩
  refine (isCompact_sphere (0 : V) 1).induction_on (p := fun S => ∃ δ > 0, ∀ θ ∈ S, δ ≤
    ∫ y in {y | M < ⟪θ, y⟫}, Real.exp (-g y / ε.1) ∂p.meas) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨δ, h0, h1⟩
    exact ⟨δ, h0, fun θ hθ => h1 θ (hST hθ)⟩
  · rintro S T ⟨δ, h0, h1⟩ ⟨δ', h0', h1'⟩
    refine ⟨min δ δ', lt_min h0 h0', fun θ hθ => ?_⟩
    rcases hθ with hθ | hθ
    · exact (min_le_left _ _).trans (h1 θ hθ)
    · exact (min_le_right _ _).trans (h1' θ hθ)
  · intro θ₀ hθ₀
    rw [mem_sphere_zero_iff_norm] at hθ₀
    set N := |M| with hN
    set B := Metric.ball ((N + 2) • θ₀) 1 with hB
    have hN0 : 0 ≤ N := abs_nonneg M
    have hBpos : 0 < p.meas B := by
      rw [pos_iff_ne_zero]
      exact fun h0 => (Metric.measure_ball_pos volume ((N + 2) • θ₀) one_pos).ne' (hp.volume_absolutelyContinuous hm h0)
    have hB1 : ∀ y ∈ B, N + 1 < ⟪θ₀, y⟫ ∧ ‖y‖ ≤ N + 3 := fun y hy => by
      have h2 : ‖y - (N + 2) • θ₀‖ < 1 := mem_ball_iff_norm.1 hy
      have h3 : ⟪θ₀, y⟫ = ⟪θ₀, y - (N + 2) • θ₀⟫ + (N + 2) := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ₀]; ring
      have h4 := (abs_le.1 (abs_real_inner_le_norm θ₀ (y - (N + 2) • θ₀))).1
      rw [hθ₀, one_mul] at h4
      have h5 : ‖(N + 2) • θ₀‖ = N + 2 := by rw [norm_smul, hθ₀, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith [norm_le_norm_sub_add y ((N + 2) • θ₀)]⟩
    refine ⟨Metric.ball θ₀ (1 / (N + 3)), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)),
      ∫ y in B, Real.exp (-g y / ε.1) ∂p.meas, ?_, fun θ hθ => ?_⟩
    · have : NeZero (p.meas.restrict B) := ⟨fun h0 => hBpos.ne' (Measure.restrict_eq_zero.1 h0)⟩
      exact integral_exp_pos hI.integrableOn
    · refine setIntegral_mono_set hI.integrableOn (ae_of_all _ fun y => (Real.exp_pos _).le) (ae_of_all _ fun y hy => ?_)
      obtain ⟨b1, b2⟩ := hB1 y hy
      have h6 : ‖θ - θ₀‖ < 1 / (N + 3) := mem_ball_iff_norm.1 hθ
      have h7 : ‖θ - θ₀‖ * ‖y‖ ≤ 1 := by
        calc _ ≤ 1 / (N + 3) * (N + 3) := mul_le_mul h6.le b2 (norm_nonneg _) (by positivity)
          _ = 1 := by field_simp
      have h8 := (abs_le.1 (abs_real_inner_le_norm (θ - θ₀) y)).1
      rw [inner_sub_left] at h8
      change M < ⟪θ, y⟫
      linarith [le_abs_self M]

/-- l. 6037–6040: the radial component of the cross mean; `Z(x) = ∫ e^{x·y/ε} dβ` -/
theorem IsDualPair.radial_condMean (hm : 0 < m) (hp : IsStronglyLogConcave m p) (h : IsDualPair ε s p f g) :
    (∀ (θ : V) (R : ℝ), 0 < R →
      ε.1 / R * Real.log ((∫ y, Real.exp ((⟪R • θ, y⟫ - g y) / ε.1) ∂p.meas) / ∫ y, Real.exp (-g y / ε.1) ∂p.meas) ≤
        ⟪θ, condMean ε s p (R • θ)⟫) ∧
    ∀ M : ℝ, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ θ : V, ‖θ‖ = 1 →
      M ≤ ε.1 / R * Real.log ((∫ y, Real.exp ((⟪R • θ, y⟫ - g y) / ε.1) ∂p.meas) / ∫ y, Real.exp (-g y / ε.1) ∂p.meas) := by
  have hε := ε.2
  have hp' := hp.hasGaussianMoment hm
  have hR := fun x => (h.rowFinite (.inl hp') x).1
  have hZ : ∀ x, 0 < ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂p.meas := fun x => integral_exp_pos (hR x)
  have e0 : ∫ y, Real.exp (-g y / ε.1) ∂p.meas = ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂p.meas := by simp
  have hI : Integrable (fun y => Real.exp (-g y / ε.1)) p.meas := by simpa using hR 0
  constructor
  · intro θ R hR0
    have h1 := h.inner_condMean_le (.inl hp') (R • θ) 0
    rw [zero_sub, inner_neg_left, real_inner_smul_left, rowPotential, rowPotential] at h1
    rw [e0, Real.log_div (hZ _).ne' (hZ _).ne', div_mul_eq_mul_div, div_le_iff₀ hR0]
    linarith
  · intro M
    obtain ⟨δ, hδ, h1⟩ := h.exists_halfspace_mass_ge hm hp (M + 1)
    set Z₀ := ∫ y, Real.exp (-g y / ε.1) ∂p.meas with hZ0
    have hZ0' : 0 < Z₀ := by rw [e0]; exact hZ 0
    refine ⟨max 1 (ε.1 * |Real.log (δ / Z₀)|), by positivity, fun R hR0 θ hθ => ?_⟩
    have hR1 : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR0)
    have h2 : Real.exp (R * (M + 1) / ε.1) * δ ≤ ∫ y, Real.exp ((⟪R • θ, y⟫ - g y) / ε.1) ∂p.meas := by
      calc _ ≤ Real.exp (R * (M + 1) / ε.1) * ∫ y in {y | M + 1 < ⟪θ, y⟫}, Real.exp (-g y / ε.1) ∂p.meas := by
            gcongr; exact h1 θ hθ
        _ = ∫ y in {y | M + 1 < ⟪θ, y⟫}, Real.exp (R * (M + 1) / ε.1) * Real.exp (-g y / ε.1) ∂p.meas := by rw [integral_const_mul]
        _ ≤ ∫ y in {y | M + 1 < ⟪θ, y⟫}, Real.exp ((⟪R • θ, y⟫ - g y) / ε.1) ∂p.meas := by
            refine setIntegral_mono_on (hI.integrableOn.const_mul _) (hR _).integrableOn
              (measurableSet_lt measurable_const (by fun_prop)) fun y hy => ?_
            rw [← Real.exp_add, ← add_div, real_inner_smul_left]
            refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
            have := mul_le_mul_of_nonneg_left (le_of_lt (show M + 1 < ⟪θ, y⟫ from hy)) hR1.le
            linarith
        _ ≤ _ := setIntegral_le_integral (hR _) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have h3 : R * (M + 1) / ε.1 + Real.log (δ / Z₀) ≤
        Real.log ((∫ y, Real.exp ((⟪R • θ, y⟫ - g y) / ε.1) ∂p.meas) / Z₀) := by
      rw [← Real.log_exp (R * (M + 1) / ε.1), ← Real.log_mul (Real.exp_pos _).ne' (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [← mul_div_assoc]
      gcongr
    have h4 : ε.1 * |Real.log (δ / Z₀)| ≤ R := (le_max_right _ _).trans hR0
    have h5 : -R ≤ ε.1 * Real.log (δ / Z₀) := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (δ / Z₀))) hε.le
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hR1]
    have h6 := mul_le_mul_of_nonneg_left h3 hε.le
    have h7 : ε.1 * (R * (M + 1) / ε.1 + Real.log (δ / Z₀)) = R * (M + 1) + ε.1 * Real.log (δ / Z₀) := by field_simp
    linarith

theorem IsPath.lt_norm_of_outward {v : ℝ → V → V} {T : ℝ} {y : ℝ → V} (hv : Continuous (Function.uncurry v)) (hy : IsPath v T y)
    {t₀ R : ℝ} (h0 : 0 ≤ t₀) (hR : 0 ≤ R) (hout : ∀ t ∈ Icc t₀ T, ∀ x, ‖x‖ = R → 0 < ⟪x, v t x⟫) (hyR : R < ‖y t₀‖) (hT : t₀ ≤ T) :
    R < ‖y T‖ := by
  refine lt_of_le_of_ne (hy.le_norm_of_outward hv h0 hR hout hyR.le hT) fun he => ?_
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left h0
  have h1 : IsMinOn (fun s => ‖y s‖ ^ 2) (Icc t₀ T) T := fun s hs => by
    have h2 : R ≤ ‖y s‖ := by
      have hys : IsPath v s y := by
        have := isPath_iff.1 hy
        exact isPath_iff.2 ⟨this.1, fun u hu => this.2 u ⟨hu.1, hu.2.trans hs.2⟩⟩
      exact hys.le_norm_of_outward hv h0 hR (fun u hu => hout u ⟨hu.1, hu.2.trans hs.2⟩) hyR.le hs.1
    change ‖y T‖ ^ 2 ≤ ‖y s‖ ^ 2
    rw [← he]
    exact pow_le_pow_left₀ hR h2 2
  have h3 := (hy.hasDerivWithinAt_normSq hv (hsub (right_mem_Icc.2 hT))).mono hsub
  have h4 := h1.isLocalMinOn.hasFDerivWithinAt_nonneg h3.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (y := t₀) (by rw [segment_symm, segment_eq_Icc hT]))
  have h5 := hout T (right_mem_Icc.2 hT) (y T) he.symm
  have hlt : t₀ < T := lt_of_le_of_ne hT fun h => by rw [h] at hyR; exact hyR.ne he
  simp at h4
  nlinarith

/-- l. 6045–6048: near a limit of bounded support the mass outside a large closed ball does not decrease at late times -/
theorem IsFlow.exists_mass_outside_mono (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) (hlim : Tendsto q atTop (𝓝 s)) {Rs : ℝ} (hs : ∀ᵐ y ∂s.meas, ‖y‖ ≤ Rs) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t ≥ T,
      (q T).meas (Metric.closedBall 0 R)ᶜ ≤ (q t).meas (Metric.closedBall 0 R)ᶜ := by
  have hp' := hp.hasGaussianMoment hm
  obtain ⟨R₀, hR₀⟩ := exists_forall_inner_velocity_pos hm hp ε hs
  refine ⟨max R₀ 0, fun R hR => ?_⟩
  have hR2 : 0 ≤ R := (le_max_right _ _).trans hR
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (eventually_outward (ε := ε) hp' hlim fun x hx => hR₀ x (hx ▸ (le_max_left _ _).trans hR))
  refine ⟨max T₁ 0, le_max_right _ _, fun T hT t ht => ?_⟩
  have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
  have ht0 : 0 ≤ t := hT0.trans ht
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq
  have hS : MeasurableSet (Metric.closedBall (0 : V) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hvc := hX.continuous_curveField continuous_const hp'
  rw [IsFlow.meas_eq_of_curve hqX hT0 hS, IsFlow.meas_eq_of_curve hqX ht0 hS]
  obtain ⟨Y, hY1, hY2, hY3⟩ := hX.exists_isPath_version continuous_const hp' t
  refine measure_mono_ae ?_
  filter_upwards [hY1 T ⟨hT0, ht⟩, hY1 t ⟨ht0, le_rfl⟩, hY3] with w w1 w2 w3 hw
  have h3 : R < ‖X T w‖ := by simpa using hw
  have h4 : R < ‖Y w t‖ := w3.lt_norm_of_outward hvc hT0 hR2 (fun u hu x hx => by
    have hu0 : 0 ≤ u := hT0.trans hu.1
    rw [curveField_of_nonneg _ _ _ hu0, ← hqX u hu0]
    exact hT₁ u ((le_max_left _ _).trans (hT.trans hu.1)) x hx) (w1 ▸ h3) ht
  change X t w ∈ (Metric.closedBall (0 : V) R)ᶜ
  rw [w2]
  simpa using h4

end SGF
