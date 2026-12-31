module
public import Mathlib
public import SinkhornGradientFlow.Plans.SelfFactor
public import SinkhornGradientFlow.Plans.BasePoint
public import SinkhornGradientFlow.Plans.GaussianKernel
public import SinkhornGradientFlow.Flow.ExpPlan

/-! # N043 and N046 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V} {f g : V → ℝ} {m : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]


/-- on a ball of radius `1` the square of the mass of the factor is controlled by the mass of `q` -/
theorem IsDualPair.selfFactor_ball_sq_le (h : IsDualPair ε q q f f) (z : V) :
    ENNReal.ofReal (Real.exp (-2 / ε.1)) * selfFactor ε q f (Metric.ball z 1) ^ 2 ≤ q.meas (Metric.ball z 1) := by
  have hε := ε.2
  set σ := selfFactor ε q f with hσ
  have hB : MeasurableSet (Metric.ball z 1) := Metric.isOpen_ball.measurableSet
  have e : q.meas (Metric.ball z 1) = ∫⁻ x in Metric.ball z 1, ∫⁻ y, gaussK ε x y ∂σ ∂σ := by
    conv_lhs => rw [h.eq_withDensity_factor, withDensity_apply _ hB]
  have hK : ∀ x ∈ Metric.ball z 1, ENNReal.ofReal (Real.exp (-2 / ε.1)) * σ (Metric.ball z 1) ≤ ∫⁻ y, gaussK ε x y ∂σ := by
    intro x hx
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hB fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : ‖x - y‖ ≤ 2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y z, Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    have h2 : ‖x - y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x - y)]
    rw [div_le_div_iff₀ hε (by positivity)]
    nlinarith
  rw [e]
  calc _ = ∫⁻ _ in Metric.ball z 1, ENNReal.ofReal (Real.exp (-2 / ε.1)) * σ (Metric.ball z 1) ∂σ := by
        rw [setLIntegral_const]; ring
    _ ≤ _ := setLIntegral_mono' hB hK

theorem lintegral_measure_ball (σ : Measure V) [SFinite σ] (w : V → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ z, w z * σ (Metric.ball z 1) = ∫⁻ x, (∫⁻ z in Metric.ball x 1, w z) ∂σ := by
  have hS : MeasurableSet {p : V × V | dist p.2 p.1 < 1} := measurableSet_lt (by fun_prop) measurable_const
  have e1 : ∀ z, w z * σ (Metric.ball z 1) = ∫⁻ x, {p : V × V | dist p.2 p.1 < 1}.indicator (fun p => w p.1) (z, x) ∂σ := by
    intro z
    rw [← setLIntegral_const, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    rfl
  have e2 : ∀ x, ∫⁻ z in Metric.ball x 1, w z = ∫⁻ z, {p : V × V | dist p.2 p.1 < 1}.indicator (fun p => w p.1) (z, x) := by
    intro x
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : dist z x < 1
    · rw [indicator_of_mem (Metric.mem_ball.2 hz), indicator_of_mem (show (z, x) ∈ {p : V × V | dist p.2 p.1 < 1} from (dist_comm x z).trans_lt hz)]
    · rw [indicator_of_notMem (fun h => hz (Metric.mem_ball.1 h)),
        indicator_of_notMem (fun h : (z, x) ∈ {p : V × V | dist p.2 p.1 < 1} => hz ((dist_comm z x).trans_lt h))]
  simp_rw [e1, e2]
  exact lintegral_lintegral_swap ((hw.comp measurable_fst).indicator hS).aemeasurable

/-- the factor of a law with a Gaussian moment is finite; averages over balls replace the lattice cubes of the text -/
theorem IsDualPair.isFiniteMeasure_selfFactor (h : IsDualPair ε q q f f) (hq : HasGaussianMoment q.meas) :
    IsFiniteMeasure (selfFactor ε q f) := by
  obtain ⟨a, ha, hG⟩ := hq
  have : SFinite (selfFactor ε q f) := by unfold selfFactor; infer_instance
  set σ := selfFactor ε q f with hσ
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 / ε.1))
  have hc0 : c ≠ 0 := by simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set s : V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-(a / 2) * ‖z‖ ^ 2)) with hs
  set r : V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (a / 2 * ‖z‖ ^ 2)) with hr
  have hsm : Measurable s := by fun_prop
  have hrm : Measurable r := by fun_prop
  have hsr : ∀ z, s z * r z = 1 := by
    intro z
    simp only [hs, hr]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  set v := (volume : Measure V) (Metric.ball 0 1)
  have hv0 : v ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hvt : v ≠ ⊤ := measure_ball_lt_top.ne
  have hball : ∀ x : V, (volume : Measure V) (Metric.ball x 1) = v := fun x => Measure.addHaar_ball_center _ _ _
  have key : ∀ z, σ (Metric.ball z 1) ≤ s z + r z * (c⁻¹ * q.meas (Metric.ball z 1)) := by
    intro z
    set u := σ (Metric.ball z 1)
    have h1 : u ^ 2 ≤ c⁻¹ * q.meas (Metric.ball z 1) := by
      have := mul_le_mul_right (h.selfFactor_ball_sq_le z) c⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at this
    rcases le_total u (s z) with hu | hu
    · exact hu.trans le_self_add
    · calc u = u * (s z * r z) := by rw [hsr, mul_one]
        _ ≤ u * (u * r z) := by gcongr
        _ = r z * u ^ 2 := by ring
        _ ≤ r z * (c⁻¹ * q.meas (Metric.ball z 1)) := by gcongr
        _ ≤ _ := le_add_self
  have hI : v * σ univ = ∫⁻ z, σ (Metric.ball z 1) := by
    have := lintegral_measure_ball σ (fun _ => 1) measurable_const
    simp only [one_mul] at this
    rw [this]
    simp_rw [setLIntegral_const, hball, one_mul]
    rw [lintegral_const]
  have hr2 : ∀ x, ∫⁻ z in Metric.ball x 1, r z ≤ ENNReal.ofReal (Real.exp a) * v * ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) := by
    intro x
    calc _ ≤ ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h1 : ‖z - x‖ < 1 := by simpa [dist_eq_norm] using hz
          have h2 : ‖z‖ ≤ ‖x‖ + 1 := by linarith [norm_le_norm_add_norm_sub' z x]
          have h3 : ‖z‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 := by nlinarith [norm_nonneg z, norm_nonneg x, sq_nonneg (‖x‖ - 1)]
          nlinarith
      _ = _ := by rw [setLIntegral_const, hball]; ring
  have hS : ∫⁻ z, s z ≠ ⊤ := by
    have := lintegral_exp_neg_mul_sq (V := V) (b := a / 2) (by positivity)
    simp only [hs]; rw [this]; exact ENNReal.ofReal_ne_top
  have hR : ∫⁻ z, r z * q.meas (Metric.ball z 1) ≠ ⊤ := by
    rw [lintegral_measure_ball q.meas r hrm]
    refine ne_of_lt ((lintegral_mono (μ := q.meas) hr2).trans_lt ?_)
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvt.lt_top)
      ((integrable_iff_lintegral_ne_top a).1 hG).lt_top
  have hfin : v * σ univ < ⊤ := by
    rw [hI]
    refine (lintegral_mono key).trans_lt ?_
    rw [lintegral_add_left hsm]
    refine ENNReal.add_lt_top.2 ⟨hS.lt_top, ?_⟩
    have e : ∀ z, r z * (c⁻¹ * q.meas (Metric.ball z 1)) = c⁻¹ * (r z * q.meas (Metric.ball z 1)) := fun z => by ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 hc0).lt_top hR.lt_top
  exact ⟨(ENNReal.mul_lt_top_iff.1 hfin).elim (fun h => h.2) fun h => h.elim (fun h => absurd h hv0) fun h => by simp [h]⟩

theorem selfFactor_finite (h : IsDualPair ε q q f f) :
    (∀ D : Set V, Bornology.IsBounded D → selfFactor ε q f D < ⊤) ∧
      (HasGaussianMoment q.meas → IsFiniteMeasure (selfFactor ε q f)) := by
  refine ⟨fun D hD => ?_, h.isFiniteMeasure_selfFactor⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hD
  have h1 := h.lintegral_gaussK_le_one x
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-C ^ 2 / (2 * ε.1)))
  have hc : c ≠ 0 := by simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hsub : D ⊆ {y | c ≤ gaussK ε x y} := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : ‖x - y‖ ≤ C := by simpa [dist_eq_norm] using hC hx hy
    have h3 := ε.2
    have h4 : ‖x - y‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    gcongr
  have h2 := meas_ge_le_lintegral_div (μ := selfFactor ε q f)
    ((measurable_gaussK ε).comp measurable_prodMk_left).aemeasurable hc ENNReal.ofReal_ne_top (f := fun y => gaussK ε x y)
  exact (measure_mono hsub).trans_lt (h2.trans_lt (ENNReal.div_lt_top (h1.trans_lt ENNReal.one_lt_top).ne hc))

theorem log_partition_bounds {β : Measure V} (hβ0 : β ≠ 0) (hβ : HasGaussianMoment β) (ε : Coeff) :
    ∃ C : ℝ, ∀ x, -(C * (1 + ‖x‖)) ≤ Real.log (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) ∧
      Real.log (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨a, ha, hG⟩ := hβ
  have hε := ε.2
  have hfin : IsFiniteMeasure β := by
    have h1 : Integrable (fun _ : V => (1 : ℝ)) β := hG.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [norm_one]; exact Real.one_le_exp (by positivity))
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h1
  -- a ball of positive mass
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 < β (Metric.closedBall 0 M) := by
    by_contra! hcon
    refine hβ0 (Measure.measure_univ_eq_zero.1 ?_)
    rw [← Metric.iUnion_closedBall_nat (0 : V)]
    exact measure_iUnion_null fun n => le_antisymm (hcon n) bot_le
  set m := β.real (Metric.closedBall 0 (M : ℝ))
  have hm : 0 < m := ENNReal.toReal_pos hM.ne' (measure_ne_top _ _)
  set G := ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂β
  have hup : ∀ x y : V, ⟪x, y⟫ / ε.1 ≤ ‖x‖ ^ 2 / (4 * a * ε.1 ^ 2) + a * ‖y‖ ^ 2 := by
    intro x y
    have h1 : ⟪x, y⟫ / ε.1 ≤ ‖x‖ * ‖y‖ / ε.1 := by gcongr; exact real_inner_le_norm x y
    have h2 : 0 ≤ (‖x‖ / (2 * a * ε.1) - ‖y‖) ^ 2 * a := by positivity
    have h3 : (‖x‖ / (2 * a * ε.1) - ‖y‖) ^ 2 * a = ‖x‖ ^ 2 / (4 * a * ε.1 ^ 2) + a * ‖y‖ ^ 2 - ‖x‖ * ‖y‖ / ε.1 := by
      field_simp; ring
    linarith
  have hint : ∀ x : V, Integrable (fun y => Real.exp (⟪x, y⟫ / ε.1)) β := by
    intro x
    refine (hG.const_mul (Real.exp (‖x‖ ^ 2 / (4 * a * ε.1 ^ 2)))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.2 (hup x y)
  have hlow : ∀ x : V, m * Real.exp (-(‖x‖ * M / ε.1)) ≤ ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β := by
    intro x
    calc _ = ∫ _ in Metric.closedBall (0 : V) M, Real.exp (-(‖x‖ * M / ε.1)) ∂β := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Metric.closedBall (0 : V) M, Real.exp (⟪x, y⟫ / ε.1) ∂β := by
        refine setIntegral_mono_on (integrable_const _).integrableOn (hint x).integrableOn
          Metric.isClosed_closedBall.measurableSet fun y hy => Real.exp_le_exp.2 ?_
        have h1 : ‖y‖ ≤ M := by simpa using hy
        have h2 := (abs_le.1 (abs_real_inner_le_norm x y)).1
        have h3 : ‖x‖ * ‖y‖ ≤ ‖x‖ * M := by gcongr
        rw [← neg_div]; gcongr; linarith
      _ ≤ _ := setIntegral_le_integral (hint x) (ae_of_all _ fun y => (Real.exp_pos _).le)
  have hpos : ∀ x : V, 0 < ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β := fun x => (by positivity : (0 : ℝ) < _).trans_le (hlow x)
  have hG0 : 0 < G := by
    have : NeZero β := ⟨hβ0⟩
    exact integral_exp_pos hG
  refine ⟨|Real.log m| + M / ε.1 + |Real.log G| + 1 / (4 * a * ε.1 ^ 2), fun x => ⟨?_, ?_⟩⟩
  · have h1 := Real.log_le_log (by positivity) (hlow x)
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := neg_abs_le (Real.log m)
    have h3 : 0 ≤ |Real.log G| + 1 / (4 * a * ε.1 ^ 2) := by positivity
    have h4 : 0 ≤ (M : ℝ) / ε.1 := by positivity
    have h5 : ‖x‖ * M / ε.1 = M / ε.1 * ‖x‖ := by ring
    nlinarith [norm_nonneg x, mul_nonneg (abs_nonneg (Real.log m)) (norm_nonneg x), mul_nonneg h3 (norm_nonneg x)]
  · have h1 : ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β ≤ Real.exp (‖x‖ ^ 2 / (4 * a * ε.1 ^ 2)) * G := by
      rw [← integral_const_mul]
      refine integral_mono (hint x) (hG.const_mul _) fun y => ?_
      dsimp only
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hup x y)
    have h2 := Real.log_le_log (hpos x) h1
    rw [Real.log_mul (Real.exp_pos _).ne' hG0.ne', Real.log_exp] at h2
    have h3 := le_abs_self (Real.log G)
    have h4 : 0 ≤ |Real.log m| + M / ε.1 := by positivity
    have h5 : 0 ≤ 1 / (4 * a * ε.1 ^ 2) := by positivity
    have h6 : ‖x‖ ^ 2 / (4 * a * ε.1 ^ 2) = 1 / (4 * a * ε.1 ^ 2) * ‖x‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖x‖, mul_nonneg h4 (sq_nonneg ‖x‖), mul_nonneg (abs_nonneg (Real.log G)) (sq_nonneg ‖x‖)]

theorem IsDualPair.log_partition_bounds (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    ∃ C : ℝ, ∀ x, -(C * (1 + ‖x‖)) ≤ Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) ∧
      Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) ≤ C * (1 + ‖x‖ ^ 2) := by
  have hε := ε.2
  have hg := h.measurable_right
  obtain ⟨b, hb, x₀, hx, hG⟩ := h.exists_base hν
  set β : Measure V := ν.meas.withDensity fun y => ENNReal.ofReal (Real.exp (-g y / ε.1)) with hβ
  have hd : Measurable fun y => Real.exp (-g y / ε.1) := by fun_prop
  have hI : ∀ F : V → ℝ, Integrable F β ↔ Integrable (fun y => Real.exp (-g y / ε.1) * F y) ν.meas := fun F =>
    integrable_withDensity_ofReal_iff hd fun y => (Real.exp_pos _).le
  have hβ0 : β ≠ 0 := by
    intro h0
    have h1 := (withDensity_eq_zero_iff (by fun_prop)).1 h0
    have h2 : ∀ᵐ y ∂ν.meas, False := by
      filter_upwards [h1] with y hy
      have : ENNReal.ofReal (Real.exp (-g y / ε.1)) = 0 := hy
      rw [ENNReal.ofReal_eq_zero] at this
      exact absurd (Real.exp_pos _) (not_lt.2 this)
    exact (IsProbabilityMeasure.ne_zero ν.meas) (by simpa using h2)
  -- the Gaussian moment at the base point, moved to `β`
  have h1 := (integrable_tilted_iff hx _).1 hG
  have hβG : HasGaussianMoment β := by
    refine ⟨b / 2, by positivity, (hI _).2 ((h1.const_mul (Real.exp (‖x₀‖ ^ 2 / (2 * b * ε.1 ^ 2)))).mono' (by fun_prop)
      (ae_of_all _ fun y => ?_))⟩
    simp only [smul_eq_mul]
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : -(‖x₀‖ * ‖y‖ / ε.1) ≤ ⟪x₀, y⟫ / ε.1 := by
      rw [← neg_div]; gcongr; exact (abs_le.1 (abs_real_inner_le_norm x₀ y)).1
    have h3 : 0 ≤ (‖x₀‖ / (b * ε.1) - ‖y‖) ^ 2 * (b / 2) := by positivity
    have h4 : (‖x₀‖ / (b * ε.1) - ‖y‖) ^ 2 * (b / 2) = ‖x₀‖ ^ 2 / (2 * b * ε.1 ^ 2) + b / 2 * ‖y‖ ^ 2 - ‖x₀‖ * ‖y‖ / ε.1 := by
      field_simp; ring
    rw [sub_div, neg_div]
    linarith
  obtain ⟨C, hC⟩ := SGF.log_partition_bounds hβ0 hβG ε
  refine ⟨C, fun x => ?_⟩
  have e : ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β = ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas := by
    rw [hβ, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]; congr 1; ring
  rw [← e]; exact hC x

end SGF
