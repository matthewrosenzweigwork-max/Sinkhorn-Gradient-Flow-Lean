module
public import SinkhornGradientFlow.Cooling.Envelope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The change of the entropic cost with the coefficient (l. 2331–2348 and 10609–10629)

The increment `C_b - C_a` is compared with `F(b) - F(a)` through the right slopes `C_z - C_x ≤ (z - x) L₀(x)`, in place of
upper sums over a partition. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem logCost_eq (C : ℝ) {e : ℝ} (he : 0 ≤ e) : logCost C e = C * (1 + (Real.log (1 + e) - Real.log e)) := by
  rw [logCost]
  rcases he.eq_or_lt with rfl | h
  · simp
  · rw [← Real.log_div (by positivity) h.ne']; congr 3; field_simp; ring

theorem intervalIntegrable_logCost (C : ℝ) {e : ℝ} (he : 0 ≤ e) : IntervalIntegrable (logCost C) volume 0 e := by
  have h1 : IntervalIntegrable (fun x : ℝ => Real.log (1 + x)) volume 0 e := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le he]
    exact ContinuousOn.log (by fun_prop) fun x hx => by linarith [hx.1]
  have h2 : IntervalIntegrable Real.log volume 0 e := intervalIntegral.intervalIntegrable_log'
  refine (((intervalIntegrable_const (c := (1 : ℝ))).add (h1.sub h2)).const_mul C).congr fun x hx => ?_
  rw [uIoc_of_le he] at hx
  exact (logCost_eq C hx.1.le).symm

theorem hasDerivAt_costIntegral (C : ℝ) {e : ℝ} (he : 0 < e) : HasDerivAt (costIntegral C) (logCost C e) e := by
  have hc (x : ℝ) (hx : 0 < x) : ContinuousAt (logCost C) x := by
    have h1 : (1 + 1 / x) ≠ 0 := by positivity
    exact continuousAt_const.mul (continuousAt_const.add ((continuousAt_const.add (continuousAt_const.div continuousAt_id hx.ne')).log h1))
  refine intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_logCost C he.le) ?_ (hc e he)
  exact ContinuousAt.stronglyMeasurableAtFilter (s := Ioi 0) isOpen_Ioi hc e he

theorem costIntegral_nonneg {C : ℝ} (hC : 0 ≤ C) {e : ℝ} (he : 0 ≤ e) : 0 ≤ costIntegral C e :=
  intervalIntegral.integral_nonneg he fun v hv => mul_nonneg hC (by linarith [log_one_add_one_div_nonneg hv.1])

theorem tendsto_costIntegral (C : ℝ) : Tendsto (costIntegral C) (𝓝[>] 0) (𝓝 0) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := logCost C) (a := 0) (b := 1)
    (by rw [uIcc_of_le zero_le_one]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 (intervalIntegrable_logCost C zero_le_one))
  rw [uIcc_of_le zero_le_one] at h
  have h1 := (h 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [intervalIntegral.integral_same] at h1
  refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using ⟨hx.1.le, hx.2.le⟩

theorem tendsto_mul_logCost (C : ℝ) : Tendsto (fun e => e * logCost C e) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun e : ℝ => C * (e + (e * Real.log (1 + e) - e * Real.log e))) (𝓝[>] 0) (𝓝 (C * (0 + (0 * Real.log (1 + 0) - 0 * Real.log 0)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h1 : ContinuousAt (fun e : ℝ => e * Real.log (1 + e)) 0 := continuousAt_id.mul ((continuousAt_const.add continuousAt_id).log (by norm_num))
    exact (continuousAt_const.mul (continuousAt_id.add (h1.sub Real.continuous_mul_log.continuousAt))).tendsto
  simp only [zero_mul, sub_zero, add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [logCost_eq C (mem_Ioi.1 he).le]; ring

/-- the comparison of the increments, for one pair of laws -/
theorem entropicCost_sub_le_costIntegral {C E₀ : ℝ} {q p : PTwo V} (hk : ∀ e : Coeff, e.1 ≤ E₀ → planEntropy e q p ≤ logCost C e.1)
    {a b : Coeff} (hab : a.1 ≤ b.1) (hb : b.1 ≤ E₀) : entropicCost b q p - entropicCost a q p ≤ costIntegral C b.1 - costIntegral C a.1 := by
  have ha := a.2
  -- the cost as a function on the positive reals
  set c : ℝ → ℝ := fun x => if h : 0 < x then entropicCost ⟨x, h⟩ q p else 0 with hc
  have hc' (x : Coeff) : c x.1 = entropicCost x q p := by simp only [hc, dite_eq_left x.2, Subtype.coe_eta]
  have hstep (x z : ℝ) (hx : 0 < x) (hxz : x ≤ z) (hz : z ≤ E₀) : c z - c x ≤ (z - x) * logCost C x := by
    have h1 := entropicCost_sub_le ⟨x, hx⟩ ⟨z, hx.trans_le hxz⟩ q p
    have h2 := mul_le_mul_of_nonneg_left (hk ⟨x, hx⟩ (hxz.trans hz)) (sub_nonneg.2 hxz)
    rw [hc' ⟨x, hx⟩, hc' ⟨z, hx.trans_le hxz⟩]
    exact h1.trans h2
  have hmono (x z : ℝ) (hx : 0 < x) (hxz : x ≤ z) : c x ≤ c z := by
    rw [hc' ⟨x, hx⟩, hc' ⟨z, hx.trans_le hxz⟩]; exact entropicCost_mono hxz q p
  -- the cost is Lipschitz on the interval
  have hK : ∀ x ∈ Icc a.1 b.1, ∀ z ∈ Icc a.1 b.1, x ≤ z → |c z - c x| ≤ planEntropy a q p * |z - x| := by
    intro x hx z hz hxz
    have hx0 := ha.trans_le hx.1
    rw [abs_of_nonneg (sub_nonneg.2 (hmono x z hx0 hxz)), abs_of_nonneg (sub_nonneg.2 hxz)]
    have h1 := entropicCost_sub_le ⟨x, hx0⟩ ⟨z, hx0.trans_le hxz⟩ q p
    have h2 : planEntropy ⟨x, hx0⟩ q p ≤ planEntropy a q p := by
      rcases hx.1.eq_or_lt with h | h
      · have : (⟨x, hx0⟩ : Coeff) = a := Subtype.ext h.symm
        rw [this]
      · have e1 := entropicCost_sub_le a ⟨x, hx0⟩ q p
        have e2 := entropicCost_sub_le ⟨x, hx0⟩ a q p
        simp only at e1 e2
        have : 0 ≤ (x - a.1) * (planEntropy a q p - planEntropy ⟨x, hx0⟩ q p) := by linarith
        linarith [nonneg_of_mul_nonneg_right this (sub_pos.2 h)]
    rw [hc' ⟨x, hx0⟩, hc' ⟨z, hx0.trans_le hxz⟩]
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hxz)
  have hcont : ContinuousOn c (Icc a.1 b.1) := by
    have : LipschitzOnWith (planEntropy a q p).toNNReal c (Icc a.1 b.1) := LipschitzOnWith.of_dist_le_mul fun x hx z hz => by
      rw [Real.coe_toNNReal _ (planEntropy_nonneg _ _ _), Real.dist_eq, Real.dist_eq]
      rcases le_total x z with h | h
      · rw [abs_sub_comm, abs_sub_comm x]; exact hK x hx z hz h
      · exact hK z hz x hx h
    exact this.continuousOn
  have hF : ∀ x ∈ Icc a.1 b.1, HasDerivAt (fun x => c a.1 + (costIntegral C x - costIntegral C a.1)) (logCost C x) x := fun x hx =>
    ((hasDerivAt_costIntegral C (ha.trans_le hx.1)).sub_const _).const_add _
  have h := image_le_of_liminf_slope_right_le_deriv_boundary hcont (B := fun x => c a.1 + (costIntegral C x - costIntegral C a.1)) (B' := logCost C)
    (by simp) (fun x hx => (hF x hx).continuousAt.continuousWithinAt) (fun x hx => (hF x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx r hr => ?_) ⟨hab, le_rfl⟩
  · simp only [hc'] at h
    linarith
  · refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with z hz
    refine lt_of_le_of_lt ?_ hr
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hz.1), mul_comm]
    exact hstep x z (ha.trans_le hx.1) hz.1.le (hz.2.le.trans hb)

/-- **l. 2331–2339 and 10609–10624**: the change of the cost between two coefficients, also from the quadratic cost, and `S_e(q,p) + F(e)` is nondecreasing in `e` -/
theorem cost_monotone (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (M E₀ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, (∀ e ≥ 0, IntervalIntegrable (logCost C) volume 0 e) ∧ Tendsto (costIntegral C) (𝓝[>] 0) (𝓝 0) ∧
      ∀ q p : PTwo V, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M →
      (∀ b : Coeff, b.1 ≤ E₀ → entropicCost b q p - dist q p ^ 2 / 2 ≤ costIntegral C b.1) ∧
      ∀ a b : Coeff, a.1 < b.1 → b.1 ≤ E₀ →
        0 ≤ entropicCost b q p - entropicCost a q p ∧
        entropicCost b q p - entropicCost a q p ≤ (b.1 - a.1) * (InformationTheory.klDiv (optimalPlan a q p) (q.meas.prod p.meas)).toReal ∧
        entropicCost b q p - entropicCost a q p ≤ (b.1 - a.1) * logCost C a.1 ∧
        entropicCost b q p - entropicCost a q p ≤ costIntegral C b.1 - costIntegral C a.1 ∧
        sinkhornDiv a q p + costIntegral C a.1 ≤ sinkhornDiv b q p + costIntegral C b.1 := by
  obtain ⟨C₀, hC₀, henv⟩ := cost_envelope V M E₀
  refine ⟨C₀, hC₀, fun C hC => ⟨fun e he => intervalIntegrable_logCost C he, tendsto_costIntegral C, fun q p hq hp => ?_⟩⟩
  have hk (q p : PTwo V) (hq : ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M) (hp : ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M) (e : Coeff) (he : e.1 ≤ E₀) :
      planEntropy e q p ≤ logCost C e.1 := by
    obtain ⟨-, h1, h2⟩ := henv C hC q p hq hp e he
    exact le_of_mul_le_mul_left (h1.trans h2) e.2
  refine ⟨fun b hb => ?_, fun a b hab hb => ?_⟩
  · -- the limit of small coefficients
    have h1 : Tendsto (fun x : ℝ => costIntegral C b.1 - costIntegral C x + x * logCost C x) (𝓝[>] 0) (𝓝 (costIntegral C b.1 - 0 + 0)) :=
      ((tendsto_costIntegral C).const_sub _).add (tendsto_mul_logCost C)
    rw [sub_zero, add_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT b.2] with x hx
    have h2 := entropicCost_sub_le_costIntegral (hk q p hq hp) (a := ⟨x, hx.1⟩) (b := b) hx.2.le hb
    have h3 := (henv C hC q p hq hp ⟨x, hx.1⟩ (hx.2.le.trans hb)).2.2
    simp only at h2 h3
    linarith
  · have h1 := entropicCost_sub_le a b q p
    have h2 := mul_le_mul_of_nonneg_left (hk q p hq hp a (hab.le.trans hb)) (sub_nonneg.2 hab.le)
    have h3 := entropicCost_sub_le_costIntegral (hk q q hq hq) hab.le hb
    have h4 := entropicCost_sub_le_costIntegral (hk p p hp hp) hab.le hb
    have h5 := entropicCost_mono hab.le q p
    refine ⟨by linarith, h1, h1.trans h2, entropicCost_sub_le_costIntegral (hk q p hq hp) hab.le hb, ?_⟩
    rw [sinkhornDiv, sinkhornDiv]
    linarith

/-- **l. 2348 and 10624–10629, (sh:comparison)**: the corrected divergence and the distance -/
theorem corrected_comparison (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (M E₀ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ q p : PTwo V, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M → ∀ e : Coeff, e.1 ≤ E₀ →
      dist q p ^ 2 / 2 ≤ sinkhornDiv e q p + costIntegral C e.1 ∧ sinkhornDiv e q p + costIntegral C e.1 ≤ dist q p ^ 2 / 2 + 2 * costIntegral C e.1 := by
  obtain ⟨C₀, hC₀, h⟩ := cost_monotone V M E₀
  refine ⟨C₀, hC₀, fun C hC q p hq hp e he => ?_⟩
  have h1 := ((h C hC).2.2 q p hq hp).1 e he
  have h2 := ((h C hC).2.2 q q hq hq).1 e he
  have h3 := ((h C hC).2.2 p p hp hp).1 e he
  have g1 := half_dist_sq_le_entropicCost e q p
  have g2 := half_dist_sq_le_entropicCost e q q
  have g3 := half_dist_sq_le_entropicCost e p p
  rw [dist_self] at h2 h3 g2 g3
  rw [sinkhornDiv]
  constructor <;> linarith

end SGF.CoolText
