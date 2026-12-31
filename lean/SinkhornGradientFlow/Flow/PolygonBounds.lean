module
public import SinkhornGradientFlow.Flow.PolygonCurve
public import SinkhornGradientFlow.Flow.PathResidual
import SinkhornGradientFlow.Flow.LabelProduct
import SinkhornGradientFlow.Flow.StartLabels
import SinkhornGradientFlow.Flow.FlowStage
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.LabelPlan

/-! # Estimates for the auxiliary labels, l. 18660–18680 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

section lp
variable {V Ω : Type*} [NormedAddCommGroup V] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Chebyshev's inequality in `L²` -/
theorem mul_measureReal_lt_norm_le (F : Lp V 2 P) {c : ℝ} (hc : 0 ≤ c) : c ^ 2 * P.real {w | c < ‖F w‖} ≤ ‖F‖ ^ 2 := by
  have hi : Integrable (fun w => ‖F w‖ ^ 2) P := (Lp.memLp F).integrable_norm_pow two_ne_zero
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => sq_nonneg ‖F w‖) hi (c ^ 2)
  have h2 : ∫ w, ‖F w‖ ^ 2 ∂P = ‖F‖ ^ 2 := by
    have := (Lp.memLp F).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    rw [Lp.norm_def, this, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
    norm_num
  rw [h2] at h1
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun w hw => ?_) (sq_nonneg c)) h1
  exact pow_le_pow_left₀ hc (le_of_lt hw) 2

/-- `‖X − A‖₂ ≤ ‖1_E X‖₂ + ‖1_E A‖₂` when `X = A` outside `E` -/
theorem norm_sub_le_of_eq_off {E : Set Ω} (hE : MeasurableSet E) {X A : Lp V 2 P} (h : ∀ᵐ w ∂P, w ∉ E → A w = X w) {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (hA : ∀ᵐ w ∂P, ‖A w‖ ≤ a) (hX : eLpNorm (E.indicator X) 2 P ≤ ENNReal.ofReal b) (hP : P.real E ≤ θ ^ 2) : ‖X - A‖ ≤ b + a * θ := by
  have mX := (Lp.aestronglyMeasurable X).indicator hE
  have mA := (Lp.aestronglyMeasurable A).indicator hE
  have h1 : eLpNorm (E.indicator A) 2 P ≤ ENNReal.ofReal (a * θ) := by
    refine (eLpNorm_mono_ae (g := E.indicator fun _ => a) mA ?_).trans ?_
    · filter_upwards [hA] with w hw
      by_cases hwE : w ∈ E
      · rw [indicator_of_mem hwE, indicator_of_mem hwE, Real.norm_of_nonneg ha]; exact hw
      · rw [indicator_of_notMem hwE, indicator_of_notMem hwE, norm_zero, norm_zero]
    · rw [eLpNorm_indicator_const hE.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top, ENNReal.ofReal_mul ha, Real.enorm_eq_ofReal ha]
      gcongr
      rw [← ofReal_measureReal, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_left hθ).2 hP
  have h2 : (X - A : Lp V 2 P) =ᵐ[P] E.indicator X - E.indicator A := by
    filter_upwards [Lp.coeFn_sub X A, h] with w a1 a2
    rw [a1, Pi.sub_apply, Pi.sub_apply]
    by_cases hwE : w ∈ E
    · rw [indicator_of_mem hwE, indicator_of_mem hwE]
    · rw [indicator_of_notMem hwE, indicator_of_notMem hwE, a2 hwE, sub_self, sub_self]
  rw [Lp.norm_def, eLpNorm_congr_ae h2]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((eLpNorm_sub_le (by norm_num)).trans ?_)
  rw [ENNReal.ofReal_add hb (by positivity)]
  exact add_le_add hX h1

end lp

variable {J e e' : ℕ} [NeZero J]

/-- inside, the positions have norm at most `4L` -/
theorem Setup.Inside.norm_le {D : Setup J e e'} {t L : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hL : 2 * D.size 1 ≤ L) {l : (Fin D.S.n × Fin D.S'.n) × ℝ}
    {z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')} (h : D.Inside t L l z) : ‖z‖ ≤ 4 * L := by
  have h2 : ‖z‖ ≤ ‖blocks z‖ + |lastCoord z| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : ‖z‖ ^ 2 = ‖blocks z‖ ^ 2 + lastCoord z ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [blocks, lastCoord]
    rw [this, ← sq_abs (lastCoord z)]
    nlinarith [mul_nonneg (norm_nonneg (blocks z)) (abs_nonneg (lastCoord z))]
  have h3 : t ^ (17 / 4 : ℝ) ≤ 1 := Real.rpow_le_one h0.le h1 (by norm_num)
  have h4 : ‖joinE (D.S.x l.1.1) (D.S'.x l.1.2)‖ ≤ 2 * D.size 1 := by
    have a1 := (D.le_size 1).2.1 l.1.1
    have a2 := (D.le_size 1).2.2 l.1.2
    rw [max_self] at a1 a2
    linarith [norm_joinE_le (D.S.x l.1.1) (D.S'.x l.1.2)]
  have h5 := norm_sub_norm_le (blocks z) (joinE (D.S.x l.1.1) (D.S'.x l.1.2))
  linarith [h.1, h.2, D.size_pos 1]

theorem Setup.norm_goal_le (D : Setup J e e') {L : ℝ} (hL : 0 ≤ L) (l : (Fin D.S.n × Fin D.S'.n) × ℝ) : ‖D.goal L l‖ ≤ 2 * D.size 1 + L := by
  have a1 := (D.le_size 1).2.1 l.1.1
  have a2 := (D.le_size 1).2.2 l.1.2
  rw [max_self] at a1 a2
  refine (norm_joint_le _ _ _).trans ?_
  linarith [abs_clip_le hL l.2]

theorem norm_blockOne_le_joinE {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (z : Joint ι₁ ι₂) (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) :
    ‖blockOne z - x‖ ≤ ‖blocks z - joinE x y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- the first estimate: the change of the law and of the target, l. 18673–18688, as a function of `t` -/
theorem eventually_square_root_le (C K : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y, 0 ≤ y → y ≤ 2 * t ^ 400 + |K| * t ^ 424 + 2 * t ^ 849 + t ^ 30000 →
    |C| * t ^ (-(1 / 4) : ℝ) * √y ≤ t ^ 50 / 2 := by
  have h1 : Tendsto (fun t : ℝ => 2 * |C| * √(5 + |K|) * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 2 * |C| * √(5 + |K|) * t) (𝓝 0) (𝓝 (2 * |C| * √(5 + |K|) * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (Iic_mem_nhds one_pos), self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos)] with t ht h0 ht1 y hy0 hy
  have h0 : 0 < t := h0
  have ht1 : t ≤ 1 := ht1
  have pw : ∀ {m n : ℕ}, m ≤ n → t ^ n ≤ t ^ m := fun h => pow_le_pow_of_le_one h0.le ht1 h
  have h2 : y ≤ (√(5 + |K|) * t ^ 200) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    have a1 := mul_le_mul_of_nonneg_left (pw (show 400 ≤ 424 by norm_num)) (abs_nonneg K)
    have a2 := pw (show 400 ≤ 849 by norm_num)
    have a3 := pw (show 400 ≤ 30000 by norm_num)
    norm_num
    linarith
  have h3 : √y ≤ √(5 + |K|) * t ^ 200 := Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
  have h4 : t ^ (-(1 / 4) : ℝ) * t ≤ 1 := by
    rw [← Real.rpow_add_one h0.ne']
    exact Real.rpow_le_one h0.le ht1 (by norm_num)
  calc |C| * t ^ (-(1 / 4) : ℝ) * √y ≤ |C| * t ^ (-(1 / 4) : ℝ) * (√(5 + |K|) * t ^ 200) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * |C| * √(5 + |K|) * t) * (t ^ (-(1 / 4) : ℝ) * t) * t ^ 198 / 2 := by ring
    _ ≤ 1 * 1 * t ^ 198 / 2 := by
        have h5 : (2 * |C| * √(5 + |K|) * t) * (t ^ (-(1 / 4) : ℝ) * t) ≤ 1 * 1 := mul_le_mul ht h4 (by positivity) zero_le_one
        have h6 : 0 ≤ t ^ 198 := by positivity
        linarith [mul_le_mul_of_nonneg_right h5 h6]
    _ ≤ t ^ 50 / 2 := by linarith [pw (show 50 ≤ 198 by norm_num)]

/-- the choice of `h₀`, l. 18696 -/
theorem exists_step_bound {C G r : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hr : 0 < r) (b : ℝ) (hb : 0 ≤ b) : ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ y, 0 ≤ y → y ≤ h₀ * G →
    C * y + C * b * √y ≤ r := by
  set M := C * (1 + b) + 1 with hM
  have M0 : 0 < M := by positivity
  set m := min 1 ((r / M) ^ 2) with hm
  have m0 : 0 < m := lt_min one_pos (by positivity)
  have hG0 : 0 < G := by linarith
  refine ⟨m / G, by positivity, (div_le_one hG0).2 ((min_le_left _ _).trans hG), fun y hy0 hy => ?_⟩
  rw [div_mul_cancel₀ _ hG0.ne'] at hy
  have h1 : √y ≤ r / M := Real.sqrt_le_iff.2 ⟨by positivity, hy.trans (min_le_right _ _)⟩
  have h2 : y ≤ √y := Real.le_sqrt_of_sq_le (by nlinarith [hy.trans (min_le_left _ _)])
  have h3 : M * √y ≤ r := by rw [mul_comm]; exact (le_div_iff₀ M0).1 h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hC, Real.sqrt_nonneg y]

end SGF.EndText
