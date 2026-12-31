module
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.Characteristic
import SinkhornGradientFlow.Nested.LinearizedComparison

/-! # Two solutions for two close targets

Manuscript, l. 18498–18512, (ng:eq:tiny): the change of the target is a residual of size `t^14000`, and the one-sided Lipschitz bound
of the drift costs the factor `t^{-5513}` over the time `(A+D)/t`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem log_one_div_le {t : ℝ} (h0 : 0 < t) : Real.log (1 / t) ≤ t⁻¹ := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / t by positivity)
  rw [← one_div]; linarith

theorem sqrt_log_one_div_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : √(Real.log (1 / t)) ≤ t⁻¹ := by
  have h2 : 1 ≤ t⁻¹ := (one_le_inv₀ h0).2 h1
  refine Real.sqrt_le_left (by positivity) |>.2 ((log_one_div_le h0).trans ?_)
  nlinarith

/-- the change of the drift under a change of the target -/
theorem norm_drift_sub_le_pow {K t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {ε : Coeff} (hε : ε.1 = t⁻¹) {p p' : PTwo V}
    (hp : IsStronglyLogConcave 0.91 p) (hd : dist p' p ≤ t ^ 30000) (Y : Lp V 2 P) (hY : ‖Y‖ ≤ K * √(Real.log (1 / t))) :
    ‖drift ε p' Y - drift ε p Y‖ ≤ (1 + √(5 * |K|)) * t ^ 15000 := by
  have h2 := norm_drift_target_sub_le (ε := ε) (by norm_num) hp p' Y
  have hY' : ‖Y‖ ≤ |K| * t⁻¹ := hY.trans (mul_le_mul (le_abs_self K) (sqrt_log_one_div_le h0 h1) (Real.sqrt_nonneg _) (abs_nonneg _))
  have h3 : 4 * ‖Y‖ * dist p' p / (0.91 * ε.1) ≤ 5 * |K| * (t ^ 15000) ^ 2 := by
    rw [hε, div_le_iff₀ (by positivity), ← pow_mul]
    calc 4 * ‖Y‖ * dist p' p ≤ 4 * (|K| * t⁻¹) * t ^ 30000 := by gcongr
      _ ≤ _ := by
        have : 0 ≤ |K| * t⁻¹ * t ^ 30000 := by positivity
        norm_num
        linarith
  have h4 : √(4 * ‖Y‖ * dist p' p / (0.91 * ε.1)) ≤ √(5 * |K|) * t ^ 15000 := by
    refine (Real.sqrt_le_sqrt h3).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h5 : t ^ 30000 ≤ t ^ 15000 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  linarith

/-- **l. 18498–18512, (ng:eq:tiny)**: the solutions for `p̃` and `p` from two close initial
positions stay within `t^1000` during `(A+D)/t` units of physical time -/
theorem tiny_distance {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p p' : PTwo V,
      IsStronglyLogConcave 0.91 p → IsStronglyLogConcave 0.91 p' → dist p' p ≤ t ^ 30000 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Xb : ℝ → Lp V 2 P),
        IsCharacteristicCurve (fun _ => ε) p' X → IsCharacteristicCurve (fun _ => ε) p Xb →
        ‖X 0 - Xb 0‖ ≤ K * (t ^ 6860 + t ^ 50000) →
        (∀ u ∈ Icc 0 ((timeA t + timeD t) / t), ‖Xb u‖ ≤ K * √(Real.log (1 / t))) →
        ∀ u ∈ Icc 0 ((timeA t + timeD t) / t),
          eLpNorm (fun w => ε.1 • (velocity ε (lawOf (Xb u)) p' (Xb u w) - velocity ε (lawOf (Xb u)) p (Xb u w))) 2 P ≤
            ENNReal.ofReal (t ^ 14000) ∧
          ‖X u - Xb u‖ ≤ t ^ 1000 := by
  filter_upwards [eventually_const_mul_pow_le (1 + √(5 * |K|)) (show 14001 < 15000 by norm_num),
    eventually_const_mul_pow_le (2 * |K| + 5016) (show 1000 < 1347 by norm_num), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos)]
    with t e1 e2 h0 h1 ε hε p p' hp hp' hd Ω _ P _ X Xb hX hXb hi hb
  have h0 : 0 < t := h0
  have h1 : t ≤ 1 := h1
  set T := (timeA t + timeD t) / t with hT
  set L := Real.log (1 / t) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_div h0).2 h1)
  have hTL : T = 5016 * L / t := by rw [hT, timeA, timeD]; ring
  have hT0 : 0 ≤ T := by rw [hTL]; positivity
  have hr : ∀ u ∈ Icc 0 T, ‖drift ε p' (Xb u) - drift ε p (Xb u)‖ ≤ t ^ 14001 := fun u hu =>
    (norm_drift_sub_le_pow h0 h1 hε hp hd (Xb u) (hb u hu)).trans e1
  have dX : ∀ u ∈ Ico 0 T, HasDerivWithinAt X (drift ε p' (X u)) (Ici u) u := fun u hu =>
    (hX.hasDerivWithinAt continuous_const hu.1).mono (Ici_subset_Ici.2 hu.1)
  have dXb : ∀ u ∈ Ico 0 T, HasDerivWithinAt Xb (drift ε p (Xb u)) (Ici u) u := fun u hu =>
    (hXb.hasDerivWithinAt continuous_const hu.1).mono (Ici_subset_Ici.2 hu.1)
  have hε0 := ε.2
  have key := SGF.Lin.norm_sub_le_of_residual (X := X) (Z := Xb) (T := T) (K := (0.91 * ε.1)⁻¹) (r := fun _ => t ^ 14001) (by positivity)
    continuousOn_const (fun _ _ => by positivity) (hX.continuousOn.mono Icc_subset_Ici_self) (hXb.continuousOn.mono Icc_subset_Ici_self) dX dXb
    (fun u hu => by
      have h2 := inner_sub_drift_sub_le ε (by norm_num) hp' (X u) (Xb u)
      have h3 := (real_inner_le_norm (X u - Xb u) (drift ε p' (Xb u) - drift ε p (Xb u))).trans
        (mul_le_mul_of_nonneg_left (hr u ⟨hu.1, hu.2.le⟩) (norm_nonneg _))
      have h4 : drift ε p' (X u) - drift ε p (Xb u) = (drift ε p' (X u) - drift ε p' (Xb u)) + (drift ε p' (Xb u) - drift ε p (Xb u)) := by abel
      rw [h4, inner_add_right]
      linarith)
  intro u hu
  refine ⟨?_, (key u hu).trans (le_trans ?_ e2)⟩
  · have mXb := measurePreserving_lawOf (Xb u)
    have h2 : (fun w => ε.1 • (velocity ε (lawOf (Xb u)) p' (Xb u w) - velocity ε (lawOf (Xb u)) p (Xb u w))) =ᵐ[P]
        ε.1 • ⇑(drift ε p' (Xb u) - drift ε p (Xb u)) := by
      filter_upwards [Lp.coeFn_sub (drift ε p' (Xb u)) (drift ε p (Xb u)), coeFn_drift ε p' (Xb u), coeFn_drift ε p (Xb u)] with w a1 a2 a3
      rw [Pi.smul_apply, a1, Pi.sub_apply, a2, a3]
    rw [eLpNorm_congr_ae h2, eLpNorm_const_smul, Real.eNorm_of_nonneg hε0.le, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def,
      ← ENNReal.ofReal_mul hε0.le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hr u hu) hε0.le).trans_eq ?_)
    rw [hε, show 14001 = 14000 + 1 by norm_num, pow_succ]
    field_simp
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h3 : Real.exp ((0.91 * ε.1)⁻¹ * T) ≤ (t ^ 5513)⁻¹ := by
      rw [← exp_neg_mul_log h0, ← Real.exp_neg, neg_neg, hε, hTL]
      refine Real.exp_le_exp.2 ?_
      have : (0.91 * t⁻¹)⁻¹ * (5016 * L / t) = 5016 / 0.91 * L := by field_simp
      rw [this]
      push_cast
      nlinarith
    have h4 : T * t ^ 14001 ≤ 5016 * t ^ 6860 := by
      calc T * t ^ 14001 = 5016 * L * t ^ 14000 := by rw [hTL, show 14001 = 14000 + 1 by norm_num, pow_succ]; field_simp
        _ ≤ 5016 * t⁻¹ * t ^ 14000 := by gcongr; exact log_one_div_le h0
        _ = 5016 * t ^ 13999 := by rw [show 14000 = 13999 + 1 by norm_num, pow_succ]; field_simp
        _ ≤ _ := by gcongr ?_ * ?_; exact pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have h5 : ‖X 0 - Xb 0‖ ≤ 2 * |K| * t ^ 6860 := by
      have h6 : t ^ 50000 ≤ t ^ 6860 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
      calc _ ≤ K * (t ^ 6860 + t ^ 50000) := hi
        _ ≤ |K| * (t ^ 6860 + t ^ 6860) := by gcongr; exact le_abs_self K
        _ = _ := by ring
    calc _ ≤ (t ^ 5513)⁻¹ * ((2 * |K| + 5016) * t ^ 6860) := by gcongr; linarith
      _ = _ := by rw [show 6860 = 1347 + 5513 by norm_num, pow_add]; field_simp

end SGF.EndText
