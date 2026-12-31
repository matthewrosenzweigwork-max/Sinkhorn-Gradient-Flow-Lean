module
public import SinkhornGradientFlow.Scales.Thirds

/-! # (sc:thirds) and (sc:endorders)

Manuscript, lines 12789 and 12897–12918. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem third_pos (y : ℝ) : 0 < lineDensity U y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (h.density_pos y) _

theorem continuous_third : Continuous fun y => lineDensity U y ^ (1 / 3 : ℝ) := h.continuous_density.rpow_const fun _ => Or.inr (by norm_num)

/-- the integral of `p^{1/3}` over the line -/
theorem third_line : Integrable (fun y => lineDensity U y ^ (1 / 3 : ℝ)) ∧ Real.exp (-6) ≤ ∫ y, lineDensity U y ^ (1 / 3 : ℝ) ∧
    ∫ y, lineDensity U y ^ (1 / 3 : ℝ) ≤ Real.exp 6 := by
  have up {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) : IntegrableOn (fun z => lineDensity U z ^ (1 / 3 : ℝ)) (Ioi (mode U)) ∧
      ∫ y in Ioi (mode U), lineDensity U y ^ (1 / 3 : ℝ) ≤ 12 ∧ Real.exp (-6) ≤ ∫ y in Ioi (mode U), lineDensity U y ^ (1 / 3 : ℝ) := by
    obtain ⟨g1, g2, g3⟩ := h.tail_rpow (α := 1 / 3) (by norm_num) le_rfl (le_refl (mode U))
    simp only [Real.rpow_zero, one_mul, zero_add, Real.rpow_one, Real.Gamma_one, h.deriv_mode, add_zero, div_one, mul_one] at g1 g2 g3
    norm_num at g2 g3 g1 ⊢
    obtain ⟨d1, d2⟩ := h.density_mode
    have t1 : lineDensity U (mode U) ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (h.density_pos _).le d2 (by norm_num)
    have t2 : 1 / 4 ≤ lineDensity U (mode U) ^ (1 / 3 : ℝ) := by
      calc (1 / 4 : ℝ) = (1 / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ _ := by gcongr
    refine ⟨g1, g2.trans ?_, le_trans ?_ g3⟩
    · have : Real.exp (1 / 3) ≤ 3 := (Real.exp_le_exp.2 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
      nlinarith [h.third_pos (mode U)]
    · have e : Real.exp (-6) = Real.exp (-4) * (Real.exp 2)⁻¹ := by rw [← Real.exp_neg, ← Real.exp_add]; norm_num
      have k := Real.add_one_le_exp (2 : ℝ)
      have : (Real.exp 2)⁻¹ ≤ 3 * (1 / 4) := by rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      rw [e]
      calc _ ≤ Real.exp (-4) * (3 * (1 / 4)) := by gcongr
        _ ≤ Real.exp (-4) * (3 * lineDensity U (mode U) ^ (1 / 3 : ℝ)) := by gcongr
        _ = _ := by ring
  obtain ⟨a1, a2, a3⟩ := up h
  obtain ⟨p', e, h'⟩ := h.exists_neg
  obtain ⟨b1, b2, -⟩ := up h'
  rw [h.mode_neg h'] at b1 b2
  simp only [lineDensity_neg] at b1 b2
  rw [integral_comp_neg_Ioi (-mode U) fun y => lineDensity U y ^ (1 / 3 : ℝ), neg_neg] at b2
  have b1' : IntegrableOn (fun y => lineDensity U y ^ (1 / 3 : ℝ)) (Iic (mode U)) := by
    have := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 b1
    have k := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun y => lineDensity U y ^ (1 / 3 : ℝ)) (s := Iic (mode U))
    refine k.1 (this.congr_set_ae ?_)
    refine Eventually.of_forall fun y => ?_
    change (-y ≤ mode U) ↔ (-mode U ≤ y)
    exact neg_le
  have hi : Integrable fun y => lineDensity U y ^ (1 / 3 : ℝ) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := mode U)]; exact b1'.union a1
  have hsum := intervalIntegral.integral_Iic_add_Ioi b1' a1
  have hpos : 0 ≤ ∫ y in Iic (mode U), lineDensity U y ^ (1 / 3 : ℝ) := integral_nonneg fun y => (h.third_pos y).le
  have k6 := Real.add_one_le_exp (3 : ℝ)
  have e6 : Real.exp 6 = Real.exp 3 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have e3 : (8 : ℝ) ≤ Real.exp 3 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [e]; nlinarith [mul_le_mul this.le this.le (by norm_num) (by linarith)]
  refine ⟨hi, by linarith, ?_⟩
  rw [e6]; nlinarith

/-- the integral of `p^{1/3}` over the cells of a partition -/
theorem sum_third {n : ℕ} {z : ℕ → EReal} (hz : IsPartition ⊥ ⊤ n z) :
    ∑ j ∈ Finset.range n, ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) = ∫ y, lineDensity U y ^ (1 / 3 : ℝ) := by
  set F : ℝ → ℝ := fun y => lineDensity U y ^ (1 / 3 : ℝ) / lineDensity U y with hF
  have e (y : ℝ) : F y * lineDensity U y = lineDensity U y ^ (1 / 3 : ℝ) := div_mul_cancel₀ _ (h.density_pos y).ne'
  have hi : Integrable F p.meas := (h.potential.integrable_density_iff F).2 (by simp only [e]; exact h.third_line.1)
  have k := h.potential.sum_setIntegral_cell hi hz
  have k1 (a b : EReal) : ∫ y in cell a b, F y ∂p.meas = ∫ y in cell a b, lineDensity U y ^ (1 / 3 : ℝ) := by
    rw [h.potential.setIntegral_density (measurableSet_cell _ _)]; simp only [e]
  simp only [k1] at k
  rw [k, show cell ⊥ ⊤ = univ by ext; simp [cell], Measure.restrict_univ]

/-- the integral of `p^{1/3}` over a short cell against its size -/
theorem third_cell {B u v : ℝ} (huv : u < v) (hδ : v - u ≤ 1) (hosc : ∀ y ∈ Icc u v, (1 + |deriv U y|) * (v - u) ≤ B) :
    (Real.exp B)⁻¹ * scaledSize U u v ≤ ∫ y in cell u v, lineDensity U y ^ (1 / 3 : ℝ) ∧
      ∫ y in cell u v, lineDensity U y ^ (1 / 3 : ℝ) ≤ Real.exp B * scaledSize U u v := by
  have hc := h.continuous_third
  have hB : 1 ≤ Real.exp B := by
    refine Real.one_le_exp (le_trans ?_ (hosc u (left_mem_Icc.2 huv.le)))
    have := sub_pos.2 huv; positivity
  have hm : (u + v) / 2 ∈ Icc u v := ⟨by linarith, by linarith⟩
  have rp (x y : ℝ) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) : lineDensity U y ^ (1 / 3 : ℝ) ≤ Real.exp B * lineDensity U x ^ (1 / 3 : ℝ) := by
    calc _ ≤ (Real.exp B * lineDensity U x) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (h.density_pos _).le (h.density_ratio hδ hosc hx hy).2 (by norm_num)
      _ = Real.exp B ^ (1 / 3 : ℝ) * lineDensity U x ^ (1 / 3 : ℝ) := Real.mul_rpow (Real.exp_pos _).le (h.density_pos _).le
      _ ≤ _ := by
        gcongr
        · exact (h.third_pos x).le
        · calc _ ≤ Real.exp B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
            _ = _ := Real.rpow_one _
  rw [cell_coe, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv.le]
  have e (c : ℝ) : ∫ _ in u..v, c = (v - u) * c := by rw [intervalIntegral.integral_const, smul_eq_mul]
  constructor
  · rw [inv_mul_le_iff₀ (Real.exp_pos _), scaledSize, ← e, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on huv.le (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => rp y _ hy hm
  · rw [scaledSize, mul_left_comm, ← e]
    exact intervalIntegral.integral_mono_on huv.le (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp) fun y hy => rp _ y hm hy

/-- the integral of `p^{1/3}` over a tail above the mode -/
theorem third_tail {y : ℝ} (hy : mode U ≤ y) : Real.exp (-4) * (lineDensity U y ^ (1 / 3 : ℝ) / (1 + deriv U y)) ≤ ∫ z in Ioi y, lineDensity U z ^ (1 / 3 : ℝ) ∧
    ∫ z in Ioi y, lineDensity U z ^ (1 / 3 : ℝ) ≤ Real.exp 3 * (lineDensity U y ^ (1 / 3 : ℝ) / (1 + deriv U y)) := by
  obtain ⟨-, g2, g3⟩ := h.tail_rpow (α := 1 / 3) (by norm_num) le_rfl hy
  have ha := h.deriv_nonneg hy
  have hq : 0 ≤ lineDensity U y ^ (1 / 3 : ℝ) / (1 + deriv U y) := div_nonneg (h.third_pos y).le (by linarith)
  simp only [Real.rpow_zero, one_mul, zero_add, Real.rpow_one, Real.Gamma_one, mul_one] at g2 g3
  norm_num at g2 g3 hq ⊢
  refine ⟨le_trans ?_ g3, g2.trans ?_⟩
  · gcongr; linarith [Real.exp_pos (-4)]
  · gcongr
    have e : Real.exp 3 = Real.exp (1 / 3) * Real.exp (8 / 3) := by rw [← Real.exp_add]; norm_num
    rw [e, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by norm_num; linarith [Real.add_one_le_exp (8 / 3 : ℝ)]) (Real.exp_pos _).le

end IsRankTarget

theorem mul_abs_log_le {K a b c₀ : ℝ} (ha : 0 < a) (h : |Real.log a - c₀| ≤ K) (e : b = Real.exp c₀) : (Real.exp K)⁻¹ * b ≤ a ∧ a ≤ Real.exp K * b := by
  have := abs_le.1 h
  rw [e, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  constructor
  · calc _ ≤ Real.exp (Real.log a) := Real.exp_le_exp.2 (by linarith)
      _ = a := Real.exp_log ha
  · calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **(sc:thirds)**, line 12789: for all large `n`, uniformly in the target, every cell of the optimal partition of the line
carries a share of `∫ p^{1/3}` of the order of `1/n` -/
theorem thirds : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ j < n, C⁻¹ / n ≤ ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ∧
      ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ≤ C / n := by
  obtain ⟨N₀, hN3, hN⟩ := exists_cellosc one_pos
  obtain ⟨K, hK, hchain⟩ := finite_chain
  set M := Real.exp K * Real.exp 60 with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (Real.one_le_exp hK) (Real.one_le_exp (by norm_num))
  refine ⟨M ^ 2 * Real.exp 6, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (Real.one_le_exp (by norm_num)), N₀, fun U p h n hn z hzo => ?_⟩
  have hn3 : 3 ≤ n := hN3.trans hn
  have hz := h.potential.optimal_isLloyd bot_lt_top hzo
  obtain ⟨o1, o2, hs⟩ := hN U p h n hn z hz
  have hs' : ShortCells U n z := hs
  obtain ⟨c₀, hc₀⟩ := hchain U p h n z hn3 hz hs' o1 o2
  set J := Real.exp c₀ with hJ
  have hJ0 : 0 < J := Real.exp_pos _
  have fin (j : ℕ) (h0 : 0 < j) (hj : j + 1 < n) : (Real.exp K)⁻¹ * J ≤ scaledSizeAt U z j ∧ scaledSizeAt U z j ≤ Real.exp K * J :=
    mul_abs_log_le (h.scaledSize_pos (hs j h0 hj).1) (hc₀ j h0 hj) rfl
  -- the upper terminal cell, for any target
  have term {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ n z) (hs : ShortCells U n z)
      (o2 : mode U + 4 ≤ realCut z (n - 1)) :
      Real.exp (-60) * scaledSizeAt U z (n - 2) ≤ ∫ y in Ioi (realCut z (n - 1)), lineDensity U y ^ (1 / 3 : ℝ) ∧
      ∫ y in Ioi (realCut z (n - 1)), lineDensity U y ^ (1 / 3 : ℝ) ≤ Real.exp 60 * scaledSizeAt U z (n - 2) := by
    obtain ⟨a1, a2, a3⟩ := hs (n - 2) (by omega) (by omega)
    have hZ : mode U ≤ realCut z (n - 1) := by linarith
    have l1 := h.le_length_last hz hn3 hZ
    have l2 := (h.length_right hz hn3 (by omega : 0 < n - 2) (by omega) (by rw [show n - 2 + 1 = n - 1 by omega] at a2; linarith)).2
    obtain ⟨t1, t2⟩ := h.third_tail hZ
    rw [scaledSizeAt, scaledSize]
    rw [show n - 2 + 1 = n - 1 by omega] at a1 a2 a3 l2 ⊢
    set Z := realCut z (n - 1)
    set Y := realCut z (n - 2)
    set b := deriv U Z
    have hb : 0 ≤ b := h.deriv_nonneg hZ
    have hmid : (Y + Z) / 2 ∈ Icc Y Z := ⟨by linarith, by linarith⟩
    have hZZ : Z ∈ Icc Y Z := right_mem_Icc.2 a1.le
    have r (x y : ℝ) (hx : x ∈ Icc Y Z) (hy : y ∈ Icc Y Z) : lineDensity U y ^ (1 / 3 : ℝ) ≤ Real.exp 50 * lineDensity U x ^ (1 / 3 : ℝ) := by
      calc _ ≤ (Real.exp 50 * lineDensity U x) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (h.density_pos _).le (h.density_ratio a2 a3 hx hy).2 (by norm_num)
        _ = Real.exp 50 ^ (1 / 3 : ℝ) * lineDensity U x ^ (1 / 3 : ℝ) := Real.mul_rpow (Real.exp_pos _).le (h.density_pos _).le
        _ ≤ _ := by
          gcongr
          · exact (h.third_pos x).le
          · calc _ ≤ Real.exp 50 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by norm_num)) (by norm_num)
              _ = _ := Real.rpow_one _
    have r1 := r Z ((Y + Z) / 2) hZZ hmid
    have r2 := r ((Y + Z) / 2) Z hmid hZZ
    set P := lineDensity U Z ^ (1 / 3 : ℝ)
    set Q := lineDensity U ((Y + Z) / 2) ^ (1 / 3 : ℝ)
    have hP : 0 < P := h.third_pos _
    have hQ : 0 < Q := h.third_pos _
    have hδ : 0 < Z - Y := sub_pos.2 a1
    have e2 := Real.add_one_le_exp (1 : ℝ)
    have q1 : (Z - Y) ≤ 2 * Real.exp 3 / (1 + b) := by rw [le_div_iff₀ (by positivity)]; linarith
    have q2 : Real.exp (-3) / 2 / (1 + b) ≤ Z - Y := by rw [div_le_iff₀ (by positivity)]; linarith
    constructor
    · refine le_trans ?_ t1
      calc Real.exp (-60) * ((Z - Y) * Q) ≤ Real.exp (-60) * (2 * Real.exp 3 / (1 + b) * (Real.exp 50 * P)) := by gcongr
        _ = 2 * (Real.exp (-60) * Real.exp 3 * Real.exp 50) * (P / (1 + b)) := by ring
        _ ≤ Real.exp 1 * (Real.exp (-60) * Real.exp 3 * Real.exp 50) * (P / (1 + b)) := by gcongr; linarith
        _ = Real.exp (-6) * (P / (1 + b)) := by simp only [← Real.exp_add]; norm_num
        _ ≤ _ := by gcongr; norm_num
    · refine t2.trans ?_
      calc Real.exp 3 * (P / (1 + b)) ≤ Real.exp 3 * (Real.exp 50 * Q / (1 + b)) := by gcongr
        _ = 2 * (Real.exp 3 * Real.exp 50 * Real.exp 3) * (Real.exp (-3) / 2 / (1 + b) * Q) := by
            have : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
            field_simp; linear_combination -this
        _ ≤ Real.exp 1 * (Real.exp 3 * Real.exp 50 * Real.exp 3) * ((Z - Y) * Q) := by gcongr; linarith
        _ = Real.exp 57 * ((Z - Y) * Q) := by simp only [← Real.exp_add]; norm_num
        _ ≤ _ := by gcongr; norm_num
  have all (j : ℕ) (hj : j < n) : M⁻¹ * J ≤ ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ∧
      ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ) ≤ M * J := by
    have e60 : Real.exp (-60) = (Real.exp 60)⁻¹ := Real.exp_neg 60
    have conc (I s : ℝ) (h1 : Real.exp (-60) * s ≤ I) (h2 : I ≤ Real.exp 60 * s) (h3 : (Real.exp K)⁻¹ * J ≤ s) (h4 : s ≤ Real.exp K * J) :
        M⁻¹ * J ≤ I ∧ I ≤ M * J := by
      constructor
      · refine le_trans ?_ h1
        rw [hM, e60, mul_inv]
        calc _ = (Real.exp 60)⁻¹ * ((Real.exp K)⁻¹ * J) := by ring
          _ ≤ _ := by gcongr
      · refine h2.trans ?_
        rw [hM]
        calc _ ≤ Real.exp 60 * (Real.exp K * J) := by gcongr
          _ = _ := by ring
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · obtain ⟨p', e, h'⟩ := h.exists_neg
      have hz' := IsLloyd.neg e hz
      simp only [EReal.neg_top, EReal.neg_bot] at hz'
      have k := term h' hz' hs'.neg (by rw [h.mode_neg h', realCut_neg, show n - (n - 1) = 1 by omega]; linarith)
      simp only [lineDensity_neg] at k
      rw [scaledSizeAt, realCut_neg, realCut_neg, realCut_neg, show n - (n - 2 + 1) = 1 by omega, show n - (n - 2) = 2 by omega,
        show n - (n - 1) = 1 by omega, scaledSize_neg, integral_comp_neg_Ioi (-realCut z 1) fun y => lineDensity U y ^ (1 / 3 : ℝ), neg_neg,
        integral_Iic_eq_integral_Iio, ← cell_bot_coe] at k
      rw [hz.1, zero_add, coe_realCut hz one_pos (by omega)]
      exact conc _ _ k.1 k.2 (fin 1 one_pos (by omega)).1 (fin 1 one_pos (by omega)).2
    · rcases Nat.lt_or_ge (j + 1) n with h1 | h1
      · obtain ⟨a1, a2, a3⟩ := hs j h0 h1
        have k := h.third_cell a1 a2 a3
        rw [coe_realCut hz h0 hj, coe_realCut hz (by omega : 0 < j + 1) h1]
        have hp : 0 < scaledSizeAt U z j := h.scaledSize_pos a1
        refine conc _ _ (le_trans ?_ k.1) (k.2.trans ?_) (fin j h0 h1).1 (fin j h0 h1).2
        · rw [← Real.exp_neg]; change _ ≤ Real.exp (-50) * scaledSizeAt U z j; gcongr; norm_num
        · change Real.exp 50 * scaledSizeAt U z j ≤ _; gcongr; norm_num
      · have e : j = n - 1 := by omega
        have k := term h hz hs' o2
        rw [show j + 1 = n by omega, hz.2.1, e, coe_realCut hz (by omega : 0 < n - 1) (by omega), cell_coe_top]
        exact conc _ _ k.1 k.2 (fin (n - 2) (by omega) (by omega)).1 (fin (n - 2) (by omega) (by omega)).2
  have hsum := h.sum_third hzo.1
  obtain ⟨-, s1, s2⟩ := h.third_line
  rw [← hsum] at s1 s2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have b1 : n * (M⁻¹ * J) ≤ Real.exp 6 := by
    refine le_trans ?_ s2
    have := Finset.card_nsmul_le_sum (Finset.range n) (fun j => ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ)) (M⁻¹ * J)
      fun j hj => (all j (Finset.mem_range.1 hj)).1
    simpa using this
  have b2 : Real.exp (-6) ≤ n * (M * J) := by
    refine s1.trans ?_
    have := Finset.sum_le_card_nsmul (Finset.range n) (fun j => ∫ y in cell (z j) (z (j + 1)), lineDensity U y ^ (1 / 3 : ℝ)) (M * J)
      fun j hj => (all j (Finset.mem_range.1 hj)).2
    simpa using this
  have hM0 : 0 < M := by linarith
  have J1 : J ≤ M * Real.exp 6 / n := by
    rw [le_div_iff₀ hn0]
    calc J * n = M * (n * (M⁻¹ * J)) := by field_simp
      _ ≤ _ := by gcongr
  have J2 : M⁻¹ * (Real.exp 6)⁻¹ / n ≤ J := by
    rw [div_le_iff₀ hn0, inv_mul_le_iff₀ hM0, ← Real.exp_neg]
    exact b2.trans (le_of_eq (by ring))
  intro j hj
  obtain ⟨c1, c2⟩ := all j hj
  constructor
  · refine le_trans ?_ c1
    calc _ = M⁻¹ * (M⁻¹ * (Real.exp 6)⁻¹ / n) := by rw [mul_inv]; ring
      _ ≤ _ := by gcongr
  · refine c2.trans ?_
    calc _ ≤ M * (M * Real.exp 6 / n) := by gcongr
      _ = _ := by ring

end SGF
