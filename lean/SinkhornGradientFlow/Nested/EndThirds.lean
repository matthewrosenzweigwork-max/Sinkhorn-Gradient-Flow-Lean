module
public import SinkhornGradientFlow.Scales.EndOrders

/-! N280, l. 12901–12919 of the manuscript: the integral of `p^{1/3}` over the two exterior cells and their neighbours, the sign of
`U'` at the exterior cuts, and the two orders that give (sc:endorders). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

variable {U : ℝ → ℝ} {p : PTwo ℝ}

/-- the integral of `p^{1/3}` over a short interval with right end `y` -/
theorem third_near (h : IsRankTarget U p) {v y : ℝ} (d1 : v < y) (d2 : y - v ≤ 1) (d3 : ∀ x ∈ Icc v y, (1 + |deriv U x|) * (y - v) ≤ 50) :
    (y - v) * ((Real.exp 50)⁻¹ * lineDensity U y ^ (1 / 3 : ℝ)) ≤ ∫ x in Ioo v y, lineDensity U x ^ (1 / 3 : ℝ) ∧
      ∫ x in Ioo v y, lineDensity U x ^ (1 / 3 : ℝ) ≤ (y - v) * (Real.exp 50 * lineDensity U y ^ (1 / 3 : ℝ)) := by
  have E1 : 1 ≤ Real.exp 50 := Real.one_le_exp (by norm_num)
  have E0 := Real.exp_pos 50
  have yy : y ∈ Icc v y := right_mem_Icc.2 d1.le
  have key (x x' : ℝ) (hx : x ∈ Icc v y) (hx' : x' ∈ Icc v y) : lineDensity U x' ^ (1 / 3 : ℝ) ≤ Real.exp 50 * lineDensity U x ^ (1 / 3 : ℝ) := by
    calc _ ≤ (Real.exp 50 * lineDensity U x) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (h.density_pos _).le (h.density_ratio d2 d3 hx hx').2 (by norm_num)
      _ = Real.exp 50 ^ (1 / 3 : ℝ) * lineDensity U x ^ (1 / 3 : ℝ) := Real.mul_rpow E0.le (h.density_pos _).le
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (h.third_pos x).le
        calc _ ≤ Real.exp 50 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le E1 (by norm_num)
          _ = _ := Real.rpow_one _
  have cth := h.continuous_third
  have e (c : ℝ) : ∫ _ in v..y, c = (y - v) * c := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le d1.le, ← e, ← e]
  constructor
  · refine intervalIntegral.integral_mono_on d1.le (by simp) (cth.intervalIntegrable _ _) fun x hx => ?_
    rw [inv_mul_le_iff₀ E0]; exact key _ _ hx yy
  · exact intervalIntegral.integral_mono_on d1.le (cth.intervalIntegrable _ _) (by simp) fun x hx => key _ _ yy hx

/-- `-log p(y)` has the order of `U'(y)²` above the mode -/
theorem log_density_order (h : IsRankTarget U p) {y : ℝ} (o2 : mode U + 4 ≤ y) :
    deriv U y ^ 2 / 16 ≤ -Real.log (lineDensity U y) ∧ -Real.log (lineDensity U y) ≤ 5 * deriv U y ^ 2 := by
  obtain ⟨a1, a2⟩ := h.abs_deriv y
  have P0 := h.density_pos y
  have low := Real.log_le_log (by positivity) (h.le_density y)
  have up := Real.log_le_log P0 (h.density_le y)
  have b2 : 2 ≤ deriv U y := by have := (h.deriv_sub (by linarith : mode U ≤ y)).1; rw [h.deriv_mode] at this; linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ y - mode U), abs_of_pos (by linarith : 0 < deriv U y)] at a1 a2
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at low
  rw [Real.log_exp] at up
  have l4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have k1 : (y - mode U) ^ 2 ≤ (2 * deriv U y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have k2 : deriv U y ^ 2 ≤ (2 * (y - mode U)) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
  have k3 : 2 ^ 2 ≤ deriv U y ^ 2 := pow_le_pow_left₀ (by norm_num) b2 2
  constructor <;> linarith

/-- the last cut -/
theorem last_thirds : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀,
    ∀ z : ℕ → EReal, IsLloyd p.meas ⊥ ⊤ n z → ∀ y I J : ℝ, y = realCut z (n - 1) → I = (∫ x in Ioi y, lineDensity U x ^ (1 / 3 : ℝ)) →
        J = (∫ x in Ioo (realCut z (n - 2)) y, lineDensity U x ^ (1 / 3 : ℝ)) →
      0 < deriv U y ∧ C⁻¹ * (lineDensity U y ^ (1 / 3 : ℝ) / |deriv U y|) ≤ I ∧ I ≤ C * (lineDensity U y ^ (1 / 3 : ℝ) / |deriv U y|) ∧
      C⁻¹ * I ≤ J ∧ J ≤ C * I ∧
      C⁻¹ * (|deriv U y| / n) ≤ lineDensity U y ^ (1 / 3 : ℝ) ∧ lineDensity U y ^ (1 / 3 : ℝ) ≤ C * (|deriv U y| / n) ∧
      C⁻¹ * |deriv U y| ^ 2 ≤ -Real.log (lineDensity U y) ∧ -Real.log (lineDensity U y) ≤ C * |deriv U y| ^ 2 := by
  obtain ⟨C, hC, N₁, hN1, hlast⟩ := last_cut_order
  obtain ⟨N₂, hN2, hosc⟩ := exists_cellosc one_pos
  have C0 : 0 < C := by linarith
  set E := Real.exp 50 with hE
  have E1 : 100 ≤ E := by
    have h1 := Real.add_one_le_exp (25 : ℝ)
    have h2 : E = Real.exp 25 * Real.exp 25 := by rw [hE, ← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  clear_value E
  have E0 : 0 < E := by linarith
  have M1 : 1 ≤ C * E ^ 3 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  refine ⟨C * E ^ 3, by positivity, max N₁ N₂, hN1.trans (le_max_left _ _), fun U p h n hn z hz y I J hy hI hJ => ?_⟩
  have hn3 : 3 ≤ n := (hN1.trans (le_max_left _ _)).trans hn
  obtain ⟨o2, k1, k2⟩ := hlast U p h n ((le_max_left _ _).trans hn) z ((h.potential.isLloyd_iff h.strictConvexOn bot_lt_top (by omega)).1 hz)
  obtain ⟨-, -, hc⟩ := hosc U p h n ((le_max_right _ _).trans hn) z hz
  obtain ⟨d1, d2, d3⟩ := hc (n - 2) (by omega) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at d1 d2 d3
  have hm : mode U ≤ realCut z (n - 1) := by linarith
  have l0 := h.le_length_last hz hn3 hm
  rw [← hy] at o2 k1 k2 d1 d2 d3 hm l0
  set v := realCut z (n - 2)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨t1, t2⟩ := h.third_tail hm
  rw [← hI] at t1 t2
  have b2 : 2 ≤ deriv U y := by have := (h.deriv_sub hm).1; rw [h.deriv_mode] at this; linarith
  set b := deriv U y
  have b0 : 0 < b := by linarith
  rw [abs_of_pos b0]
  set q := lineDensity U y ^ (1 / 3 : ℝ) with hq
  have q0 : 0 < q := h.third_pos y
  obtain ⟨J2, J1⟩ := third_near h d1 d2 d3
  rw [← hJ, ← hE] at J1 J2
  -- comparison with `q/b`
  have e3 : Real.exp 3 ≤ E := by rw [hE]; exact Real.exp_le_exp.2 (by norm_num)
  have e4 : E⁻¹ ≤ Real.exp (-4) := by rw [hE, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by norm_num)
  have e5 : 4 * E⁻¹ ≤ Real.exp (-3) := by
    have : Real.exp (-3) = Real.exp 47 * E⁻¹ := by rw [hE, ← Real.exp_neg, ← Real.exp_add]; norm_num
    rw [this]; gcongr; linarith [Real.add_one_le_exp (47 : ℝ)]
  set Q := q / b with hQ
  have Q0 : 0 < Q := by positivity
  have R1 : q / (1 + b) ≤ Q := by rw [hQ]; gcongr; linarith
  have R2 : Q / 2 ≤ q / (1 + b) := by rw [hQ, div_div]; gcongr; linarith
  have I1 : (2 * E)⁻¹ * Q ≤ I := by
    calc _ = E⁻¹ * (Q / 2) := by field_simp
      _ ≤ Real.exp (-4) * (q / (1 + b)) := by gcongr
      _ ≤ I := t1
  have I2 : I ≤ E * Q := t2.trans (by gcongr)
  have I0 : 0 < I := lt_of_lt_of_le (by positivity) I1
  have D1 : (y - v) * b ≤ 50 := by
    have := d3 y (right_mem_Icc.2 d1.le)
    rw [abs_of_pos b0] at this; nlinarith
  have D2 : E⁻¹ ≤ (y - v) * b := by
    have : (1 + b) * (y - v) ≤ 2 * b * (y - v) := by gcongr; linarith
    linarith
  have J2' : (E ^ 2)⁻¹ * Q ≤ J := by
    calc _ = E⁻¹ * E⁻¹ * Q := by field_simp
      _ ≤ E⁻¹ * ((y - v) * b) * Q := by gcongr
      _ = (y - v) * (E⁻¹ * q) := by rw [hQ]; field_simp
      _ ≤ J := J2
  have weak {a x : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (h1 : a ≤ C * E ^ 3) : (C * E ^ 3)⁻¹ * x ≤ a⁻¹ * x ∧ a * x ≤ C * E ^ 3 * x := by constructor <;> gcongr
  have E2 : E ≤ C * E ^ 3 := by
    calc E ≤ E ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
  have E22 : 2 * E ≤ C * E ^ 3 := by
    calc 2 * E ≤ E * E := by gcongr; linarith
      _ ≤ E ^ 3 := by rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
  have E3 : 2 ≤ E ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : 1 ≤ E) (by norm_num : 3 ≠ 0))
  have E33 : E ^ 3 ≤ C * E ^ 3 := le_mul_of_one_le_left (by positivity) hC
  obtain ⟨l4, l3⟩ := log_density_order h o2
  refine ⟨b0, (weak Q0.le (by positivity) E22).1.trans I1, I2.trans (weak Q0.le E0 E2).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (weak I0.le (by positivity : 0 < E ^ 3) E33).1.trans ?_
    calc _ ≤ (E ^ 3)⁻¹ * (E * Q) := by gcongr
      _ = (E ^ 2)⁻¹ * Q := by field_simp
      _ ≤ J := J2'
  · refine le_trans ?_ (weak I0.le (by positivity : 0 < E ^ 3) E33).2
    have k : J ≤ 50 * E * Q := by
      calc _ ≤ (y - v) * (E * q) := J1
        _ = E * ((y - v) * b) * Q := by rw [hQ]; field_simp
        _ ≤ E * 50 * Q := by gcongr
        _ = _ := by ring
    have k' : Q ≤ 2 * E * I := by rwa [inv_mul_le_iff₀ (by positivity)] at I1
    calc _ ≤ 50 * E * (2 * E * I) := k.trans (by gcongr)
      _ = 100 * E ^ 2 * I := by ring
      _ ≤ E * E ^ 2 * I := by gcongr
      _ = _ := by ring
  · refine (weak (x := b / n) (by positivity) (by positivity : 0 < C) (le_mul_of_one_le_right C0.le (one_le_pow₀ (by linarith)))).1.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ n0]
    calc _ ≤ C⁻¹ * (1 + b) := by gcongr; linarith
      _ ≤ _ := k1
      _ = _ := mul_comm _ _
  · refine le_trans ?_ (weak (x := b / n) (by positivity) (by positivity : 0 < C * 2) (mul_le_mul_of_nonneg_left E3 C0.le)).2
    rw [← mul_div_assoc, le_div_iff₀ n0]
    calc _ = n * q := mul_comm _ _
      _ ≤ _ := k2
      _ ≤ C * (2 * b) := by gcongr; linarith
      _ = _ := by ring
  · refine (weak (x := b ^ 2) (by positivity) (by norm_num : (0 : ℝ) < 16) (by linarith)).1.trans ?_
    linarith
  · exact l3.trans (weak (x := b ^ 2) (by positivity) (by norm_num : (0 : ℝ) < 5) (by linarith)).2

/-- **l. 12901–12904, 12918**: the integral of `p^{1/3}` over the last cell, and the two orders that give (sc:endorders);
the same at the first cut -/
theorem terminal_thirds : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀,
    ∀ z : ℕ → EReal, IsOptimalPartition p.meas ⊥ ⊤ n z →
      deriv U (realCut z 1) < 0 ∧ 0 < deriv U (realCut z (n - 1)) ∧
      ∀ y I J : ℝ, (y = realCut z (n - 1) ∧ I = (∫ x in Ioi y, lineDensity U x ^ (1 / 3 : ℝ)) ∧
          J = ∫ x in Ioo (realCut z (n - 2)) y, lineDensity U x ^ (1 / 3 : ℝ)) ∨
        (y = realCut z 1 ∧ I = (∫ x in Iio y, lineDensity U x ^ (1 / 3 : ℝ)) ∧
          J = ∫ x in Ioo y (realCut z 2), lineDensity U x ^ (1 / 3 : ℝ)) →
      C⁻¹ * (lineDensity U y ^ (1 / 3 : ℝ) / |deriv U y|) ≤ I ∧ I ≤ C * (lineDensity U y ^ (1 / 3 : ℝ) / |deriv U y|) ∧
      C⁻¹ * I ≤ J ∧ J ≤ C * I ∧
      C⁻¹ * (|deriv U y| / n) ≤ lineDensity U y ^ (1 / 3 : ℝ) ∧ lineDensity U y ^ (1 / 3 : ℝ) ≤ C * (|deriv U y| / n) ∧
      C⁻¹ * |deriv U y| ^ 2 ≤ -Real.log (lineDensity U y) ∧ -Real.log (lineDensity U y) ≤ C * |deriv U y| ^ 2 := by
  obtain ⟨C, hC, N₀, hN, H⟩ := last_thirds
  refine ⟨C, hC, N₀, hN, fun U p h n hn z hzo => ?_⟩
  have hz := h.potential.optimal_isLloyd bot_lt_top hzo
  have hn3 := hN.trans hn
  obtain ⟨p', e, h'⟩ := h.exists_neg
  have hz' := IsLloyd.neg e hz
  simp only [EReal.neg_top, EReal.neg_bot] at hz'
  have H1 := H U p h n hn z hz _ _ _ rfl rfl rfl
  have H2 := H _ p' h' n hn _ hz' _ _ _ rfl rfl rfl
  rw [realCut_neg, realCut_neg, show n - (n - 1) = 1 by omega, show n - (n - 2) = 2 by omega] at H2
  simp only [deriv_comp_neg', lineDensity_neg, neg_neg, abs_neg] at H2
  have i1 : ∫ x in Ioi (-realCut z 1), lineDensity U (-x) ^ (1 / 3 : ℝ) = ∫ x in Iio (realCut z 1), lineDensity U x ^ (1 / 3 : ℝ) := by
    rw [← integral_Iic_eq_integral_Iio]
    have := integral_comp_neg_Ioi (-realCut z 1) fun x => lineDensity U x ^ (1 / 3 : ℝ)
    rwa [neg_neg] at this
  have i2 : ∫ x in Ioo (-realCut z 2) (-realCut z 1), lineDensity U (-x) ^ (1 / 3 : ℝ) = ∫ x in Ioo (realCut z 1) (realCut z 2), lineDensity U x ^ (1 / 3 : ℝ) := by
    have le : realCut z 1 ≤ realCut z 2 := realCut_mono hz one_pos (by norm_num) (by omega)
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le le, ← intervalIntegral.integral_of_le (neg_le_neg le)]
    have := intervalIntegral.integral_comp_neg (a := -realCut z 2) (b := -realCut z 1) fun x => lineDensity U x ^ (1 / 3 : ℝ)
    rwa [neg_neg, neg_neg] at this
  rw [i1, i2] at H2
  refine ⟨by linarith [H2.1], H1.1, ?_⟩
  rintro y I J (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · exact H1.2
  · exact H2.2

end SGF
