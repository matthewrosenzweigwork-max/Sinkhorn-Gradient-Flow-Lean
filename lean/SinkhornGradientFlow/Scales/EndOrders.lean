module
public import SinkhornGradientFlow.Scales.CellOrders

/-! # The orders at the exterior cuts: (sc:endorders)

Manuscript, lines 12912–12919. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- at the last cut `Z`: `p(Z)^{1/3}` has the order of `(1 + U'(Z))/n` -/
theorem last_cut_order : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → mode U + 4 ≤ realCut z (n - 1) ∧
      C⁻¹ * (1 + deriv U (realCut z (n - 1))) ≤ n * lineDensity U (realCut z (n - 1)) ^ (1 / 3 : ℝ) ∧
      n * lineDensity U (realCut z (n - 1)) ^ (1 / 3 : ℝ) ≤ C * (1 + deriv U (realCut z (n - 1))) := by
  obtain ⟨C, hC, N₁, ht⟩ := thirds
  obtain ⟨N₂, hN2, hN⟩ := exists_cellosc one_pos
  refine ⟨C * Real.exp 4, one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by norm_num)), max N₁ N₂, hN2.trans (le_max_right _ _), fun U p h n hn z hzo => ?_⟩
  have hz := h.potential.optimal_isLloyd bot_lt_top hzo
  have hn2 : n ≥ N₂ := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := hN2.trans hn2
  obtain ⟨-, o2, -⟩ := hN U p h n hn2 z hz
  obtain ⟨t1, t2⟩ := ht U p h n ((le_max_left _ _).trans hn) z hzo (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, hz.2.1, coe_realCut hz (by omega : 0 < n - 1) (by omega), cell_coe_top] at t1 t2
  have hZ : mode U ≤ realCut z (n - 1) := by linarith
  obtain ⟨s1, s2⟩ := h.third_tail hZ
  have hb := h.deriv_nonneg hZ
  refine ⟨o2, ?_, ?_⟩
  all_goals
    set b := deriv U (realCut z (n - 1))
    set P := lineDensity U (realCut z (n - 1)) ^ (1 / 3 : ℝ)
    have hP : 0 < P := h.third_pos _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hC0 : 0 < C := by linarith
  · have k := t1.trans s2
    rw [div_le_iff₀ hn0] at k
    have e34 : Real.exp 3 ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
    rw [mul_inv, mul_comm C⁻¹, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos 4)]
    calc C⁻¹ * (1 + b) ≤ Real.exp 3 * (P / (1 + b)) * n * (1 + b) := by gcongr
      _ = Real.exp 3 * (n * P) := by field_simp
      _ ≤ _ := by gcongr
  · have k := s1.trans t2
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 4), div_le_iff₀ (by positivity)] at k
    calc n * P ≤ n * (Real.exp 4 * (C / n) * (1 + b)) := by gcongr
      _ = _ := by field_simp

/-- the logarithms: `(1 + U')²` has the order of `log n` -/
theorem end_log {C n r Q : ℝ} (hC : 1 ≤ C) (hn3 : 3 ≤ n) (hr3 : 3 ≤ r) (hQ : 0 < Q) (Q1 : (Real.exp 2 * C ^ 3)⁻¹ * (r ^ 2 / n ^ 3) ≤ Q)
    (Q2 : Q ≤ Real.exp 2 * C ^ 3 * (r ^ 2 / n ^ 3)) (l1 : r ^ 2 ≤ 36 * (1 + Real.log (1 / Q))) (l2 : 1 + Real.log (1 / Q) ≤ 9 * r ^ 2) :
    1 ≤ √(Real.log n) ∧ r ≤ 36 * (4 + (2 + 3 * Real.log C)) * √(Real.log n) ∧ √(Real.log n) ≤ 36 * (4 + (2 + 3 * Real.log C)) * r := by
  have hC0 : 0 < C := by linarith
  have hn0 : 0 < n := by linarith
  have hr0 : 0 < r := by linarith
  set T := 2 + 3 * Real.log C with hT
  have hT0 : 2 ≤ T := by have := Real.log_nonneg hC; linarith
  set M := 36 * (4 + T) with hM
  have hM1 : 1 ≤ M := by linarith
  have ln1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have lC : Real.log (Real.exp 2 * C ^ 3) = T := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; rfl
  have lr : Real.log (r ^ 2 / n ^ 3) = 2 * Real.log r - 3 * Real.log n := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl
  have lQ : Real.log (1 / Q) = -Real.log Q := by rw [one_div, Real.log_inv]
  have L1 : -T + (2 * Real.log r - 3 * Real.log n) ≤ Real.log Q := by
    have := Real.log_le_log (by positivity) Q1
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_inv, lC, lr] at this
  have L2 : Real.log Q ≤ T + (2 * Real.log r - 3 * Real.log n) := by
    have := Real.log_le_log hQ Q2
    rwa [Real.log_mul (by positivity) (by positivity), lC, lr] at this
  have lr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have lr1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  rw [lQ] at l1 l2
  set g := √(Real.log n) with hg
  have hg2 : g ^ 2 = Real.log n := Real.sq_sqrt (by linarith)
  have hg1 : 1 ≤ g := Real.one_le_sqrt.2 ln1
  have hg0 : 0 < g := by linarith
  have hMM : M ≤ M ^ 2 := le_self_pow₀ hM1 (by norm_num)
  refine ⟨hg1, le_trans (le_abs_self r) (abs_le_of_sq_le_sq (a := r) (b := M * g) ?_ (by positivity)),
    le_trans (le_abs_self g) (abs_le_of_sq_le_sq (a := g) (b := M * r) ?_ (by positivity))⟩
  · rw [mul_pow, hg2]
    have k1 : T * 1 ≤ T * Real.log n := by gcongr
    have k2 : r ^ 2 ≤ M * Real.log n := by rw [hM]; linarith
    exact k2.trans (by gcongr)
  · rw [mul_pow, hg2]
    have k0 : r ≤ r ^ 2 := by nlinarith
    have k1 : T * 1 ≤ T * r ^ 2 := by gcongr; nlinarith
    have k2 : Real.log n ≤ M * r ^ 2 := by
      have : Real.log n ≤ (T + 11) * r ^ 2 := by linarith
      refine this.trans ?_; gcongr; rw [hM]; linarith
    exact k2.trans (by gcongr)

/-- **(sc:endorders)**, line 12913, at the last cut and, by reflection, at the first one -/
theorem end_orders : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsOptimalPartition p.meas ⊥ ⊤ n z → ∀ y m : ℝ, (y = realCut z (n - 1) ∧ m = p.meas.real (Ioi y)) ∨ (y = realCut z 1 ∧ m = p.meas.real (Iio y)) →
      C⁻¹ * √(Real.log n) ≤ |deriv U y| ∧ |deriv U y| ≤ C * √(Real.log n) ∧
      C⁻¹ * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ≤ lineDensity U y ∧ lineDensity U y ≤ C * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ∧
      C⁻¹ * (Real.log n / n ^ 3) ≤ m ∧ m ≤ C * (Real.log n / n ^ 3) := by
  obtain ⟨C, hC, N₀, hN3, hlast⟩ := last_cut_order
  set T := 2 + 3 * Real.log C with hT
  have hT0 : 2 ≤ T := by have := Real.log_nonneg hC; linarith
  set M := 36 * (4 + T) with hM
  have hM1 : 1 ≤ M := by linarith
  have hC0 : 0 < C := by linarith
  have key (U : ℝ → ℝ) (p : PTwo ℝ) (h : IsRankTarget U p) (n : ℕ) (hn : n ≥ N₀) (z : ℕ → EReal) (hzo : IsOptimalPartition p.meas ⊥ ⊤ n z) (y : ℝ) (hy : y = realCut z (n - 1)) :
      (2 * Real.exp 2 * C ^ 3 * M ^ 3)⁻¹ * √(Real.log n) ≤ |deriv U y| ∧ |deriv U y| ≤ 2 * Real.exp 2 * C ^ 3 * M ^ 3 * √(Real.log n) ∧
      (2 * Real.exp 2 * C ^ 3 * M ^ 3)⁻¹ * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ≤ lineDensity U y ∧
        lineDensity U y ≤ 2 * Real.exp 2 * C ^ 3 * M ^ 3 * (Real.log n ^ (3 / 2 : ℝ) / n ^ 3) ∧
      (2 * Real.exp 2 * C ^ 3 * M ^ 3)⁻¹ * (Real.log n / n ^ 3) ≤ p.meas.real (Ioi y) ∧
        p.meas.real (Ioi y) ≤ 2 * Real.exp 2 * C ^ 3 * M ^ 3 * (Real.log n / n ^ 3) := by
    obtain ⟨o2, k1, k2⟩ := hlast U p h n hn z hzo
    rw [← hy] at o2 k1 k2
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hN3.trans hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hm : mode U ≤ y := by linarith
    have hb2 : 2 ≤ deriv U y := by have := (h.deriv_sub hm).1; rw [h.deriv_mode] at this; linarith
    obtain ⟨t1, t2⟩ := h.tail_mass hm
    obtain ⟨l1, l2⟩ := h.tail_log hm
    have hP := h.density_pos y
    rw [abs_of_pos (by linarith : 0 < deriv U y)]
    set Q := p.meas.real (Ioi y) with hQdef
    set P := lineDensity U y with hPdef
    set r := 1 + deriv U y with hr
    have hr3 : 3 ≤ r := by linarith
    set q := P ^ (1 / 3 : ℝ) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hP _
    have hPq : P = q ^ 3 := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hP.le]; norm_num
    have P1 : (C ^ 3)⁻¹ * (r ^ 3 / n ^ 3) ≤ P := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), hPq]
      calc _ = (C⁻¹ * r) ^ 3 := by rw [mul_pow, inv_pow]
        _ ≤ (n * q) ^ 3 := by gcongr
        _ = _ := by ring
    have P2 : P ≤ C ^ 3 * (r ^ 3 / n ^ 3) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), hPq]
      calc _ = (n * q) ^ 3 := by ring
        _ ≤ (C * r) ^ 3 := by gcongr
        _ = _ := by ring
    have hr0 : 0 < r := by linarith
    have Q1 : (Real.exp 2 * C ^ 3)⁻¹ * (r ^ 2 / n ^ 3) ≤ Q := by
      refine le_trans ?_ t1
      rw [Real.exp_neg, mul_inv]
      calc _ = (Real.exp 2)⁻¹ * ((C ^ 3)⁻¹ * (r ^ 3 / n ^ 3) / r) := by field_simp
        _ ≤ _ := by gcongr
    have Q2 : Q ≤ Real.exp 2 * C ^ 3 * (r ^ 2 / n ^ 3) := by
      refine t2.trans ?_
      calc _ ≤ Real.exp 2 * (C ^ 3 * (r ^ 3 / n ^ 3) / r) := by gcongr; norm_num
        _ = _ := by field_simp
    have hQ : 0 < Q := lt_of_lt_of_le (by positivity) Q1
    obtain ⟨g1, R1, R2⟩ := end_log hC hn3 hr3 hQ Q1 Q2 l1 l2
    set g := √(Real.log n) with hg
    have hg0 : 0 < g := by linarith
    have hg2 : g ^ 2 = Real.log n := Real.sq_sqrt (Real.log_nonneg (by linarith))
    have e32 : Real.log n ^ (3 / 2 : ℝ) = g ^ 3 := by
      rw [← hg2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]; norm_num
    have hE : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hCM : 1 ≤ C ^ 3 := one_le_pow₀ hC
    have R1' : r ^ 3 ≤ M ^ 3 * g ^ 3 := by rw [← mul_pow]; gcongr
    have R2' : g ^ 3 ≤ M ^ 3 * r ^ 3 := by rw [← mul_pow]; gcongr
    have R1'' : r ^ 2 ≤ M ^ 2 * g ^ 2 := by rw [← mul_pow]; gcongr
    have R2'' : g ^ 2 ≤ M ^ 2 * r ^ 2 := by rw [← mul_pow]; gcongr
    have hM2 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
    have hMM : M ≤ M ^ 3 := le_self_pow₀ hM1 (by norm_num)
    have hbr : r ≤ 2 * deriv U y := by rw [hr]; linarith
    rw [e32, ← hg2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inv_mul_le_iff₀ (by positivity)]
      calc g ≤ M * r := R2
        _ ≤ M ^ 3 * (2 * deriv U y) := by gcongr
        _ ≤ (Real.exp 2 * C ^ 3) * (M ^ 3 * (2 * deriv U y)) := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hE hCM)
        _ = _ := by ring
    · calc deriv U y ≤ r := by rw [hr]; linarith
        _ ≤ M ^ 3 * g := R1.trans (by gcongr)
        _ ≤ (2 * Real.exp 2 * C ^ 3) * (M ^ 3 * g) := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) hCM)
        _ = _ := by ring
    · rw [inv_mul_le_iff₀ (by positivity)]
      calc g ^ 3 / n ^ 3 ≤ M ^ 3 * r ^ 3 / n ^ 3 := by gcongr
        _ = C ^ 3 * M ^ 3 * ((C ^ 3)⁻¹ * (r ^ 3 / n ^ 3)) := by field_simp
        _ ≤ C ^ 3 * M ^ 3 * P := by gcongr
        _ ≤ (2 * Real.exp 2) * (C ^ 3 * M ^ 3 * P) := le_mul_of_one_le_left (by positivity) (by linarith)
        _ = _ := by ring
    · calc P ≤ C ^ 3 * (r ^ 3 / n ^ 3) := P2
        _ ≤ C ^ 3 * (M ^ 3 * g ^ 3 / n ^ 3) := by gcongr
        _ ≤ (2 * Real.exp 2) * (C ^ 3 * (M ^ 3 * g ^ 3 / n ^ 3)) := le_mul_of_one_le_left (by positivity) (by linarith)
        _ = _ := by ring
    · rw [inv_mul_le_iff₀ (by positivity)]
      calc g ^ 2 / n ^ 3 ≤ M ^ 3 * r ^ 2 / n ^ 3 := by gcongr; exact R2''.trans (by gcongr)
        _ = Real.exp 2 * C ^ 3 * M ^ 3 * ((Real.exp 2 * C ^ 3)⁻¹ * (r ^ 2 / n ^ 3)) := by field_simp
        _ ≤ Real.exp 2 * C ^ 3 * M ^ 3 * Q := by gcongr
        _ ≤ 2 * (Real.exp 2 * C ^ 3 * M ^ 3 * Q) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    · calc Q ≤ Real.exp 2 * C ^ 3 * (r ^ 2 / n ^ 3) := Q2
        _ ≤ Real.exp 2 * C ^ 3 * (M ^ 3 * g ^ 2 / n ^ 3) := by gcongr; exact R1''.trans (by gcongr)
        _ ≤ 2 * (Real.exp 2 * C ^ 3 * (M ^ 3 * g ^ 2 / n ^ 3)) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
  refine ⟨2 * Real.exp 2 * C ^ 3 * M ^ 3, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [Real.one_le_exp (zero_le_two)]) (one_le_pow₀ hC))
    (one_le_pow₀ hM1), N₀, hN3, fun U p h n hn z hzo y m hym => ?_⟩
  rcases hym with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
  · exact key U p h n hn z hzo y hy
  · obtain ⟨p', e, h'⟩ := h.exists_neg
    have hz' := IsLloyd.neg e (h.potential.optimal_isLloyd bot_lt_top hzo)
    simp only [EReal.neg_top, EReal.neg_bot] at hz'
    have hn3 := hN3.trans hn
    have := key _ p' h' n hn _ ((h'.potential.isLloyd_iff h'.strictConvexOn bot_lt_top (by omega)).1 hz') (-y) (by rw [realCut_neg, hy, show n - (n - 1) = 1 by omega])
    rwa [deriv_comp_neg', neg_neg, abs_neg, lineDensity_neg, neg_neg, h.real_Iio_neg e] at this

end SGF
