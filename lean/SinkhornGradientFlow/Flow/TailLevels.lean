module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Scales.Tail

/-! # The tail of the rescaled target far out

Manuscript, lines 12314–12321 and 12341–12346: the decay of `P_+`, the level `b_M` with `P_+(b_M) = 1/M`, powers of `M` around it, and the ratio of
`P_+` at adjacent grid points, uniformly in the target and in `τ`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

variable {U : ℝ → ℝ} {p P : PTwo ℝ}

/-- the tail of the rescaled law, in the units of the target -/
theorem rescaled_real_Ici {τ : ℝ} (hτ : 0 < τ) (hP : IsRescaled τ p P) (z : ℝ) : P.meas.real (Ici z) = p.meas.real (Ici (τ * z)) := by
  rw [show P.meas = _ from hP, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1; ext x; simp only [mem_preimage, mem_Ici]; rw [le_div_iff₀ hτ, mul_comm]

theorem target_real_Ici (h : IsRankTarget U p) (y : ℝ) : p.meas.real (Ici y) = ∫ t in Ioi y, lineDensity U t := by
  rw [h.potential.real_density measurableSet_Ici, integral_Ici_eq_integral_Ioi]

theorem target_real_Ici_pos (h : IsRankTarget U p) (y : ℝ) : 0 < p.meas.real (Ici y) := by
  rw [target_real_Ici h, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (h.density_pos t).le) h.integrable_density.integrableOn]
  have e : Function.support (lineDensity U) = univ := by ext t; simp [(h.density_pos t).ne']
  rw [e, univ_inter]; simp

/-- the derivative of the tail -/
theorem hasDerivAt_target_tail (h : IsRankTarget U p) (y : ℝ) : HasDerivAt (fun t => p.meas.real (Ici t)) (-lineDensity U y) y := by
  have e : (fun t => p.meas.real (Ici t)) = fun t => (∫ s, lineDensity U s) - ∫ s in Iic t, lineDensity U s := by
    funext t
    rw [target_real_Ici h, ← intervalIntegral.integral_Iic_add_Ioi h.integrable_density.integrableOn h.integrable_density.integrableOn (b := t)]; ring
  rw [e]
  have h1 : HasDerivAt (fun t => ∫ s in Iic t, lineDensity U s) (lineDensity U y) y := by
    have e2 : (fun t => ∫ s in Iic t, lineDensity U s) = fun t => (∫ s in Iic (0 : ℝ), lineDensity U s) + ∫ s in (0 : ℝ)..t, lineDensity U s := by
      funext t
      rw [← intervalIntegral.integral_Iic_sub_Iic h.integrable_density.integrableOn h.integrable_density.integrableOn]; ring
    rw [e2]
    exact (intervalIntegral.integral_hasDerivAt_right (h.integrable_density.intervalIntegrable) (h.continuous_density.stronglyMeasurableAtFilter _ _)
      h.continuous_density.continuousAt).const_add _
  exact h1.const_sub _

/-- the hazard rate of the target far out -/
theorem hazard_bounds (h : IsRankTarget U p) {y : ℝ} (hy : 14 ≤ y) :
    y / 4 ≤ lineDensity U y / p.meas.real (Ici y) ∧ lineDensity U y / p.meas.real (Ici y) ≤ 4 * Real.exp 5 * y := by
  have m7 := abs_le.1 h.abs_mode_le
  have Q := target_real_Ici_pos h y
  have hy' : mode U + 1 ≤ y := by linarith
  obtain ⟨g1, g2⟩ := h.mills le_rfl hy'
  simp only [Real.rpow_zero, one_mul, zero_add, Real.rpow_one, div_one, Real.Gamma_one] at g1 g2
  rw [← target_real_Ici h] at g1 g2
  have d := h.deriv_sub (by linarith : mode U ≤ y)
  rw [h.deriv_mode, sub_zero] at d
  have a0 : 0 < deriv U y := by linarith [d.1]
  have u0 := h.density_pos y
  rw [le_div_iff₀ a0] at g2
  rw [← mul_div_assoc, div_le_iff₀ a0] at g1
  rw [le_div_iff₀ Q, div_le_iff₀ Q]
  constructor
  · nlinarith [d.1]
  · have e : Real.exp 5 * Real.exp (-5) = 1 := by rw [← Real.exp_add]; norm_num
    calc lineDensity U y = Real.exp 5 * (Real.exp (-5) * lineDensity U y) := by rw [← mul_assoc, e, one_mul]
      _ ≤ Real.exp 5 * (p.meas.real (Ici y) * deriv U y) := by gcongr
      _ ≤ Real.exp 5 * (p.meas.real (Ici y) * (4 * y)) := by gcongr; linarith [d.2]
      _ = _ := by ring

theorem hasDerivAt_log_tail (h : IsRankTarget U p) (y : ℝ) :
    HasDerivAt (fun t => Real.log (p.meas.real (Ici t))) (-(lineDensity U y / p.meas.real (Ici y))) y := by
  have := (hasDerivAt_target_tail h y).log (target_real_Ici_pos h y).ne'
  rwa [neg_div] at this

/-- comparison of the tail at two positions far out -/
theorem tail_ratio (h : IsRankTarget U p) {y y' : ℝ} (hy : 14 ≤ y) (hyy : y ≤ y') :
    p.meas.real (Ici y') ≤ Real.exp (-(y / 4 * (y' - y))) * p.meas.real (Ici y) ∧
      p.meas.real (Ici y) ≤ Real.exp (4 * Real.exp 5 * y' * (y' - y)) * p.meas.real (Ici y') := by
  have Q := target_real_Ici_pos h
  rcases eq_or_lt_of_le hyy with rfl | hlt
  · simp
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (p.meas.real (Ici t))) (fun t => -(lineDensity U t / p.meas.real (Ici t))) hlt
    (fun t _ => (hasDerivAt_log_tail h t).continuousAt.continuousWithinAt) fun t _ => hasDerivAt_log_tail h t
  obtain ⟨b1, b2⟩ := hazard_bounds h (by linarith [hx.1] : 14 ≤ x)
  have d0 : 0 < y' - y := sub_pos.2 hlt
  rw [eq_div_iff d0.ne'] at e
  constructor
  · rw [← Real.log_le_log_iff (Q y') (mul_pos (Real.exp_pos _) (Q y)), Real.log_mul (Real.exp_pos _).ne' (Q y).ne', Real.log_exp]
    have : y / 4 * (y' - y) ≤ lineDensity U x / p.meas.real (Ici x) * (y' - y) := mul_le_mul_of_nonneg_right (by linarith [hx.1]) d0.le
    linarith
  · rw [← Real.log_le_log_iff (Q y) (mul_pos (Real.exp_pos _) (Q y')), Real.log_mul (Real.exp_pos _).ne' (Q y').ne', Real.log_exp]
    have : lineDensity U x / p.meas.real (Ici x) * (y' - y) ≤ 4 * Real.exp 5 * y' * (y' - y) := by
      refine mul_le_mul_of_nonneg_right (b2.trans ?_) d0.le
      gcongr; exact hx.2.le
    linarith

/-- a common lower bound of the tails of all targets at a fixed position -/
theorem tail_lower (y : ℝ) (hy : 14 ≤ y) : ∃ q : ℝ, 0 < q ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → q < p.meas.real (Ici y) := by
  refine ⟨Real.exp (-2) * ((1 / 4 * Real.exp (-(y + 7) ^ 2)) / (1 + 2 * (y + 7))) / 2, by positivity, fun U p h => ?_⟩
  have m7 := abs_le.1 h.abs_mode_le
  have g := (h.tail_mass (by linarith : mode U ≤ y)).1
  have d := h.deriv_sub (by linarith : mode U ≤ y)
  rw [h.deriv_mode, sub_zero] at d
  have u := h.le_density y
  have e : p.meas.real (Ioi y) ≤ p.meas.real (Ici y) := measureReal_mono Ioi_subset_Ici_self
  refine lt_of_lt_of_le (half_lt_self (by positivity)) ((le_trans ?_ g).trans e)
  have hh : 1 / 4 * Real.exp (-(y + 7) ^ 2) ≤ lineDensity U y := by
    refine le_trans ?_ u
    gcongr
    · linarith
    · linarith
  have d1 : 0 ≤ deriv U y := by linarith [d.1]
  have d2 : deriv U y ≤ 2 * (y + 7) := by linarith [d.2]
  have u0 := (h.density_pos y).le
  gcongr

/-- the size of the level with tail `1/M`, once it is far out -/
theorem level_size (h : IsRankTarget U p) {M : ℕ} (hM : 3 ≤ M) {B : ℝ} (hB : 14 ≤ B) (e : p.meas.real (Ici B) = 1 / M) :
    1 / 12 * √(Real.log M) ≤ B ∧ B ≤ 36 * √(Real.log M) := by
  have m7 := abs_le.1 h.abs_mode_le
  have M0 : (0 : ℝ) < M := by positivity
  have L1 : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le M0]
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM
    linarith [Real.exp_one_lt_d9]
  have eI : p.meas.real (Ioi B) = p.meas.real (Ici B) := by
    rw [target_real_Ici h, h.potential.real_density measurableSet_Ioi]
  obtain ⟨l1, l2⟩ := h.tail_log (by linarith : mode U ≤ B)
  rw [eI, e, one_div_one_div] at l1 l2
  have d := h.deriv_sub (by linarith : mode U ≤ B)
  rw [h.deriv_mode, sub_zero] at d
  set a := deriv U B
  set L := Real.log M
  have s2 : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have s0 := Real.sqrt_nonneg L
  constructor
  · have : √L ≤ 12 * B := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith

theorem tail_levels : ∃ c C z₀ : ℝ, 0 < c ∧ 0 < z₀ ∧ (∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
      IsRescaled τ p P → ∀ z s : ℝ, z₀ ≤ τ * z → 0 ≤ s →
        P.meas.real (Ici (z + s)) ≤ Real.exp (-(c * τ ^ 2 * z * s)) * P.meas.real (Ici z)) ∧
    ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ 1 → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ M₀ : ℕ, ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
      IsRescaled τ p P → ∀ M : ℕ, M₀ ≤ M → ∀ bM : ℝ, P.meas.real (Ici bM) = 1 / M →
        c * √(Real.log M) ≤ τ * bM ∧ τ * bM ≤ C * √(Real.log M) ∧
        (M : ℝ) ^ c₁ ≤ M * P.meas.real (Ici ((1 - ξ₀ / 2) * bM)) ∧ M * P.meas.real (Ici ((1 + ξ₀ / 4) * bM)) ≤ (M : ℝ) ^ (-c₁) ∧
        (∀ z : ℝ, z₀ ≤ τ * z → z ≤ bM → ∃ D : ℝ, HasDerivAt (fun u : ℝ => Real.log (P.meas.real (Ici u))) (-D) z ∧
          D = τ * lineDensity U (τ * z) / P.meas.real (Ici z) ∧ D ≤ C * τ ^ 2 * bM) ∧
        ∀ z z' : ℝ, z₀ ≤ τ * z → z ≤ z' → z' ≤ bM → τ * (z' - z) ≤ 1 / (τ * bM) ^ 2 →
          P.meas.real (Ici z) ≤ Real.exp (C / (τ * bM)) * P.meas.real (Ici z') := by
  have E5 : 36 ≤ 4 * Real.exp 5 := by
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    have h2 : (2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := by gcongr; linarith [Real.exp_one_gt_d9]
    linarith
  refine ⟨1 / 12, 4 * Real.exp 5, 14, by norm_num, by norm_num, ?_, ?_⟩
  · intro U p P τ h hτ hP z s hz hs
    rw [rescaled_real_Ici hτ hP, rescaled_real_Ici hτ hP]
    have hs' : 0 ≤ τ * s := by positivity
    refine (tail_ratio h hz (y' := τ * (z + s)) (by linarith)).1.trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) measureReal_nonneg
    nlinarith [mul_nonneg (by linarith : 0 ≤ τ * z) hs']
  · intro ξ₀ h0 h1
    obtain ⟨q, hq, Hq⟩ := tail_lower 28 (by norm_num)
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge (1 / q)
    refine ⟨ξ₀ / 4608, by positivity, max M₁ 3, fun U p P τ h hτ hP M hM bM hb => ?_⟩
    rw [rescaled_real_Ici hτ hP] at hb
    set B := τ * bM with hBdef
    have M3 : 3 ≤ M := (le_max_right _ _).trans hM
    have M0 : (0 : ℝ) < M := by positivity
    have B28 : 28 ≤ B := by
      by_contra! hlt
      have a1 : p.meas.real (Ici 28) ≤ p.meas.real (Ici B) := measureReal_mono (Ici_subset_Ici.2 hlt.le)
      have a2 := Hq U p h
      have a3 : 1 / q ≤ M := hM₁.trans (by exact_mod_cast (le_max_left _ _).trans hM)
      rw [div_le_iff₀ hq] at a3
      rw [hb, le_div_iff₀ M0] at a1
      nlinarith
    obtain ⟨s1, s2⟩ := level_size h M3 (by linarith) hb
    have L1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have sq := Real.sq_sqrt L1
    have LB : Real.log M ≤ 144 * B ^ 2 := by nlinarith [Real.sqrt_nonneg (Real.log M)]
    have MQ : (M : ℝ) * p.meas.real (Ici B) = 1 := by rw [hb]; field_simp
    refine ⟨s1, s2.trans (by gcongr), ?_, ?_, ?_, ?_⟩
    · rw [rescaled_real_Ici hτ hP]
      have e : τ * ((1 - ξ₀ / 2) * bM) = (1 - ξ₀ / 2) * B := by rw [hBdef]; ring
      rw [e]
      have r := (tail_ratio h (y := (1 - ξ₀ / 2) * B) (y' := B) (by nlinarith) (by nlinarith)).1
      set x := (1 - ξ₀ / 2) * B / 4 * (B - (1 - ξ₀ / 2) * B) with hx
      have hx2 : ξ₀ / 4608 * Real.log M ≤ x := by
        have : x = (1 - ξ₀ / 2) * (ξ₀ / 8 * B ^ 2) := by rw [hx]; ring
        have h3 : 1 / 2 * (ξ₀ / 8 * B ^ 2) ≤ x := by rw [this]; gcongr; linarith
        nlinarith
      have r2 : 1 ≤ Real.exp (-x) * (M * p.meas.real (Ici ((1 - ξ₀ / 2) * B))) := by
        have := mul_le_mul_of_nonneg_left r M0.le
        rw [MQ] at this
        linarith
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), one_mul] at r2
      refine le_trans ?_ r2
      rw [Real.rpow_def_of_pos M0]
      exact Real.exp_le_exp.2 (by linarith)
    · rw [rescaled_real_Ici hτ hP]
      have e : τ * ((1 + ξ₀ / 4) * bM) = (1 + ξ₀ / 4) * B := by rw [hBdef]; ring
      rw [e]
      have r := (tail_ratio h (y := B) (y' := (1 + ξ₀ / 4) * B) (by linarith) (by nlinarith)).1
      have r2 : M * p.meas.real (Ici ((1 + ξ₀ / 4) * B)) ≤ Real.exp (-(B / 4 * ((1 + ξ₀ / 4) * B - B))) * (M * p.meas.real (Ici B)) := by nlinarith
      rw [MQ, mul_one] at r2
      refine r2.trans ?_
      rw [Real.rpow_def_of_pos M0]
      exact Real.exp_le_exp.2 (by nlinarith)
    · intro z hz hzb
      have hzB : τ * z ≤ B := by rw [hBdef]; gcongr
      refine ⟨τ * lineDensity U (τ * z) / P.meas.real (Ici z), ?_, rfl, ?_⟩
      · have d := (hasDerivAt_log_tail h (τ * z)).comp z ((hasDerivAt_id z).const_mul τ)
        have e : (fun u => Real.log (P.meas.real (Ici u))) = (fun t => Real.log (p.meas.real (Ici t))) ∘ fun u => τ * id u := by
          funext u; simp only [Function.comp, id]; rw [rescaled_real_Ici hτ hP]
        rw [e, rescaled_real_Ici hτ hP]
        convert d using 1
        simp only [id]; ring
      · rw [rescaled_real_Ici hτ hP, mul_div_assoc]
        have := (hazard_bounds h hz).2
        calc _ ≤ τ * (4 * Real.exp 5 * (τ * z)) := by gcongr
          _ ≤ τ * (4 * Real.exp 5 * (τ * bM)) := by gcongr
          _ = _ := by ring
    · intro z z' hz hzz hzb hd
      rw [rescaled_real_Ici hτ hP, rescaled_real_Ici hτ hP]
      have h2 : τ * z' ≤ B := by rw [hBdef]; gcongr
      have h3 : τ * z ≤ τ * z' := by gcongr
      refine (tail_ratio h hz h3).2.trans ?_
      gcongr
      have B0 : 0 < B := by linarith
      calc 4 * Real.exp 5 * (τ * z') * (τ * z' - τ * z) ≤ 4 * Real.exp 5 * B * (1 / B ^ 2) := by
            gcongr
            rwa [← mul_sub]
        _ = _ := by field_simp

end SGF.IterationText
