module
public import SinkhornGradientFlow.Scales.Excess

/-! # The mean of a short cell

Manuscript, lines 12816–12819 and 12830–12852: the mean of a finite cell against its midpoint. The expansion is obtained
from one integration by parts, `((u+v)/2 - m) ∫ p = ∫ (y-u)(v-y)/2 U'(y) p(y) dy`, instead of a second-order expansion of
the density. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem hasDerivAt_density (y : ℝ) : HasDerivAt (lineDensity U) (-(deriv U y * lineDensity U y)) y := by
  have := ((h.hasDerivAt y).neg.exp).div_const (∫ z, Real.exp (-U z))
  refine this.congr_deriv ?_
  simp only [lineDensity, Pi.neg_apply]; ring

theorem mass_cell {u v : ℝ} (huv : u ≤ v) : p.meas.real (cell u v) = ∫ y in u..v, lineDensity U y := by
  rw [h.potential.real_density (measurableSet_cell _ _), cell_coe, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le huv]

theorem moment_cell {u v : ℝ} (huv : u < v) (c : ℝ) : p.meas.real (cell u v) * (cellMean p.meas u v - c) = ∫ y in u..v, (y - c) * lineDensity U y := by
  rw [← h.potential.integral_sub_cellMean (EReal.coe_lt_coe_iff.2 huv), h.potential.setIntegral_density (measurableSet_cell _ _), cell_coe,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le huv.le]

/-- the identity for the distance from the mean to the midpoint -/
theorem mid_sub_mean {u v : ℝ} (huv : u < v) : p.meas.real (cell u v) * ((u + v) / 2 - cellMean p.meas u v) =
    ∫ y in u..v, (y - u) * (v - y) / 2 * (deriv U y * lineDensity U y) := by
  have hc := h.continuous_density
  have hd := h.continuous_deriv
  have k1 := h.moment_cell huv ((u + v) / 2)
  have k2 : ∫ y in u..v, (((u + v) / 2 - y) * lineDensity U y + (y - u) * (v - y) / 2 * (-(deriv U y * lineDensity U y))) = 0 := by
    have e (y : ℝ) : HasDerivAt (fun y => (y - u) * (v - y) / 2 * lineDensity U y)
        (((u + v) / 2 - y) * lineDensity U y + (y - u) * (v - y) / 2 * (-(deriv U y * lineDensity U y))) y := by
      have e1 := ((((hasDerivAt_id' y).sub_const u).fun_mul ((hasDerivAt_id' y).const_sub v)).div_const 2).fun_mul (h.hasDerivAt_density y)
      exact e1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => e y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)] at k2
  have k3 : ∫ y in u..v, ((u + v) / 2 - y) * lineDensity U y = -∫ y in u..v, (y - (u + v) / 2) * lineDensity U y := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext y; ring
  have k4 : ∫ y in u..v, (y - u) * (v - y) / 2 * (-(deriv U y * lineDensity U y)) = -∫ y in u..v, (y - u) * (v - y) / 2 * (deriv U y * lineDensity U y) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext y; ring
  rw [k3, k4, ← k1] at k2
  linarith

theorem integral_quad (u v : ℝ) : ∫ y in u..v, (y - u) * (v - y) / 2 = (v - u) ^ 3 / 12 := by
  have e (y : ℝ) : HasDerivAt (fun y => (v - u) * (y - u) ^ 2 / 4 - (y - u) ^ 3 / 6) ((y - u) * (v - y) / 2) y := by
    have e1 := ((((hasDerivAt_id' y).sub_const u).fun_pow 2).const_mul (v - u)).div_const 4
    have e2 := (((hasDerivAt_id' y).sub_const u).fun_pow 3).div_const 6
    refine (e1.sub e2).congr_deriv ?_
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => e y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- the density varies by a bounded factor on a cell with (sc:cellosc) -/
theorem density_ratio {u v B : ℝ} (hδ : v - u ≤ 1) (hosc : ∀ y ∈ Icc u v, (1 + |deriv U y|) * (v - u) ≤ B) {x y : ℝ} (hx : x ∈ Icc u v)
    (hy : y ∈ Icc u v) : |U y - U x| ≤ (1 + |deriv U x|) * (v - u) ∧ lineDensity U y ≤ Real.exp B * lineDensity U x := by
  have hd0 : 0 ≤ v - u := by linarith [hx.1, hx.2]
  have hxy : |y - x| ≤ v - u := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  have k1 : |U y - U x| ≤ (1 + |deriv U x|) * (v - u) := by
    obtain ⟨t1, t2⟩ := h.taylor x y
    have t3 : (y - x) ^ 2 ≤ v - u := by
      rw [← sq_abs]; calc _ ≤ (v - u) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith
    have t4 : |deriv U x * (y - x)| ≤ |deriv U x| * (v - u) := by rw [abs_mul]; gcongr
    have := abs_le.1 t4
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (y - x)], by nlinarith⟩
  refine ⟨k1, ?_⟩
  rw [h.density_eq x y, mul_comm]
  have := h.density_pos x
  gcongr
  linarith [(abs_le.1 k1).1, hosc x hx]

/-- the mean of a short cell is at a distance of the order of the length from both ends -/
theorem mean_ends {u v B : ℝ} (huv : u < v) (hδ : v - u ≤ 1) (hosc : ∀ y ∈ Icc u v, (1 + |deriv U y|) * (v - u) ≤ B) :
    (2 * Real.exp B)⁻¹ * (v - u) ≤ cellMean p.meas u v - u ∧ (2 * Real.exp B)⁻¹ * (v - u) ≤ v - cellMean p.meas u v := by
  have hc := h.continuous_density
  have hu : u ∈ Icc u v := left_mem_Icc.2 huv.le
  have hm := h.potential.cell_pos (EReal.coe_lt_coe_iff.2 huv)
  -- the integral of a nonnegative weight against the density
  have key (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ y ∈ Icc u v, 0 ≤ w y) (hwi : ∫ y in u..v, w y = (v - u) ^ 2 / 2) :
      (2 * Real.exp B)⁻¹ * (v - u) * p.meas.real (cell u v) ≤ ∫ y in u..v, w y * lineDensity U y := by
    -- a point of least density
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv.le) hc.continuousOn
    have m1 : p.meas.real (cell u v) ≤ Real.exp B * lineDensity U x * (v - u) := by
      rw [h.mass_cell huv.le]
      calc _ ≤ ∫ _ in u..v, Real.exp B * lineDensity U x := by
            exact intervalIntegral.integral_mono_on huv.le (hc.intervalIntegrable _ _) (by simp) fun y hy => (h.density_ratio hδ hosc hx hy).2
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have m2 : (v - u) ^ 2 / 2 * lineDensity U x ≤ ∫ y in u..v, w y * lineDensity U y := by
      rw [← hwi, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on huv.le (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun y hy => mul_le_mul_of_nonneg_left (hmin hy) (hw0 y hy)
    refine le_trans ?_ m2
    have hd : 0 < v - u := by linarith
    calc _ ≤ (2 * Real.exp B)⁻¹ * (v - u) * (Real.exp B * lineDensity U x * (v - u)) := by gcongr
      _ = _ := by field_simp
  constructor
  · have k := key (fun y => y - u) (by fun_prop) (fun y hy => by linarith [hy.1]) (by
      rw [intervalIntegral.integral_comp_sub_right (fun y => y)]; simp)
    rw [← h.moment_cell huv u, mul_comm (p.meas.real _)] at k
    exact le_of_mul_le_mul_right k hm
  · have k := key (fun y => v - y) (by fun_prop) (fun y hy => by linarith [hy.2]) (by
      rw [intervalIntegral.integral_comp_sub_left (fun y => y)]; simp)
    have e : ∫ y in u..v, (v - y) * lineDensity U y = p.meas.real (cell u v) * (v - cellMean p.meas u v) := by
      have := h.moment_cell huv v
      have e2 : ∫ y in u..v, (v - y) * lineDensity U y = -∫ y in u..v, (y - v) * lineDensity U y := by
        rw [← intervalIntegral.integral_neg]; congr 1; funext y; ring
      rw [e2, ← this]; ring
    rw [e, mul_comm (p.meas.real _)] at k
    exact le_of_mul_le_mul_right k hm

/-- above the mode the mean lies to the left of the midpoint -/
theorem mean_le_mid {u v : ℝ} (huv : u < v) (hu : mode U ≤ u) : cellMean p.meas u v ≤ (u + v) / 2 := by
  have hm := h.potential.cell_pos (EReal.coe_lt_coe_iff.2 huv)
  have k := h.mid_sub_mean huv
  have : 0 ≤ ∫ y in u..v, (y - u) * (v - y) / 2 * (deriv U y * lineDensity U y) :=
    intervalIntegral.integral_nonneg huv.le fun y hy => mul_nonneg (div_nonneg (mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])) (by norm_num))
      (mul_nonneg (h.deriv_nonneg (hu.trans hy.1)) (h.density_pos y).le)
  rw [← k] at this
  linarith [nonneg_of_mul_nonneg_right this hm]

/-- line 12890: above the mode the distance to the midpoint is at least of the order `U'(u) (v-u)²` -/
theorem mean_le_mid_sub {u v B : ℝ} (huv : u < v) (hu : mode U ≤ u) (hδ : v - u ≤ 1) (hosc : ∀ y ∈ Icc u v, (1 + |deriv U y|) * (v - u) ≤ B) :
    (12 * Real.exp B)⁻¹ * (deriv U u * (v - u) ^ 2) ≤ (u + v) / 2 - cellMean p.meas u v := by
  have hc := h.continuous_density
  have hdc := h.continuous_deriv
  have hm := h.potential.cell_pos (EReal.coe_lt_coe_iff.2 huv)
  have ha := h.deriv_nonneg hu
  have hd : 0 < v - u := by linarith
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv.le) hc.continuousOn
  have hp := h.density_pos x
  have m1 : p.meas.real (cell u v) ≤ Real.exp B * lineDensity U x * (v - u) := by
    rw [h.mass_cell huv.le]
    calc _ ≤ ∫ _ in u..v, Real.exp B * lineDensity U x := by
          exact intervalIntegral.integral_mono_on huv.le (hc.intervalIntegrable _ _) (by simp) fun y hy => (h.density_ratio hδ hosc hx hy).2
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have m2 : (v - u) ^ 3 / 12 * (deriv U u * lineDensity U x) ≤ ∫ y in u..v, (y - u) * (v - y) / 2 * (deriv U y * lineDensity U y) := by
    rw [← h.integral_quad u v, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on huv.le (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
    have k1 : 0 ≤ (y - u) * (v - y) / 2 := div_nonneg (mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])) (by norm_num)
    have k2 := h.deriv_mono hy.1
    have k4 := ha.trans k2
    have k3 : lineDensity U x ≤ lineDensity U y := hmin hy
    have := h.density_pos y
    gcongr
  rw [← h.mid_sub_mean huv] at m2
  refine le_of_mul_le_mul_left (le_trans ?_ m2) hm
  calc _ ≤ Real.exp B * lineDensity U x * (v - u) * ((12 * Real.exp B)⁻¹ * (deriv U u * (v - u) ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- lines 12830–12848: the expansion of the mean of a short cell, about any point of the cell -/
theorem mean_expansion {u v B : ℝ} (huv : u < v) (hδ : v - u ≤ 1) (hosc : ∀ y ∈ Icc u v, (1 + |deriv U y|) * (v - u) ≤ B) {x : ℝ} (hx : x ∈ Icc u v) :
    |(u + v) / 2 - cellMean p.meas u v - deriv U x * (v - u) ^ 2 / 12| ≤ Real.exp B ^ 2 * (1 + deriv U x ^ 2) * (v - u) ^ 3 := by
  have hc := h.continuous_density
  have hdc := h.continuous_deriv
  have hm := h.potential.cell_pos (EReal.coe_lt_coe_iff.2 huv)
  have hd : 0 < v - u := by linarith
  have hp := h.density_pos x
  have hB : 1 ≤ Real.exp B := by
    refine Real.one_le_exp (le_trans ?_ (hosc x hx)); positivity
  set a := deriv U x with ha
  set E := Real.exp B with hE
  set P := lineDensity U x with hP
  set δ := v - u with hδdef
  -- the mass from below
  have m1 : P * δ ≤ E * p.meas.real (cell u v) := by
    rw [h.mass_cell huv.le, ← intervalIntegral.integral_const_mul]
    calc _ = ∫ _ in u..v, P := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ _ := intervalIntegral.integral_mono_on huv.le (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => (h.density_ratio hδ hosc hy hx).2
  -- the deviation of the density
  have m2 (y : ℝ) (hy : y ∈ Icc u v) : |lineDensity U y - P| ≤ E * ((1 + |a|) * δ) * P := by
    obtain ⟨k1, -⟩ := h.density_ratio hδ hosc hx hy
    have k2 : |Real.exp (-(U y - U x)) - 1| ≤ E * ((1 + |a|) * δ) := by
      have hb : |U y - U x| ≤ B := k1.trans (hosc x hx)
      have k3 := Real.add_one_le_exp (U y - U x)
      have k4 := Real.add_one_le_exp (-(U y - U x))
      have k5 : Real.exp (-(U y - U x)) - 1 = Real.exp (-(U y - U x)) * (1 - Real.exp (U y - U x)) := by
        rw [mul_sub, ← Real.exp_add]; simp
      have k6 : Real.exp (-(U y - U x)) ≤ E := Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).1])
      have hT : 0 ≤ (1 + |a|) * δ := by positivity
      refine abs_le.2 ⟨?_, ?_⟩
      · have : -((1 + |a|) * δ) ≤ Real.exp (-(U y - U x)) - 1 := by linarith [(abs_le.1 k1).2]
        nlinarith
      · rw [k5]
        calc _ ≤ Real.exp (-(U y - U x)) * ((1 + |a|) * δ) := by gcongr; linarith [(abs_le.1 k1).1]
          _ ≤ _ := by gcongr
    rw [h.density_eq x y, ← mul_sub_one, abs_mul, abs_of_pos hp, mul_comm]
    gcongr
  have w0 (y : ℝ) (hy : y ∈ Icc u v) : 0 ≤ (y - u) * (v - y) / 2 := div_nonneg (mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])) (by norm_num)
  -- the three errors
  have r1 : |∫ y in u..v, (y - u) * (v - y) / 2 * ((deriv U y - a) * lineDensity U y)| ≤ δ ^ 3 / 12 * (2 * δ * (E * P)) := by
    rw [← h.integral_quad u v, ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le huv.le (ae_of_all _ fun y hy => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hy' : y ∈ Icc u v := ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w0 y hy'), abs_of_pos (h.density_pos y)]
    have k1 := h.abs_deriv_sub_le x y
    have k2 : |y - x| ≤ δ := abs_le.2 ⟨by linarith [hx.2, hy'.1], by linarith [hx.1, hy'.2]⟩
    have k3 := (h.density_ratio hδ hosc hx hy').2
    have k4 := h.density_pos y
    have := w0 y hy'
    gcongr; linarith
  have r2 : |∫ y in u..v, (y - u) * (v - y) / 2 * (lineDensity U y - P)| ≤ δ ^ 3 / 12 * (E * ((1 + |a|) * δ) * P) := by
    rw [← h.integral_quad u v, ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le huv.le (ae_of_all _ fun y hy => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hy' : y ∈ Icc u v := ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 y hy')]
    exact mul_le_mul_of_nonneg_left (m2 y hy') (w0 y hy')
  have r3 : |∫ y in u..v, (lineDensity U y - P)| ≤ δ * (E * ((1 + |a|) * δ) * P) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := fun y => lineDensity U y - P) (C := E * ((1 + |a|) * δ) * P)
      fun y hy => by rw [uIoc_of_le huv.le] at hy; exact m2 y ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_of_pos hd] at this; linarith
  -- the identity
  have key : p.meas.real (cell u v) * ((u + v) / 2 - cellMean p.meas u v - a * δ ^ 2 / 12) =
      (∫ y in u..v, (y - u) * (v - y) / 2 * ((deriv U y - a) * lineDensity U y)) + a * (∫ y in u..v, (y - u) * (v - y) / 2 * (lineDensity U y - P)) -
        a * δ ^ 2 / 12 * ∫ y in u..v, (lineDensity U y - P) := by
    have e1 : (∫ y in u..v, (y - u) * (v - y) / 2 * ((deriv U y - a) * lineDensity U y)) = p.meas.real (cell u v) * ((u + v) / 2 - cellMean p.meas u v) -
        a * ∫ y in u..v, (y - u) * (v - y) / 2 * lineDensity U y := by
      rw [h.mid_sub_mean huv, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      congr 1; funext y; ring
    have e2 : ∫ y in u..v, (y - u) * (v - y) / 2 * (lineDensity U y - P) = (∫ y in u..v, (y - u) * (v - y) / 2 * lineDensity U y) - δ ^ 3 / 12 * P := by
      rw [← h.integral_quad u v, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      congr 1; funext y; ring
    have e3 : ∫ y in u..v, (lineDensity U y - P) = p.meas.real (cell u v) - δ * P := by
      rw [h.mass_cell huv.le, intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (by simp), intervalIntegral.integral_const, smul_eq_mul]
    rw [e1, e2, e3]; ring
  have k : p.meas.real (cell u v) * |(u + v) / 2 - cellMean p.meas u v - a * δ ^ 2 / 12| ≤ E * P * δ ^ 4 * (1 + a ^ 2) := by
    have e0 (t : ℝ) : p.meas.real (cell u v) * |t| = |p.meas.real (cell u v) * t| := by rw [abs_mul, abs_of_pos hm]
    rw [e0, key]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    calc _ ≤ δ ^ 3 / 12 * (2 * δ * (E * P)) + |a| * (δ ^ 3 / 12 * (E * ((1 + |a|) * δ) * P)) + |a| * δ ^ 2 / 12 * (δ * (E * ((1 + |a|) * δ) * P)) := by gcongr
      _ = E * P * δ ^ 4 * ((1 + |a| + |a| ^ 2) / 6) := by ring
      _ ≤ _ := by gcongr; rw [← sq_abs a]; nlinarith [sq_nonneg (1 - |a|), abs_nonneg a]
  refine le_of_mul_le_mul_left (k.trans ?_) hm
  calc E * P * δ ^ 4 * (1 + a ^ 2) = P * δ * (E * δ ^ 3 * (1 + a ^ 2)) := by ring
    _ ≤ E * p.meas.real (cell u v) * (E * δ ^ 3 * (1 + a ^ 2)) := by gcongr
    _ = _ := by ring

end IsRankTarget
end SGF
