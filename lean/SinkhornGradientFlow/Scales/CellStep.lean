module
public import SinkhornGradientFlow.Scales.CellExpansion
public import SinkhornGradientFlow.Scales.Orders

/-! # Consecutive cells

Manuscript, lines 12850–12872: at a cut `x` with adjacent finite lengths `δ₋, δ₊` the logarithms of the sizes of the two
cells differ by `O((1 + U'(x)²) δ₋²)`. As size of a cell we use its length times `p^{1/3}` at its midpoint; it is
comparable with the integral of `p^{1/3}`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- lines 12855–12872, the logarithm of the ratio of two consecutive lengths -/
theorem log_step {B R C : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R) (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ a s t : ℝ, 0 < s → 0 < t → t ≤ R * s → s ≤ R * t →
    (1 + |a|) * s ≤ B → |t - s - a / 6 * (t ^ 2 + s ^ 2)| ≤ C * (1 + a ^ 2) * (t ^ 3 + s ^ 3) →
    |Real.log t - Real.log s - a / 6 * (t + s)| ≤ C' * (1 + a ^ 2) * s ^ 2 := by
  set K : ℝ := (R ^ 2 + 1) + C * (R ^ 3 + 1) * B with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * R * K + C * (R ^ 3 + 1) + 2 * R * K ^ 2, by positivity, fun a s t hs ht h1 h2 h3 h4 => ?_⟩
  set D := t - s with hD
  set e := D - a / 6 * (t ^ 2 + s ^ 2) with he
  have ha := abs_nonneg a
  have e1 : |e| ≤ C * (R ^ 3 + 1) * (1 + a ^ 2) * s ^ 3 := by
    refine h4.trans ?_
    have : t ^ 3 ≤ R ^ 3 * s ^ 3 := by rw [← mul_pow]; gcongr
    calc _ ≤ C * (1 + a ^ 2) * (R ^ 3 * s ^ 3 + s ^ 3) := by gcongr
      _ = _ := by ring
  have t2 : t ^ 2 ≤ R ^ 2 * s ^ 2 := by rw [← mul_pow]; gcongr
  have e2 : |D| ≤ K * (1 + |a|) * s ^ 2 := by
    have k1 : D = e + a / 6 * (t ^ 2 + s ^ 2) := by rw [he]; ring
    have k2 : (1 + a ^ 2) * s ≤ B * (1 + |a|) := by
      calc (1 + a ^ 2) * s ≤ (1 + |a|) * ((1 + |a|) * s) := by rw [← sq_abs a, ← mul_assoc]; gcongr; nlinarith
        _ ≤ (1 + |a|) * B := by gcongr
        _ = _ := by ring
    rw [k1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + s ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc _ ≤ C * (R ^ 3 + 1) * (1 + a ^ 2) * s ^ 3 + |a| / 6 * (R ^ 2 * s ^ 2 + s ^ 2) := by gcongr
      _ = C * (R ^ 3 + 1) * ((1 + a ^ 2) * s) * s ^ 2 + (R ^ 2 + 1) * (|a| / 6) * s ^ 2 := by ring
      _ ≤ C * (R ^ 3 + 1) * (B * (1 + |a|)) * s ^ 2 + (R ^ 2 + 1) * (1 + |a|) * s ^ 2 := by gcongr; linarith
      _ = _ := by rw [hK]; ring
  have e3 : |D / s - a / 6 * (t + s)| ≤ (2 * R * K + C * (R ^ 3 + 1)) * (1 + a ^ 2) * s ^ 2 := by
    have k : D / s - a / 6 * (t + s) = a / 6 * (t / s) * D + e / s := by rw [he, hD]; field_simp; ring
    rw [k]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_div e, abs_of_pos hs, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have k1 : t / s ≤ R := by rw [div_le_iff₀ hs]; exact h1
    calc _ ≤ |a| / 6 * R * (K * (1 + |a|) * s ^ 2) + C * (R ^ 3 + 1) * (1 + a ^ 2) * s ^ 3 / s := by gcongr
      _ = R * K * s ^ 2 * (|a| * (1 + |a|) / 6) + C * (R ^ 3 + 1) * (1 + a ^ 2) * s ^ 2 := by field_simp
      _ ≤ R * K * s ^ 2 * (2 * (1 + a ^ 2)) + C * (R ^ 3 + 1) * (1 + a ^ 2) * s ^ 2 := by
          gcongr; rw [← sq_abs a]; nlinarith [sq_nonneg (1 - |a|)]
      _ = _ := by ring
  have e4 : D ^ 2 / s ^ 2 ≤ 2 * K ^ 2 * (1 + a ^ 2) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← sq_abs D]
    calc _ ≤ (K * (1 + |a|) * s ^ 2) ^ 2 := by gcongr
      _ = K ^ 2 * (1 + |a|) ^ 2 * s ^ 2 * s ^ 2 := by ring
      _ ≤ K ^ 2 * (2 * (1 + a ^ 2)) * s ^ 2 * s ^ 2 := by gcongr; rw [← sq_abs a]; nlinarith [sq_nonneg (1 - |a|)]
      _ = _ := by ring
  have l1 : Real.log t - Real.log s ≤ D / s := by
    rw [← Real.log_div ht.ne' hs.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ht hs)
    have e : D / s = t / s - 1 := by rw [hD]; field_simp
    linarith
  have l2 : D / s - R * (D ^ 2 / s ^ 2) ≤ Real.log t - Real.log s := by
    have k1 := Real.log_le_sub_one_of_pos (div_pos hs ht)
    rw [Real.log_div hs.ne' ht.ne'] at k1
    have k2 : 1 - s / t = D / s - D ^ 2 / (s * t) := by rw [hD]; field_simp; ring
    have k3 : D ^ 2 / (s * t) ≤ R * (D ^ 2 / s ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ D ^ 2 * s)
      linarith
    linarith
  have e4' := mul_le_mul_of_nonneg_left e4 (by linarith : (0 : ℝ) ≤ R)
  have := abs_le.1 e3
  have hp : 0 ≤ R * (2 * K ^ 2 * (1 + a ^ 2) * s ^ 2) := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- the size of a finite cell -/
@[expose] def scaledSize (U : ℝ → ℝ) (u v : ℝ) : ℝ := (v - u) * lineDensity U ((u + v) / 2) ^ (1 / 3 : ℝ)

theorem scaledSize_neg (U : ℝ → ℝ) (u v : ℝ) : scaledSize (fun x => U (-x)) (-v) (-u) = scaledSize U u v := by
  rw [scaledSize, scaledSize, lineDensity_neg, show -((-v + -u) / 2) = (u + v) / 2 by ring]; ring

namespace IsRankTarget

theorem scaledSize_pos {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {u v : ℝ} (huv : u < v) : 0 < scaledSize U u v :=
  mul_pos (sub_pos.2 huv) (Real.rpow_pos_of_pos (h.density_pos _) _)

/-- the logarithms of the sizes of two consecutive finite cells -/
theorem cut_step (B : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ u x v : ℝ, u < x → x < v → x - u ≤ 1 → v - x ≤ 1 →
    (∀ y ∈ Icc u x, (1 + |deriv U y|) * (x - u) ≤ B) → (∀ y ∈ Icc x v, (1 + |deriv U y|) * (v - x) ≤ B) →
    x - cellMean p.meas u x = cellMean p.meas x v - x →
    |Real.log (scaledSize U x v) - Real.log (scaledSize U u x)| ≤ K * (1 + deriv U x ^ 2) * (x - u) ^ 2 := by
  rcases lt_or_ge B 0 with hB | hB
  · refine ⟨0, le_rfl, fun U p h u x v hux hxv _ _ h1 _ _ => absurd (h1 x (right_mem_Icc.2 hux.le)) (not_le.2 (hB.trans_le ?_))⟩
    have := sub_pos.2 hux; positivity
  set E := Real.exp B with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hB
  obtain ⟨C', hC', hlog⟩ := log_step (B := B) (R := 2 * E) (C := 2 * E ^ 2) hB (by linarith) (by positivity)
  refine ⟨C' + (1 + (2 * E) ^ 2) / 12, by positivity, fun U p h u x v hux hxv d1 d2 o1 o2 bal => ?_⟩
  set a := deriv U x with ha
  have m1 := h.mean_ends hux d1 o1
  have m2 := h.mean_ends hxv d2 o2
  have c1 := h.potential.lt_cellMean (EReal.coe_lt_coe_iff.2 hux)
  have c2 := h.potential.cellMean_lt (EReal.coe_lt_coe_iff.2 hxv)
  have s0 : 0 < x - u := by linarith
  have t0 : 0 < v - x := by linarith
  have r1 : x - u ≤ 2 * E * (v - x) := by
    have := m1.2; rw [inv_mul_le_iff₀ (by positivity)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have r2 : v - x ≤ 2 * E * (x - u) := by
    have := m2.1; rw [inv_mul_le_iff₀ (by positivity)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have x1 := h.mean_expansion hux d1 o1 (right_mem_Icc.2 hux.le)
  have x2 := h.mean_expansion hxv d2 o2 (left_mem_Icc.2 hxv.le)
  have k1 := hlog a (x - u) (v - x) s0 t0 r2 r1 (o1 x (right_mem_Icc.2 hux.le)) (by
    have e : v - x - (x - u) - a / 6 * ((v - x) ^ 2 + (x - u) ^ 2) = 2 * (((u + x) / 2 - cellMean p.meas u x - a * (x - u) ^ 2 / 12) +
        ((x + v) / 2 - cellMean p.meas x v - a * (v - x) ^ 2 / 12)) := by linear_combination (-2) * bal
    rw [e, abs_mul, abs_two]
    calc _ ≤ 2 * (E ^ 2 * (1 + a ^ 2) * (x - u) ^ 3 + E ^ 2 * (1 + a ^ 2) * (v - x) ^ 3) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add x1 x2)
      _ = _ := by ring)
  have t1 := h.taylor x ((u + x) / 2)
  have t2 := h.taylor x ((x + v) / 2)
  have ls (u v : ℝ) (huv : u < v) : Real.log (scaledSize U u v) = Real.log (v - u) + 1 / 3 * Real.log (lineDensity U ((u + v) / 2)) := by
    rw [scaledSize, Real.log_mul (sub_pos.2 huv).ne' (Real.rpow_pos_of_pos (h.density_pos _) _).ne', Real.log_rpow (h.density_pos _)]
  have ld (y : ℝ) : Real.log (lineDensity U y) = Real.log (lineDensity U x) - (U y - U x) := by
    rw [h.density_eq x y, Real.log_mul (h.density_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [ls u x hux, ls x v hxv, ld ((u + x) / 2), ld ((x + v) / 2)]
  have v2 : (v - x) ^ 2 ≤ (2 * E) ^ 2 * (x - u) ^ 2 := by rw [← mul_pow]; gcongr
  have q : |-(1 / 3 : ℝ) * ((U ((x + v) / 2) - U x - a * ((x + v) / 2 - x)) - (U ((u + x) / 2) - U x - a * ((u + x) / 2 - x)))| ≤
      (1 + (2 * E) ^ 2) / 12 * (x - u) ^ 2 := by
    have p1 : 0 ≤ (x - u) ^ 2 := sq_nonneg _
    have e1 : ((u + x) / 2 - x) ^ 2 = (x - u) ^ 2 / 4 := by ring
    have e2 : ((x + v) / 2 - x) ^ 2 = (v - x) ^ 2 / 4 := by ring
    rw [e1] at t1; rw [e2] at t2
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (v - x)]
  have fin : Real.log (v - x) + 1 / 3 * (Real.log (lineDensity U x) - (U ((x + v) / 2) - U x)) -
      (Real.log (x - u) + 1 / 3 * (Real.log (lineDensity U x) - (U ((u + x) / 2) - U x))) =
      (Real.log (v - x) - Real.log (x - u) - a / 6 * (v - x + (x - u))) +
      -(1 / 3 : ℝ) * ((U ((x + v) / 2) - U x - a * ((x + v) / 2 - x)) - (U ((u + x) / 2) - U x - a * ((u + x) / 2 - x))) := by ring
  rw [fin]
  refine (abs_add_le _ _).trans ((add_le_add k1 q).trans ?_)
  have : (1 + (2 * E) ^ 2) / 12 * (x - u) ^ 2 ≤ (1 + (2 * E) ^ 2) / 12 * (1 + a ^ 2) * (x - u) ^ 2 := by
    gcongr; refine le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg a])
  calc _ ≤ C' * (1 + a ^ 2) * (x - u) ^ 2 + (1 + (2 * E) ^ 2) / 12 * (1 + a ^ 2) * (x - u) ^ 2 := by gcongr
    _ = _ := by ring

/-- line 12893: growth of the lengths above the mode -/
theorem length_growth {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {B u x v : ℝ} (hux : u < x) (hxv : x < v) (d2 : v - x ≤ 1)
    (o2 : ∀ y ∈ Icc x v, (1 + |deriv U y|) * (v - x) ≤ B) (bal : x - cellMean p.meas u x = cellMean p.meas x v - x) (hu : mode U ≤ u) :
    deriv U x * (v - x) ^ 2 ≤ 6 * Real.exp B * ((v - x) - (x - u)) := by
  have k1 := h.mean_le_mid hux hu
  have k2 := h.mean_le_mid_sub hxv (hu.trans hux.le) d2 o2
  rw [inv_mul_le_iff₀ (by positivity)] at k2
  refine k2.trans ?_
  have : (x + v) / 2 - cellMean p.meas x v ≤ ((v - x) - (x - u)) / 2 := by linarith
  calc _ ≤ 12 * Real.exp B * (((v - x) - (x - u)) / 2) := by gcongr
    _ = _ := by ring

end IsRankTarget
end SGF
