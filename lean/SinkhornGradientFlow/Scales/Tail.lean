module
public import SinkhornGradientFlow.Scales.Mills
public import SinkhornGradientFlow.Quantizer.Balanced

/-! # Tails above the mode

Manuscript, (sc:mills) and lines 12197–12206, in a form that holds at every position above the mode: `U'` is replaced by
`1 + U'`. The last theorems are the consequences for the masses of the tails, uniformly in the target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem deriv_nonneg {y : ℝ} (hy : mode U ≤ y) : 0 ≤ deriv U y := by
  have := h.deriv_mono hy; rwa [h.deriv_mode] at this

/-- moments of the excess for the powers `p^α`, at every position above the mode -/
theorem tail_rpow {α r y : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hy : mode U ≤ y) :
    IntegrableOn (fun z => (z - y) ^ r * lineDensity U z ^ α) (Ioi y) ∧
    ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ^ α ≤ Real.exp α * Real.Gamma (r + 1) / α ^ (r + 1) * (lineDensity U y ^ α / (1 + deriv U y) ^ (r + 1)) ∧
    Real.exp (-(1 + 1 / α)) / (r + 1) / α ^ (r + 1) * (lineDensity U y ^ α / (1 + deriv U y) ^ (r + 1)) ≤
      ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ^ α := by
  have hc := h.contDiff.continuous
  have ha := h.deriv_nonneg hy
  set a := deriv U y with hadef
  have hb : 0 < α * (1 + a) := by positivity
  obtain ⟨g1, g2, g3⟩ := tail_moment (W := fun t => α * (U (t + y) - U y)) (by fun_prop) (κ := α) (r := r) (k := α) hb hα.le hr
    (fun t _ => by
      have := (h.taylor y (t + y)).1; rw [add_sub_cancel_right, ← hadef] at this
      have h2 : (1 + a) * t - 1 ≤ U (t + y) - U y := by nlinarith [sq_nonneg (t - 2)]
      nlinarith)
    (fun t ht => by
      have := (h.taylor y (t + y)).2; rw [add_sub_cancel_right, ← hadef] at this
      have h2 : U (t + y) - U y ≤ (1 + a) * t + t ^ 2 := by nlinarith
      nlinarith)
  have hP : 0 < lineDensity U y ^ α := Real.rpow_pos_of_pos (h.density_pos y) _
  have e : ∀ t : ℝ, (t + y - y) ^ r * lineDensity U (t + y) ^ α = lineDensity U y ^ α * (t ^ r * Real.exp (-(α * (U (t + y) - U y)))) := fun t => by
    rw [add_sub_cancel_right, h.density_rpow α y (t + y)]; ring
  have mp : MeasurePreserving (fun t : ℝ => t + y) (volume.restrict (Ioi 0)) (volume.restrict (Ioi y)) := by
    have := (measurePreserving_add_right volume y).restrict_preimage (measurableSet_Ioi (a := y))
    simpa using this
  have eI : ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ^ α = lineDensity U y ^ α * ∫ t in Ioi (0 : ℝ), t ^ r * Real.exp (-(α * (U (t + y) - U y))) := by
    rw [← mp.integral_comp (measurableEmbedding_addRight y), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ e)
  have e4 : (α * (1 + a)) ^ (r + 1) = α ^ (r + 1) * (1 + a) ^ (r + 1) := Real.mul_rpow hα.le (by positivity)
  rw [e4] at g2 g3
  refine ⟨?_, ?_, ?_⟩
  · rw [IntegrableOn, ← mp.integrable_comp_emb (measurableEmbedding_addRight y)]
    exact (g1.const_mul (lineDensity U y ^ α)).congr (ae_of_all _ fun t => (e t).symm)
  · rw [eI]; refine (mul_le_mul_of_nonneg_left g2 hP.le).trans (le_of_eq (by field_simp))
  · rw [eI]; refine le_trans ?_ (mul_le_mul_of_nonneg_left g3 hP.le)
    have : α / (α * (1 + a)) ^ 2 ≤ 1 / α := by
      rw [div_le_div_iff₀ (by positivity) hα]; nlinarith [mul_pos hα hα, mul_nonneg (mul_pos hα hα).le ha, mul_nonneg (mul_nonneg (mul_pos hα hα).le ha) ha]
    calc _ = lineDensity U y ^ α * (Real.exp (-(1 + 1 / α)) / (r + 1) / (α ^ (r + 1) * (1 + a) ^ (r + 1))) := by field_simp
      _ ≤ _ := by gcongr

/-- the mass above a position above the mode -/
theorem tail_mass {y : ℝ} (hy : mode U ≤ y) : Real.exp (-2) * (lineDensity U y / (1 + deriv U y)) ≤ p.meas.real (Ioi y) ∧
    p.meas.real (Ioi y) ≤ Real.exp 1 * (lineDensity U y / (1 + deriv U y)) := by
  obtain ⟨-, g2, g3⟩ := h.tail_rpow one_pos le_rfl hy
  rw [h.potential.real_density measurableSet_Ioi]
  simp only [Real.rpow_zero, one_mul, Real.rpow_one, zero_add, Real.Gamma_one, mul_one, div_one, Real.one_rpow] at g2 g3
  norm_num at g2 g3
  exact ⟨g3, g2⟩

/-- `1 + log(1/Q)` has the order of `(1 + U')²`, for the mass `Q` above a position above the mode -/
theorem tail_log {y : ℝ} (hy : mode U ≤ y) : (1 + deriv U y) ^ 2 ≤ 36 * (1 + Real.log (1 / p.meas.real (Ioi y))) ∧
    1 + Real.log (1 / p.meas.real (Ioi y)) ≤ 9 * (1 + deriv U y) ^ 2 := by
  obtain ⟨g3, g2⟩ := h.tail_mass hy
  have ha := h.deriv_nonneg hy
  have hd := h.density_pos y
  have h1 := h.abs_deriv y
  rw [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.2 hy)] at h1
  have hD : 0 ≤ y - mode U := sub_nonneg.2 hy
  set a := deriv U y with hadef
  have hQ : 0 < p.meas.real (Ioi y) := lt_of_lt_of_le (by positivity) g3
  have hQ1 : p.meas.real (Ioi y) ≤ 1 := measureReal_le_one
  rw [one_div, Real.log_inv]
  have k1 : Real.log (p.meas.real (Ioi y)) ≤ 1 - a ^ 2 / 16 := by
    rw [Real.log_le_iff_le_exp hQ]
    refine g2.trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (div_le_self hd.le (by linarith)).trans ((h.density_le y).trans (Real.exp_le_exp.2 ?_))
    nlinarith
  have k2 : -4 - 4 * a ^ 2 - a ≤ Real.log (p.meas.real (Ioi y)) := by
    rw [Real.le_log_iff_exp_le hQ]
    refine le_trans ?_ g3
    have h4 : Real.exp (-2) ≤ 1 / 4 := by
      have := Real.exp_one_gt_d9
      have e : Real.exp (-2) = (Real.exp 1 * Real.exp 1)⁻¹ := by rw [← Real.exp_add, ← Real.exp_neg]; norm_num
      rw [e, one_div]; gcongr; nlinarith
    calc Real.exp (-4 - 4 * a ^ 2 - a) = Real.exp (-2) * (Real.exp (-2) * Real.exp (-(4 * a ^ 2)) * Real.exp (-a)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2) * (1 / 4 * Real.exp (-(y - mode U) ^ 2) * (1 + a)⁻¹) := by
          gcongr
          · nlinarith
          · rw [Real.exp_neg]; gcongr; linarith [Real.add_one_le_exp a]
      _ ≤ _ := by rw [← div_eq_mul_inv]; gcongr; exact h.le_density y
  have k3 : Real.log (p.meas.real (Ioi y)) ≤ 0 := Real.log_nonpos hQ.le hQ1
  constructor <;> nlinarith [sq_nonneg (a - 1)]

/-- the density at a position above the mode has the order `Q √(1 + log(1/Q))` for the mass `Q` above it -/
theorem density_tail {y : ℝ} (hy : mode U ≤ y) :
    (3 * Real.exp 1)⁻¹ * (p.meas.real (Ioi y) * √(1 + Real.log (1 / p.meas.real (Ioi y)))) ≤ lineDensity U y ∧
    lineDensity U y ≤ 6 * Real.exp 2 * (p.meas.real (Ioi y) * √(1 + Real.log (1 / p.meas.real (Ioi y)))) := by
  obtain ⟨g3, g2⟩ := h.tail_mass hy
  obtain ⟨l1, l2⟩ := h.tail_log hy
  have ha := h.deriv_nonneg hy
  have hd := h.density_pos y
  set a := deriv U y with hadef
  set Q := p.meas.real (Ioi y) with hQdef
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) g3
  have s1 : √(1 + Real.log (1 / Q)) ≤ 3 * (1 + a) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have s2 : 1 + a ≤ 6 * √(1 + Real.log (1 / Q)) := by
    have : ((1 + a) / 6) ≤ √(1 + Real.log (1 / Q)) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at g2
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at g3
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    calc Q * √(1 + Real.log (1 / Q)) ≤ Q * (3 * (1 + a)) := by gcongr
      _ ≤ _ := by nlinarith
  · have : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
    calc lineDensity U y = Real.exp 2 * (Real.exp (-2) * lineDensity U y) := by rw [← mul_assoc, this, one_mul]
      _ ≤ Real.exp 2 * (Q * (1 + a)) := by gcongr
      _ ≤ Real.exp 2 * (Q * (6 * √(1 + Real.log (1 / Q)))) := by gcongr
      _ = _ := by ring

end IsRankTarget
end SGF
