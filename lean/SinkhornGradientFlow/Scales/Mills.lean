module
public import SinkhornGradientFlow.Scales.Potential

/-! # Mills-type estimates

Manuscript, (sc:mills), lines 12184–12200: the moments of the excess over a level in the upper tail, for the density and for its
powers, with explicit constants. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- tail integrals of `e^{-W}` when `b t - k ≤ W(t) ≤ b t + κ t²` -/
theorem tail_moment {W : ℝ → ℝ} (hW : Measurable W) {b κ r k : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hr : 0 ≤ r)
    (h1 : ∀ t, 0 ≤ t → b * t - k ≤ W t) (h2 : ∀ t, 0 ≤ t → W t ≤ b * t + κ * t ^ 2) :
    IntegrableOn (fun t => t ^ r * Real.exp (-W t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t ^ r * Real.exp (-W t) ≤ Real.exp k * (Real.Gamma (r + 1) / b ^ (r + 1)) ∧
    Real.exp (-(1 + κ / b ^ 2)) / (r + 1) / b ^ (r + 1) ≤ ∫ t in Ioi (0 : ℝ), t ^ r * Real.exp (-W t) := by
  have g1 : IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-(b * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := r) (p := 1) (b := b) (by linarith) one_pos hb
    simpa [neg_mul] using this
  have hle (t : ℝ) (ht : 0 < t) : t ^ r * Real.exp (-W t) ≤ Real.exp k * (t ^ r * Real.exp (-(b * t))) := by
    rw [mul_left_comm, ← Real.exp_add]
    gcongr; linarith [h1 t ht.le]
  have gi : IntegrableOn (fun t => t ^ r * Real.exp (-W t)) (Ioi 0) := by
    refine Integrable.mono' (g1.const_mul (Real.exp k)) (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have ht : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle t ht
  refine ⟨gi, ?_, ?_⟩
  · refine (setIntegral_mono_on gi (g1.const_mul (Real.exp k)) measurableSet_Ioi fun t ht => hle t ht).trans ?_
    · have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := r + 1) (r := b) (by linarith) hb
      rw [add_sub_cancel_right] at this
      rw [integral_const_mul, this, Real.div_rpow zero_le_one hb.le, Real.one_rpow]; exact le_of_eq (by ring)
  · have e : ∫ t in Ioc (0 : ℝ) b⁻¹, t ^ r * Real.exp (-(1 + κ / b ^ 2)) = Real.exp (-(1 + κ / b ^ 2)) / (r + 1) / b ^ (r + 1) := by
      rw [integral_mul_const, ← intervalIntegral.integral_of_le (by positivity), integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), Real.inv_rpow hb.le]
      field_simp; ring
    rw [← e]
    refine (setIntegral_mono_on ?_ (gi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_).trans
      (setIntegral_mono_set gi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)) (ae_of_all _ fun _ hx => Ioc_subset_Ioi_self hx))
    · refine Integrable.mul_const ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · have k1 : b * t ≤ 1 := by have := mul_le_mul_of_nonneg_left ht.2 hb.le; rwa [mul_inv_cancel₀ hb.ne'] at this
      have k2 : κ * t ^ 2 ≤ κ / b ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]; gcongr; exacts [ht.1.le, ht.2]
      have := ht.1
      gcongr; linarith [h2 t ht.1.le]
    · have ht : (0 : ℝ) < t := ht
      simp only [Pi.zero_apply]; positivity

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem density_rpow (α x y : ℝ) : lineDensity U y ^ α = lineDensity U x ^ α * Real.exp (-(α * (U y - U x))) := by
  rw [h.density_eq x y, Real.mul_rpow (h.density_pos x).le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

/-- (sc:mills) for the powers `p^α`, in every position where the potential increases -/
theorem mills_rpow {α r y : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hy : 0 < deriv U y) :
    IntegrableOn (fun z => (z - y) ^ r * lineDensity U z ^ α) (Ioi y) ∧
    ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ^ α ≤ Real.Gamma (r + 1) * (lineDensity U y ^ α / (α * deriv U y) ^ (r + 1)) ∧
    Real.exp (-(1 + α / (α * deriv U y) ^ 2)) / (r + 1) * (lineDensity U y ^ α / (α * deriv U y) ^ (r + 1)) ≤
      ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ^ α := by
  have hc := h.contDiff.continuous
  obtain ⟨g1, g2, g3⟩ := tail_moment (W := fun t => α * (U (t + y) - U y)) (by fun_prop) (b := α * deriv U y) (κ := α) (r := r) (k := 0)
    (by positivity) hα.le hr
    (fun t _ => by have := (h.taylor y (t + y)).1; rw [add_sub_cancel_right] at this; nlinarith [sq_nonneg t])
    (fun t _ => by have := (h.taylor y (t + y)).2; rw [add_sub_cancel_right] at this; nlinarith)
  have hP : 0 < lineDensity U y ^ α := Real.rpow_pos_of_pos (h.density_pos y) _
  have e : ∀ t : ℝ, (t + y - y) ^ r * lineDensity U (t + y) ^ α = lineDensity U y ^ α * (t ^ r * Real.exp (-(α * (U (t + y) - U y)))) := fun t => by
    rw [add_sub_cancel_right, h.density_rpow α y (t + y)]; ring
  have mp : MeasurePreserving (fun t : ℝ => t + y) (volume.restrict (Ioi 0)) (volume.restrict (Ioi y)) := by
    have := (measurePreserving_add_right volume y).restrict_preimage (measurableSet_Ioi (a := y))
    simpa using this
  have eI : ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ^ α = lineDensity U y ^ α * ∫ t in Ioi (0 : ℝ), t ^ r * Real.exp (-(α * (U (t + y) - U y))) := by
    rw [← mp.integral_comp (measurableEmbedding_addRight y), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ e)
  refine ⟨?_, ?_, ?_⟩
  · rw [IntegrableOn, ← mp.integrable_comp_emb (measurableEmbedding_addRight y)]
    exact (g1.const_mul (lineDensity U y ^ α)).congr (ae_of_all _ fun t => (e t).symm)
  · rw [eI]; refine (mul_le_mul_of_nonneg_left g2 hP.le).trans (le_of_eq (by rw [Real.exp_zero]; ring))
  · rw [eI]; refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left g3 hP.le)

/-- (sc:mills): for every `r ≥ 0` the moments of order `r` of the excess over `y ≥ y_* + 1` have the order `p(y)/U'(y)^{r+1}` -/
theorem mills {r y : ℝ} (hr : 0 ≤ r) (hy : mode U + 1 ≤ y) :
    Real.exp (-5) / (r + 1) * (lineDensity U y / deriv U y ^ (r + 1)) ≤ ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ∧
    ∫ z in Ioi y, (z - y) ^ r * lineDensity U z ≤ Real.Gamma (r + 1) * (lineDensity U y / deriv U y ^ (r + 1)) := by
  have ha : 1 / 2 ≤ deriv U y := by have := (h.deriv_sub (by linarith : mode U ≤ y)).1; rw [h.deriv_mode] at this; linarith
  obtain ⟨-, g2, g3⟩ := h.mills_rpow one_pos hr (by linarith : 0 < deriv U y)
  simp only [Real.rpow_one, one_mul] at g2 g3
  refine ⟨le_trans ?_ g3, g2⟩
  have hd := h.density_pos y
  have : 1 / deriv U y ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  gcongr; linarith

end IsRankTarget
end SGF
