module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.Quantizer.CellMean
import SinkhornGradientFlow.Stationary.LineWeight
import SinkhornGradientFlow.Generic.LogRatio

/-! # The target of Appendix B: potential, mode and density

Manuscript, lines 12047–12064 and (sc:mills) preliminaries, lines 12180–12184: quadratic bounds for the potential, bounds for
the mode and for the density at the mode, uniform in the target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

theorem le_of_deriv_sign {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {y : ℝ} (h1 : ∀ z > y, 0 ≤ f' z) (h2 : ∀ z < y, f' z ≤ 0) (z : ℝ) :
    f y ≤ f z := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  rcases le_total y z with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Ici y) hc.continuousOn hd.differentiableOn (fun x hx => ?_) (mem_Ici.2 le_rfl) h h
    rw [(hf x).deriv]; rw [interior_Ici] at hx; exact h1 x hx
  · refine antitoneOn_of_deriv_nonpos (convex_Iic y) hc.continuousOn hd.differentiableOn (fun x hx => ?_) h (mem_Iic.2 le_rfl) h
    rw [(hf x).deriv]; rw [interior_Iic] at hx; exact h2 x hx

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem hasDerivAt (y : ℝ) : HasDerivAt U (deriv U y) y := ((h.contDiff.differentiable (by norm_num)) y).hasDerivAt

theorem hasDerivAt_deriv (y : ℝ) : ∃ a, 1 / 2 ≤ a ∧ a ≤ 2 ∧ HasDerivAt (deriv U) a y := by
  have h1 : ContDiff ℝ 1 (deriv U) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) U by have := h.contDiff; rwa [show (2 : ℕ∞ω) = 1 + 1 by norm_num] at this)).2.2
  have e : iteratedFDeriv ℝ 2 U y ![1, 1] = deriv (deriv U) y := by
    have := iteratedDeriv_eq_iteratedFDeriv (𝕜 := ℝ) (n := 2) (f := U) (x := y)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [this]; congr 1; funext i; fin_cases i <;> rfl
  refine ⟨deriv (deriv U) y, ?_, ?_, ((h1.differentiable (by norm_num)) y).hasDerivAt⟩
  · have := h.ge y 1; rw [e] at this; simpa using this
  · have := h.le y 1; rw [e] at this; simpa using this

/-- the derivative grows at a rate between `1/2` and `2` -/
theorem deriv_sub {x y : ℝ} (hxy : x ≤ y) : (y - x) / 2 ≤ deriv U y - deriv U x ∧ deriv U y - deriv U x ≤ 2 * (y - x) := by
  choose a h1 h2 h3 using h.hasDerivAt_deriv
  have hc : Continuous (deriv U) := continuous_iff_continuousAt.2 fun x => (h3 x).continuousAt
  have k1 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_univ (𝕜 := ℝ)) (f := deriv U) hc.continuousOn (fun x _ => (h3 x).differentiableAt.differentiableWithinAt)
    (C := 1 / 2) (fun x _ => by rw [(h3 x).deriv]; exact h1 x) x (mem_univ x) y (mem_univ y) hxy
  have k2 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_univ (𝕜 := ℝ)) (f := deriv U) hc.continuousOn (fun x _ => (h3 x).differentiableAt.differentiableWithinAt)
    (C := 2) (fun x _ => by rw [(h3 x).deriv]; exact h2 x) x (mem_univ x) y (mem_univ y) hxy
  constructor <;> linarith

theorem deriv_mono : Monotone (deriv U) := fun x y hxy => by linarith [(h.deriv_sub hxy).1]

theorem continuous_deriv : Continuous (deriv U) := by
  choose a h1 h2 h3 using h.hasDerivAt_deriv
  exact continuous_iff_continuousAt.2 fun x => (h3 x).continuousAt

theorem abs_deriv_sub_le (x y : ℝ) : |deriv U y - deriv U x| ≤ 2 * |y - x| := by
  rcases le_total x y with hxy | hxy
  · have := h.deriv_sub hxy
    rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith)]; exact this.2
  · have := h.deriv_sub hxy
    rw [abs_of_nonpos (by linarith [this.1]), abs_of_nonpos (by linarith)]; linarith [this.2]

/-- second-order bounds -/
theorem taylor (y z : ℝ) : (z - y) ^ 2 / 4 ≤ U z - U y - deriv U y * (z - y) ∧ U z - U y - deriv U y * (z - y) ≤ (z - y) ^ 2 := by
  have e (c x : ℝ) : HasDerivAt (fun x => U x - deriv U y * (x - y) - c * (x - y) ^ 2) (deriv U x - deriv U y - c * (2 * (x - y))) x := by
    have h1 := (h.hasDerivAt x).sub (((hasDerivAt_id' x).sub_const y).const_mul (deriv U y))
    have h2 := (((hasDerivAt_id' x).sub_const y).fun_pow 2).const_mul c
    exact (h1.sub h2).congr_deriv (by simp)
  constructor
  · have := le_of_deriv_sign (e (1 / 4)) (y := y) (fun z hz => by linarith [(h.deriv_sub (le_of_lt hz)).1]) (fun z hz => by linarith [(h.deriv_sub hz.le).1]) z
    simp only [sub_self] at this; linarith
  · have := le_of_deriv_sign (fun x => (e 1 x).neg) (y := y) (fun z hz => by linarith [(h.deriv_sub (le_of_lt hz)).2]) (fun z hz => by linarith [(h.deriv_sub hz.le).2]) z
    simp only [Pi.neg_apply, sub_self] at this; linarith

theorem exists_mode : ∃ y, deriv U y = 0 := by
  have h1 := h.deriv_sub (x := 0) (y := 2 * |deriv U 0|) (by positivity)
  have h2 := h.deriv_sub (x := -(2 * |deriv U 0|)) (y := 0) (by linarith [abs_nonneg (deriv U 0)])
  exact mem_range_of_exists_le_of_exists_ge h.continuous_deriv ⟨-(2 * |deriv U 0|), by linarith [h2.1, le_abs_self (deriv U 0)]⟩
    ⟨2 * |deriv U 0|, by linarith [h1.1, neg_abs_le (deriv U 0)]⟩

end IsRankTarget

/-- the mode of the target -/
@[expose] def mode (U : ℝ → ℝ) : ℝ := open scoped Classical in if h : ∃ y, deriv U y = 0 then h.choose else 0

theorem lineDensity_pos {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) (y : ℝ) : 0 < lineDensity U y :=
  div_pos (Real.exp_pos _) (integral_exp_pos hp.integrable_exp_neg_line)

theorem HasPotential.meas_eq_density {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) :
    p.meas = volume.withDensity fun y => ENNReal.ofReal (lineDensity U y) := by
  rw [hp.density.2]; congr 1; funext y; rw [lineDensity, div_eq_inv_mul]

theorem HasPotential.setIntegral_density {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) {s : Set ℝ} (hs : MeasurableSet s) (F : ℝ → ℝ) :
    ∫ y in s, F y ∂p.meas = ∫ y in s, F y * lineDensity U y := by
  rw [show p.meas = _ from hp, setIntegral_tilted]
  refine setIntegral_congr_fun hs fun y _ => ?_
  simp only [smul_eq_mul, lineDensity]; ring

theorem HasPotential.integrable_density_iff {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) (F : ℝ → ℝ) :
    Integrable F p.meas ↔ Integrable fun y => F y * lineDensity U y := by
  rw [show p.meas = _ from hp, integrable_tilted_iff hp.integrable_exp_neg_line]
  have hZ := integral_exp_pos hp.integrable_exp_neg_line
  refine ⟨fun h => (h.div_const (∫ y, Real.exp (-U y))).congr (ae_of_all _ fun y => ?_), fun h => (h.mul_const (∫ y, Real.exp (-U y))).congr (ae_of_all _ fun y => ?_)⟩
  · simp only [smul_eq_mul, lineDensity]; ring
  · simp only [smul_eq_mul, lineDensity]; field_simp

theorem HasPotential.real_density {U : ℝ → ℝ} {p : PTwo ℝ} (hp : HasPotential p U) {s : Set ℝ} (hs : MeasurableSet s) :
    p.meas.real s = ∫ y in s, lineDensity U y := by
  have := hp.setIntegral_density hs fun _ => 1
  simpa using this

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

theorem deriv_mode : deriv U (mode U) = 0 := by rw [mode, dif_pos h.exists_mode]; exact h.exists_mode.choose_spec

/-- `|y - y_*|²/4 ≤ U(y) - U(y_*) ≤ |y - y_*|²` -/
theorem sub_mode (y : ℝ) : (y - mode U) ^ 2 / 4 ≤ U y - U (mode U) ∧ U y - U (mode U) ≤ (y - mode U) ^ 2 := by
  have := h.taylor (mode U) y
  rw [h.deriv_mode, zero_mul, sub_zero] at this; exact this

/-- `|y - y_*|/2 ≤ |U'(y)| ≤ 2|y - y_*|` -/
theorem abs_deriv (y : ℝ) : |y - mode U| / 2 ≤ |deriv U y| ∧ |deriv U y| ≤ 2 * |y - mode U| := by
  have k2 := h.abs_deriv_sub_le (mode U) y
  rw [h.deriv_mode, sub_zero] at k2
  refine ⟨?_, k2⟩
  rcases le_total (mode U) y with hy | hy
  · have := (h.deriv_sub hy).1; rw [h.deriv_mode, sub_zero] at this
    rw [abs_of_nonneg (sub_nonneg.2 hy)]; exact this.trans (le_abs_self _)
  · have := (h.deriv_sub hy).1; rw [h.deriv_mode, zero_sub] at this
    rw [abs_of_nonpos (sub_nonpos.2 hy), neg_sub]; exact this.trans (neg_le_abs _)

theorem density_eq (x y : ℝ) : lineDensity U y = lineDensity U x * Real.exp (-(U y - U x)) := by
  rw [lineDensity, lineDensity, div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring

theorem density_pos (y : ℝ) : 0 < lineDensity U y := lineDensity_pos h.potential y

theorem continuous_density : Continuous (lineDensity U) := by
  have := h.contDiff.continuous
  unfold lineDensity; fun_prop

theorem integrable_density : Integrable (lineDensity U) := by
  have := h.potential.integrable_exp_neg_line.div_const (∫ y, Real.exp (-U y)); exact this

theorem density_mode : 1 / 4 ≤ lineDensity U (mode U) ∧ lineDensity U (mode U) ≤ 1 := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have e : (lineDensity U (mode U))⁻¹ = ∫ y, Real.exp (-(U y - U (mode U))) := by
    rw [lineDensity, inv_div, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only; rw [← Real.exp_sub]; congr 1; ring
  have g1 (b : ℝ) (hb : 0 < b) : Integrable fun y : ℝ => Real.exp (-b * (y - mode U) ^ 2) := (integrable_exp_neg_mul_sq hb).comp_sub_right (mode U)
  have g2 (b : ℝ) : ∫ y : ℝ, Real.exp (-b * (y - mode U) ^ 2) = √(Real.pi / b) := by
    rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (-b * y ^ 2)), integral_gaussian]
  have hi : Integrable fun y => Real.exp (-(U y - U (mode U))) := by
    refine (g1 (1 / 4) (by norm_num)).mono' (by have := h.contDiff.continuous; fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]; linarith [(h.sub_mode y).1]
  have l1 : (1 : ℝ) ≤ (lineDensity U (mode U))⁻¹ := by
    rw [e]
    refine le_trans ?_ (integral_mono (g1 1 one_pos) hi fun y => Real.exp_le_exp.2 (by linarith [(h.sub_mode y).2]))
    rw [g2, Real.one_le_sqrt]; linarith
  have l2 : (lineDensity U (mode U))⁻¹ ≤ 4 := by
    rw [e]
    refine (integral_mono hi (g1 (1 / 4) (by norm_num)) fun y => Real.exp_le_exp.2 (by linarith [(h.sub_mode y).1])).trans ?_
    rw [g2]; refine Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h0 := h.density_pos (mode U)
  constructor
  · rw [one_div]; exact inv_le_of_inv_le₀ h0 l2
  · exact (one_le_inv₀ h0).1 l1

theorem density_le (y : ℝ) : lineDensity U y ≤ Real.exp (-((y - mode U) ^ 2 / 4)) := by
  rw [h.density_eq (mode U) y]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le h.density_mode.2).trans (Real.exp_le_exp.2 (by linarith [(h.sub_mode y).1]))

theorem le_density (y : ℝ) : 1 / 4 * Real.exp (-(y - mode U) ^ 2) ≤ lineDensity U y := by
  rw [h.density_eq (mode U) y]
  exact mul_le_mul h.density_mode.1 (Real.exp_le_exp.2 (by linarith [(h.sub_mode y).2])) (Real.exp_pos _).le (h.density_pos _).le

theorem density_le_one (y : ℝ) : lineDensity U y ≤ 1 := (h.density_le y).trans (Real.exp_le_one_iff.2 (by linarith [sq_nonneg (y - mode U)]))

/-- the second moment about the mode is bounded -/
theorem second_moment : ∫ y, (y - mode U) ^ 2 ∂p.meas ≤ 48 := by
  have hπ4 := Real.pi_lt_four
  have := h.potential.setIntegral_density MeasurableSet.univ fun y => (y - mode U) ^ 2
  simp only [Measure.restrict_univ] at this
  rw [this]
  have g1 : Integrable fun y : ℝ => 8 * Real.exp (-(1 / 8) * (y - mode U) ^ 2) := ((integrable_exp_neg_mul_sq (by norm_num)).comp_sub_right (mode U)).const_mul 8
  refine (integral_mono ((h.potential.integrable_density_iff _).1 (integrable_sq_PTwo p _)) g1 fun y => ?_).trans ?_
  · have k1 := h.density_le y
    have k2 : (y - mode U) ^ 2 ≤ 8 * Real.exp ((y - mode U) ^ 2 / 8) := by linarith [Real.add_one_le_exp ((y - mode U) ^ 2 / 8)]
    calc (y - mode U) ^ 2 * lineDensity U y ≤ 8 * Real.exp ((y - mode U) ^ 2 / 8) * Real.exp (-((y - mode U) ^ 2 / 4)) := by
          gcongr
          exact (h.density_pos y).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / 8) * y ^ 2)), integral_gaussian]
    have : √(Real.pi / (1 / 8)) ≤ 6 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith

/-- the mode is bounded -/
theorem abs_mode_le : |mode U| ≤ 7 := by
  have h1 : ∫ y, (y - mode U) ∂p.meas = -mode U := by
    rw [integral_sub (integrable_id_PTwo p) (integrable_const _), h.centered]; simp
  have h2 : (∫ y, (y - mode U) ∂p.meas) ^ 2 ≤ ∫ y, (y - mode U) ^ 2 ∂p.meas := by
    have hv := variance_nonneg (fun y : ℝ => y - mode U) p.meas
    have hm : MemLp (fun y : ℝ => y - mode U) 2 p.meas := p.memLp_id.sub (memLp_const _)
    rw [variance_eq_sub hm] at hv
    simpa using hv
  rw [h1] at h2
  have h3 : mode U ^ 2 ≤ 7 ^ 2 := by linarith [h.second_moment, neg_sq (mode U)]
  exact abs_le_of_sq_le_sq h3 (by norm_num)

end IsRankTarget
end SGF
