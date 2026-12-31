module
public import SinkhornGradientFlow.Interval.TestFlow
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integrals `∫ rⁿ φ(r) e^{xr} dν(r)`

Differentiation in `x` for measures with all exponential moments; used for the functions `u_1`, `v_1` and the kernel in
(sc:kernel)-(sc:column), manuscript lines 11025-11115. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- `∫ rⁿ φ(r) e^{xr} dν(r)` -/
def expInt (ν : Measure ℝ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := ∫ r, r ^ n * φ r * Real.exp (x * r) ∂ν

/-- all exponential moments are finite -/
def AllExp (ν : Measure ℝ) : Prop := ∀ x : ℝ, Integrable (fun r => Real.exp (x * r)) ν

theorem abs_pow_mul_exp_le (n : ℕ) (x r : ℝ) :
    |r| ^ n * Real.exp (x * r) ≤ n.factorial * (Real.exp ((x + 1) * r) + Real.exp ((x - 1) * r)) := by
  have h1 := Real.pow_div_factorial_le_exp |r| (abs_nonneg r) n
  rw [div_le_iff₀ (by positivity), mul_comm] at h1
  have h2 : Real.exp |r| ≤ Real.exp r + Real.exp (-r) := by
    rcases abs_cases r with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [Real.exp_pos r, Real.exp_pos (-r)]
  calc _ ≤ n.factorial * (Real.exp r + Real.exp (-r)) * Real.exp (x * r) := by
        gcongr; exact h1.trans (by gcongr)
    _ = _ := by
        rw [show (x + 1) * r = r + x * r by ring, show (x - 1) * r = -r + x * r by ring, Real.exp_add, Real.exp_add]; ring

namespace AllExp
variable {ν : Measure ℝ} (h : AllExp ν) {φ : ℝ → ℝ} {M : ℝ} (hφ : AEStronglyMeasurable φ ν) (hM : ∀ r, |φ r| ≤ M)
include h

theorem mono {ν' : Measure ℝ} (hle : ν' ≤ ν) : AllExp ν' := fun x => (h x).mono_measure hle

theorem isFiniteMeasure : IsFiniteMeasure ν := by
  have := h 0
  simp only [zero_mul, Real.exp_zero] at this
  exact (integrable_const_iff.1 this).resolve_left one_ne_zero

theorem integrable_pow (n : ℕ) (x : ℝ) : Integrable (fun r => |r| ^ n * Real.exp (x * r)) ν :=
  (((h (x + 1)).add (h (x - 1))).const_mul (n.factorial : ℝ)).mono' (by fun_prop) (.of_forall fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact abs_pow_mul_exp_le n x r)

include hφ hM

theorem integrable (n : ℕ) (x : ℝ) : Integrable (fun r => r ^ n * φ r * Real.exp (x * r)) ν := by
  refine ((h.integrable_pow n x).const_mul M).mono' (by fun_prop) (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ |r| ^ n * M * Real.exp (x * r) := by gcongr; exact hM r
    _ = _ := by ring

theorem hasDerivAt (n : ℕ) (x : ℝ) : HasDerivAt (expInt ν φ n) (expInt ν φ (n + 1) x) x := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun x r => r ^ n * φ r * Real.exp (x * r))
    (F' := fun x r => r ^ (n + 1) * φ r * Real.exp (x * r)) (s := Metric.ball x 1)
    (bound := fun r => M * (|r| ^ (n + 1) * Real.exp ((x + 1) * r) + |r| ^ (n + 1) * Real.exp ((x - 1) * r))) (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun x => (h.integrable hφ hM n x).aestronglyMeasurable) (h.integrable hφ hM n x)
    (h.integrable hφ hM (n + 1) x).aestronglyMeasurable (.of_forall fun r y hy => ?_)
    (((h.integrable_pow (n + 1) (x + 1)).add (h.integrable_pow (n + 1) (x - 1))).const_mul M) (.of_forall fun r y _ => ?_)).2
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), ← mul_add]
    have h1 : Real.exp (y * r) ≤ Real.exp ((x + 1) * r) + Real.exp ((x - 1) * r) := by
      rcases le_total 0 r with h0 | h0
      · have : Real.exp (y * r) ≤ Real.exp ((x + 1) * r) := Real.exp_le_exp.2 (by nlinarith)
        linarith [Real.exp_pos ((x - 1) * r)]
      · have : Real.exp (y * r) ≤ Real.exp ((x - 1) * r) := Real.exp_le_exp.2 (by nlinarith)
        linarith [Real.exp_pos ((x + 1) * r)]
    calc _ ≤ |r| ^ (n + 1) * M * (Real.exp ((x + 1) * r) + Real.exp ((x - 1) * r)) := by gcongr; exact hM r
      _ = _ := by ring
  · refine (((hasDerivAt_mul_const (x := y) r).exp).const_mul (r ^ n * φ r)).congr_deriv ?_
    ring

theorem continuous (n : ℕ) : Continuous (expInt ν φ n) :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt hφ hM n x).continuousAt

end AllExp

/-- `e^{-W} dr` -/
def lineMeasure (W : ℝ → ℝ) : Measure ℝ := volume.withDensity fun r => ENNReal.ofReal (Real.exp (-W r))

theorem integral_lineMeasure {W : ℝ → ℝ} (hW : Continuous W) (f : ℝ → ℝ) :
    ∫ r, f r ∂lineMeasure W = ∫ r, f r * Real.exp (-W r) := by
  have hm : Measurable fun y => Real.exp (-W y) := by fun_prop
  rw [lineMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring

theorem integrable_lineMeasure {W : ℝ → ℝ} (hW : Continuous W) (f : ℝ → ℝ) :
    Integrable f (lineMeasure W) ↔ Integrable fun r => f r * Real.exp (-W r) := by
  have hm : Measurable fun y => Real.exp (-W y) := by fun_prop
  rw [lineMeasure, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring

theorem exp_neg_heatJ_one (W : ℝ → ℝ) (x r : ℝ) :
    Real.exp (-heatJ W 1 x r) = Real.exp (-x ^ 2 / 2) * (Real.exp (x * r) * Real.exp (-W r)) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [heatJ]; ring

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

theorem continuous_W : Continuous W := h.convex.contDiff.continuous

theorem allExp : AllExp (lineMeasure W) := fun x => by
  rw [integrable_lineMeasure h.continuous_W]
  have h1 := (h.isConvexLine_heatJ (τ := 1) ⟨one_pos, le_rfl⟩ x).integrable (PolyGrowth.const 1)
  simp only [one_mul, exp_neg_heatJ_one] at h1
  refine (h1.const_mul (Real.exp (x ^ 2 / 2))).congr (ae_of_all _ fun r => ?_)
  simp only
  rw [← mul_assoc, ← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]

/-- `F = ∫ e^{xr} β(r) dr`, `F'` and so on -/
theorem gaussAvg_one_eq {φ : ℝ → ℝ} (hφ : PolyGrowth φ) (x : ℝ) :
    gaussAvg (fun y => φ y * heatWeight W y) 1 x = heatKernel 1 x * expInt (lineMeasure W) φ 0 x := by
  rw [h.gaussAvg_eq one_pos hφ, expInt, integral_lineMeasure h.continuous_W, heatKernel, mul_assoc (√(2 * Real.pi * 1))⁻¹]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [exp_neg_heatJ_one, pow_zero, one_mul, mul_one]; ring

theorem u_one_eq (x : ℝ) : gaussAvg (heatWeight W) 1 x = heatKernel 1 x * expInt (lineMeasure W) (fun _ => 1) 0 x := by
  have := h.gaussAvg_one_eq (PolyGrowth.const 1) x
  simpa only [one_mul] using this

theorem hasDerivAt_expInt (φ : ℝ → ℝ) (hφ : Measurable φ) {M : ℝ} (hM : ∀ r, |φ r| ≤ M) (n : ℕ) (x : ℝ) :
    HasDerivAt (expInt (lineMeasure W) φ n) (expInt (lineMeasure W) φ (n + 1) x) x :=
  h.allExp.hasDerivAt hφ.aestronglyMeasurable hM n x

omit h in
theorem hasDerivAt_heatKernel_one (x : ℝ) : HasDerivAt (heatKernel 1) (-x * heatKernel 1 x) x := by
  have h1 := (((((hasDerivAt_id x).fun_pow 2).fun_neg).div_const (2 * 1)).exp).const_mul (√(2 * Real.pi * 1))⁻¹
  refine h1.congr_deriv ?_
  simp only [id, heatKernel]; push_cast; ring

theorem expInt_pos (x : ℝ) : 0 < expInt (lineMeasure W) (fun _ => 1) 0 x := by
  have h1 := h.u_pos le_rfl x
  rw [h.u_one_eq] at h1
  exact pos_of_mul_pos_right h1 (by unfold heatKernel; positivity)

/-- `x + b_1(x) = F'(x)/F(x)` -/
theorem add_weightB_one (x : ℝ) : (x + weightB W 1 x) * expInt (lineMeasure W) (fun _ => 1) 0 x =
    expInt (lineMeasure W) (fun _ => 1) 1 x := by
  have hk : 0 < heatKernel 1 x := by unfold heatKernel; positivity
  have hF := h.expInt_pos x
  have h1 := h.hasDerivAt_logU le_rfl x
  have h2 : HasDerivAt (gaussAvg (heatWeight W) 1) (-x * heatKernel 1 x * expInt (lineMeasure W) (fun _ => 1) 0 x +
      heatKernel 1 x * expInt (lineMeasure W) (fun _ => 1) 1 x) x := by
    rw [show gaussAvg (heatWeight W) 1 = _ from funext h.u_one_eq]
    exact (hasDerivAt_heatKernel_one x).fun_mul (h.hasDerivAt_expInt (fun _ => 1) measurable_const (M := 1) (by simp) 0 x)
  have h3 := h1.unique (h2.log (h.u_pos le_rfl x).ne')
  rw [h3, h.u_one_eq]
  field_simp
  ring

end IsHeatWeight
end SGF
