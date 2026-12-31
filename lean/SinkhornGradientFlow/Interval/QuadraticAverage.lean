module
public import SinkhornGradientFlow.Stationary.GaussianAverage
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Convolution

/-! # Heat evolution of `e^{κ y²/2}` and the semigroup property of the averages

Used for (sc:kernel), manuscript lines 11025-11094: the growth `(1 - κτ)^{-1/2} exp(κ x² / (2(1 - κτ)))` of the
functions `u_τ`, `w_τ`, `f_τ` is preserved by the heat evolution. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SGF

/-- `(1 - κτ)^{-1/2} exp(κ x² / (2(1 - κτ)))` -/
def quadAvg (κ τ x : ℝ) : ℝ := (√(1 - κ * τ))⁻¹ * Real.exp (κ * x ^ 2 / (2 * (1 - κ * τ)))

theorem gaussAvg_const_mul (φ : ℝ → ℝ) (c τ x : ℝ) : gaussAvg (fun y => c * φ y) τ x = c * gaussAvg φ τ x :=
  integral_const_mul _ _

theorem integral_gaussianReal_std (f : ℝ → ℝ) :
    ∫ z, f z ∂gaussianReal 0 1 = (√(2 * Real.pi))⁻¹ * ∫ z, Real.exp (-z ^ 2 / 2) * f z := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc]

theorem gaussAvg_exp_sq {a τ : ℝ} (hτ : 0 ≤ τ) (h1 : a * τ < 1) (x : ℝ) :
    gaussAvg (fun y => Real.exp (a * y ^ 2 / 2)) τ x = quadAvg a τ x := by
  set q := 1 - a * τ with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hs : √τ ^ 2 = τ := Real.sq_sqrt hτ
  rw [gaussAvg, integral_gaussianReal_std]
  have e : (fun z => Real.exp (-z ^ 2 / 2) * Real.exp (a * (x + √τ * z) ^ 2 / 2)) =
      fun z => Real.exp (a * x ^ 2 / (2 * q)) * Real.exp (-(q / 2) * (z - a * x * √τ / q) ^ 2) := by
    funext z
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have h2 : a * x ^ 2 / (2 * q) + -(q / 2) * (z - a * x * √τ / q) ^ 2 =
        a * x ^ 2 / (2 * q) * (1 - a * √τ ^ 2) - q / 2 * z ^ 2 + a * x * √τ * z := by
      field_simp; ring
    rw [h2, hs, ← hq]
    have h3 : a * x ^ 2 / (2 * q) * q = a * x ^ 2 / 2 := by field_simp
    have h4 : (x + √τ * z) ^ 2 = x ^ 2 + 2 * x * √τ * z + √τ ^ 2 * z ^ 2 := by ring
    rw [h3, h4, hs, hq]; ring
  rw [e, integral_const_mul, integral_sub_right_eq_self (fun z => Real.exp (-(q / 2) * z ^ 2)), integral_gaussian, quadAvg,
    show Real.pi / (q / 2) = 2 * Real.pi / q by field_simp, Real.sqrt_div (by positivity)]
  have : √(2 * Real.pi) ≠ 0 := by positivity
  rw [← hq]
  field_simp

theorem quadAvg_pos {κ τ : ℝ} (h1 : κ * τ < 1) (x : ℝ) : 0 < quadAvg κ τ x := by
  have : 0 < 1 - κ * τ := by linarith
  unfold quadAvg; positivity

theorem continuous_quadAvg (κ τ : ℝ) : Continuous (quadAvg κ τ) := by unfold quadAvg; fun_prop

/-- the semigroup property for these functions -/
theorem gaussAvg_quadAvg {κ t s : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hs : 0 ≤ s) (h1 : κ * (t + s) < 1) (x : ℝ) :
    gaussAvg (quadAvg κ t) s x = quadAvg κ (t + s) x := by
  have hκs : 0 ≤ κ * s := by positivity
  have hq : 0 < 1 - κ * t := by nlinarith
  have hr : 0 < 1 - κ * (t + s) := by linarith
  have e : quadAvg κ t = fun y => (√(1 - κ * t))⁻¹ * Real.exp (κ / (1 - κ * t) * y ^ 2 / 2) := by
    funext y; rw [quadAvg]; congr 2; field_simp
  have h2 : κ / (1 - κ * t) * s < 1 := by rw [div_mul_eq_mul_div, div_lt_one hq]; linarith
  rw [e, gaussAvg_const_mul, gaussAvg_exp_sq hs h2, quadAvg, quadAvg]
  have h3 : 1 - κ / (1 - κ * t) * s = (1 - κ * (t + s)) / (1 - κ * t) := by field_simp; ring
  rw [h3, Real.sqrt_div hr.le, ← mul_assoc]
  congr 1
  · have : √(1 - κ * t) ≠ 0 := by positivity
    field_simp
  · congr 1; field_simp

theorem quadAvg_mono {κ t s x : ℝ} (hκ : 0 ≤ κ) (hts : t ≤ s) (h1 : κ * s < 1) : quadAvg κ t x ≤ quadAvg κ s x := by
  have h2 : κ * t ≤ κ * s := by gcongr
  have h3 : 0 < 1 - κ * s := by linarith
  unfold quadAvg
  gcongr

theorem one_le_quadAvg {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (h1 : κ * t < 1) (x : ℝ) : Real.exp (κ * x ^ 2 / 2) ≤ quadAvg κ t x := by
  have := quadAvg_mono (x := x) hκ ht h1
  simpa [quadAvg] using this

theorem quadAvg_le {κ t : ℝ} (hκ : 0 ≤ κ) (ht : t ≤ 1) (h1 : κ < 1) (x : ℝ) :
    quadAvg κ t x ≤ (√(1 - κ))⁻¹ * Real.exp (κ * x ^ 2 / (2 * (1 - κ))) := by
  simpa [quadAvg] using quadAvg_mono (x := x) hκ ht (by simpa using h1)

/-- the gain in the exponent -/
theorem quadAvg_gain {κ κ' t : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') (ht : t ∈ Icc (0 : ℝ) 1) (h1 : κ' < 1) (x : ℝ) :
    quadAvg κ t x ≤ (√(1 - κ))⁻¹ * Real.exp (-((κ' - κ) * x ^ 2 / 2)) * quadAvg κ' t x := by
  have a1 : κ * t ≤ κ := mul_le_of_le_one_right hκ ht.2
  have a2 : κ' * t ≤ κ' := mul_le_of_le_one_right (hκ.trans hκ') ht.2
  have a3 : 0 ≤ κ' * t := mul_nonneg (hκ.trans hκ') ht.1
  have q1 : 0 < 1 - κ * t := by linarith
  have q2 : 0 < 1 - κ' * t := by linarith
  have q0 : 0 < 1 - κ := by linarith
  have h2 : κ / (1 - κ * t) + (κ' - κ) ≤ κ' / (1 - κ' * t) := by
    have e : κ' / (1 - κ' * t) - κ / (1 - κ * t) = (κ' - κ) / ((1 - κ' * t) * (1 - κ * t)) := by
      rw [div_sub_div _ _ q2.ne' q1.ne']; congr 1; ring
    have : κ' - κ ≤ (κ' - κ) / ((1 - κ' * t) * (1 - κ * t)) := by
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ κ * t := mul_nonneg hκ ht.1
      exact mul_le_of_le_one_right (by linarith) (mul_le_one₀ (by linarith) q1.le (by linarith))
    linarith
  have h3 : (1 : ℝ) ≤ (√(1 - κ' * t))⁻¹ := by
    rw [one_le_inv₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (by linarith)).trans (Real.sqrt_one).le
  calc quadAvg κ t x ≤ (√(1 - κ))⁻¹ * Real.exp (κ * x ^ 2 / (2 * (1 - κ * t))) := by unfold quadAvg; gcongr
    _ ≤ (√(1 - κ))⁻¹ * (Real.exp (-((κ' - κ) * x ^ 2 / 2)) * Real.exp (κ' * x ^ 2 / (2 * (1 - κ' * t)))) := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ x ^ 2 / 2)
        have e1 : κ * x ^ 2 / (2 * (1 - κ * t)) = κ / (1 - κ * t) * (x ^ 2 / 2) := by field_simp
        have e2 : κ' * x ^ 2 / (2 * (1 - κ' * t)) = κ' / (1 - κ' * t) * (x ^ 2 / 2) := by field_simp
        rw [e1, e2]; linarith
    _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        exact le_mul_of_one_le_left (Real.exp_pos _).le h3

theorem gaussAvg_eq_map (φ : ℝ → ℝ) (hφ : Continuous φ) {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    gaussAvg φ τ x = ∫ y, φ (x + y) ∂gaussianReal 0 τ.toNNReal := by
  have h1 : (gaussianReal 0 1).map (fun z => √τ * z) = gaussianReal 0 τ.toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hτ, hτ]
  rw [← h1, integral_map (by fun_prop) (by fun_prop)]; rfl

/-- the semigroup property -/
theorem HeatGrowth.gaussAvg_gaussAvg {κ : ℝ} {φ : ℝ → ℝ} (h : HeatGrowth κ φ) (h0 : 0 < κ) (h1 : κ < 1) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hts : t + s ≤ 1) (x : ℝ) : gaussAvg (gaussAvg φ t) s x = gaussAvg φ (t + s) x := by
  have hc := h.1
  rw [gaussAvg_eq_map _ (h.continuous_avg h0 h1 ⟨ht, by linarith⟩) hs, gaussAvg_eq_map _ hc (by positivity),
    Real.toNNReal_add ht hs, add_comm t.toNNReal]
  simp only [gaussAvg_eq_map _ hc ht]
  have e : gaussianReal 0 (s.toNNReal + t.toNNReal) = (gaussianReal 0 s.toNNReal) ∗ (gaussianReal 0 t.toNNReal) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]
  have hi : Integrable (fun y => φ (x + y)) (gaussianReal 0 (s.toNNReal + t.toNNReal)) := by
    have h3 : (gaussianReal 0 1).map (fun z => √(s + t) * z) = gaussianReal 0 (s.toNNReal + t.toNNReal) := by
      rw [gaussianReal_map_const_mul, ← Real.toNNReal_add hs ht]
      congr 1
      · simp
      · ext; simp [Real.sq_sqrt (add_nonneg hs ht), add_nonneg hs ht]
    rw [← h3, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact h.integrable_avg h0 h1 (by linarith) x
  rw [e] at hi ⊢
  rw [integral_conv hi]
  simp only [add_assoc]

end SGF
