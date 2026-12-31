module
public import SinkhornGradientFlow.Line.CrossShift

/-!
# Estimates for `b` in the two-site example (lines 3555-3593)

With `D = w e^{RY/ε - R²/(4ε)}` one has `ℓ = cD/(1+cD)`; Gaussian tilting gives the first two
moments of `D`, hence `1 ≤ c`, the bound on `c` and `b`, and the bounds on `α'` and `b'`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF Real Polynomial
open scoped NNReal ContDiff
noncomputable section
namespace SGF.Line

variable (ε : Coeff)

/-- `D = w e^{RY/ε - R²/(4ε)}` -/
def Dv (w R y : ℝ) : ℝ := w * exp (R * y / ε.1 - R ^ 2 / (4 * ε.1))

/-- `c = e^{α + R²/(4ε)} / w` -/
def cv (w R : ℝ) : ℝ := exp (crossShift ε w R + R ^ 2 / (4 * ε.1)) / w

/-- `E |Y|` -/
def m1 : ℝ := ∫ y, |y| ∂gam ε

variable {ε} {w R : ℝ}

lemma m1_nonneg : 0 ≤ m1 ε := integral_nonneg fun _ => abs_nonneg _

lemma Dv_pos (hw : 0 < w) (y : ℝ) : 0 < Dv ε w R y := mul_pos hw (exp_pos _)

lemma cv_pos (hw : 0 < w) : 0 < cv ε w R := div_pos (exp_pos _) hw

lemma ell_eq_Dv (hw : 0 < w) (y : ℝ) :
    ell ε (crossShift ε w R) R y = cv ε w R * Dv ε w R y / (1 + cv ε w R * Dv ε w R y) := by
  have h : cv ε w R * Dv ε w R y = exp (crossShift ε w R + R * y / ε.1) := by
    rw [cv, Dv, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hw.ne', ← exp_add]
    congr 1
    ring
  rw [h, ell, neg_sub_left, add_comm (R * y / ε.1), exp_neg]
  have := exp_pos (crossShift ε w R + R * y / ε.1)
  field_simp
  ring

lemma integrable_exp (t : ℝ) : Integrable (fun y => exp (t * y)) (gam ε) :=
  integrable_exp_mul_gaussianReal t

lemma integrable_abs_exp (t : ℝ) : Integrable (fun y => |y| * exp (t * y)) (gam ε) := by
  refine ((integrable_exp (ε := ε) (t + 1)).add (integrable_exp (ε := ε) (t - 1))).mono'
    (continuous_abs.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le), Pi.add_apply,
    add_mul, sub_mul, one_mul, exp_add, exp_sub]
  have h1 : |y| ≤ exp y + (exp y)⁻¹ := by
    rw [← exp_neg]
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [add_one_le_exp y, exp_pos (-y)]
    · linarith [add_one_le_exp (-y), exp_pos y]
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq ?_
  field_simp

lemma Dv_pow (j : ℕ) (y : ℝ) : Dv ε w R y ^ j
    = w ^ j * exp ((j : ℝ) * ((j : ℝ) - 1) * R ^ 2 / (4 * ε.1))
      * exp ((j * R / ε.1) * y - (j * R / ε.1) ^ 2 * (ε.1 / 2) / 2) := by
  have h0 := ε.2.ne'
  rw [Dv, mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

lemma integrable_mul_Dv_pow {φ : ℝ → ℝ} {t : ℝ → ℝ} (j : ℕ)
    (h : Integrable (fun y => φ y * exp ((j * R / ε.1) * y)) (gam ε)) :
    Integrable (fun y => φ y * Dv ε w R y ^ j) (gam ε) := by
  refine (h.const_mul (w ^ j * exp ((j : ℝ) * ((j : ℝ) - 1) * R ^ 2 / (4 * ε.1))
    * exp (-((j * R / ε.1) ^ 2 * (ε.1 / 2) / 2)))).congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [Dv_pow, sub_eq_add_neg ((j * R / ε.1) * y), exp_add]
  ring

/-- `E[φ(Y) D^j] = w^j e^{j(j-1)R²/(4ε)} E[φ(Y + jR/2)]` -/
lemma integral_mul_Dv_pow (φ : ℝ → ℝ) (j : ℕ) :
    ∫ y, φ y * Dv ε w R y ^ j ∂gam ε
      = w ^ j * exp ((j : ℝ) * ((j : ℝ) - 1) * R ^ 2 / (4 * ε.1))
        * ∫ y, φ (y + j * R / 2) ∂gam ε := by
  have h0 := ε.2.ne'
  have e : (j : ℝ) * R / ε.1 * (ε.1 / 2) = j * R / 2 := by field_simp
  rw [← e, ← integral_tilt ε φ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [Dv_pow]
  ring

lemma integral_Dv (hw : 0 < w) : ∫ y, Dv ε w R y ∂gam ε = w := by
  have h := integral_mul_Dv_pow (ε := ε) (w := w) (R := R) (fun _ => 1) 1
  simpa using h

lemma integral_Dv_sq : ∫ y, Dv ε w R y ^ 2 ∂gam ε = w ^ 2 * exp (R ^ 2 / (2 * ε.1)) := by
  have h := integral_mul_Dv_pow (ε := ε) (w := w) (R := R) (fun _ => 1) 2
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at h
  rw [h]
  have h0 := ε.2.ne'
  congr 2
  push_cast
  field_simp
  ring

lemma integral_shift_abs (s : ℝ) : ∫ y, |y + s| ∂gam ε ≤ m1 ε + |s| := by
  have i1 : Integrable (fun y : ℝ => y) (gam ε) := by simpa using integrable_pow ε 1
  refine (integral_mono (i1.add (integrable_const s)).abs (i1.abs.add (integrable_const |s|))
    fun y => abs_add_le y s).trans_eq ?_
  rw [integral_add' i1.abs (integrable_const _)]
  simp [m1]

lemma integrable_Dv (j : ℕ) : Integrable (fun y => Dv ε w R y ^ j) (gam ε) := by
  simpa using integrable_mul_Dv_pow (ε := ε) (w := w) (R := R) (φ := fun _ => 1) (t := id) j
    (by simpa using integrable_exp (ε := ε) (j * R / ε.1))

lemma integrable_abs_Dv (j : ℕ) : Integrable (fun y => |y| * Dv ε w R y ^ j) (gam ε) :=
  integrable_mul_Dv_pow (t := id) j (integrable_abs_exp _)

/-! ### `c`, `b` -/

lemma ell_bounds (α R y : ℝ) : 0 < ell ε α R y ∧ ell ε α R y < 1 := by
  rw [ell_eq]; exact ⟨sigmoid_pos _, sigmoid_lt_one _⟩

lemma ell_le (hw : 0 < w) (y : ℝ) : ell ε (crossShift ε w R) R y ≤ cv ε w R * Dv ε w R y := by
  rw [ell_eq_Dv hw]
  have h := mul_pos (cv_pos (ε := ε) (R := R) hw) (Dv_pos (ε := ε) (R := R) hw y)
  exact div_le_self h.le (by linarith)

lemma integrable_ell_pow (α R : ℝ) (n : ℕ) : Integrable (fun y => ell ε α R y ^ n) (gam ε) := by
  have h := integrable_integrand ε 0 (X ^ n) (α, R / ε.1)
  simpa only [pow_zero, one_mul, eval_pow, eval_X, ← ell_eq] using h

lemma integral_ell (hw : 0 < w) (hw1 : w < 1) :
    ∫ y, ell ε (crossShift ε w R) R y ∂gam ε = w := by
  have := crossShift_spec ε hw hw1 R
  simpa only [J_zero, eval_X, ← ell_eq] using this

lemma one_le_cv (hw : 0 < w) (hw1 : w < 1) : 1 ≤ cv ε w R := by
  have h1 : Integrable (fun y => ell ε (crossShift ε w R) R y) (gam ε) := by
    simpa using integrable_ell_pow (ε := ε) (crossShift ε w R) R 1
  have h2 : Integrable (fun y => Dv ε w R y) (gam ε) := by simpa using integrable_Dv (ε := ε) 1
  have h := integral_mono h1 (h2.const_mul (cv ε w R)) (ell_le hw)
  rw [integral_ell hw hw1, integral_const_mul, integral_Dv hw] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hw

/-- Cauchy–Schwarz step: `c w ≤ w + c E D²` -/
lemma cv_mul_le (hw : 0 < w) (hw1 : w < 1) :
    cv ε w R * w ≤ w + cv ε w R * ∫ y, Dv ε w R y ^ 2 ∂gam ε := by
  set c := cv ε w R with hc
  have hc0 : 0 < c := cv_pos hw
  have h1 : Integrable (fun y => ell ε (crossShift ε w R) R y) (gam ε) := by
    simpa using integrable_ell_pow (ε := ε) (crossShift ε w R) R 1
  have h2 : Integrable (fun y => Dv ε w R y) (gam ε) := by simpa using integrable_Dv (ε := ε) 1
  have h3 := integrable_Dv (ε := ε) (w := w) (R := R) 2
  have hp : ∀ y, 2 * Dv ε w R y
      ≤ ell ε (crossShift ε w R) R y + Dv ε w R y / c + Dv ε w R y ^ 2 := by
    intro y
    have hD := Dv_pos (ε := ε) (R := R) hw y
    have hcD : 0 < 1 + c * Dv ε w R y := by have := mul_pos hc0 hD; linarith
    rw [ell_eq_Dv hw, ← hc]
    have e : c * Dv ε w R y / (1 + c * Dv ε w R y) + Dv ε w R y / c + Dv ε w R y ^ 2
        - 2 * Dv ε w R y = Dv ε w R y * (c * Dv ε w R y + 1 - c) ^ 2
          / (c * (1 + c * Dv ε w R y)) := by
      field_simp
      ring
    have := div_nonneg (mul_nonneg hD.le (sq_nonneg (c * Dv ε w R y + 1 - c)))
      (mul_pos hc0 hcD).le
    linarith
  have i1 : Integrable (fun y => ell ε (crossShift ε w R) R y + Dv ε w R y / c) (gam ε) :=
    h1.add (h2.div_const c)
  have h := integral_mono (h2.const_mul 2) (i1.add h3) hp
  rw [integral_add' i1 h3, integral_add h1 (h2.div_const c), integral_const_mul, integral_div,
    integral_ell hw hw1, integral_Dv hw] at h
  have h4 := mul_le_mul_of_nonneg_left h hc0.le
  have e : c * (w + w / c + ∫ y, Dv ε w R y ^ 2 ∂gam ε)
      = c * w + w + c * ∫ y, Dv ε w R y ^ 2 ∂gam ε := by field_simp
  rw [e] at h4
  linarith

lemma crossB_nonneg (hw : 0 < w) : 0 ≤ crossB ε w R := by
  rw [crossB_eq]
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) hw.le

lemma crossB_le (hw : 0 < w) :
    crossB ε w R ≤ cv ε w R ^ 2 * (∫ y, Dv ε w R y ^ 2 ∂gam ε) / w := by
  rw [crossB_eq, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono (integrable_ell_pow _ _ 2)
    ((integrable_Dv 2).const_mul _) fun y => ?_) hw.le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (ell_bounds _ _ _).1.le (ell_le hw y) 2

/-! ### derivatives -/

/-- differentiating the mass constraint -/
lemma hasDerivAt_crossShift (hw : 0 < w) (hw1 : w < 1) (R : ℝ) :
    HasDerivAt (crossShift ε w)
      (-(J ε 1 (Dq X) (crossShift ε w R, R / ε.1) / ε.1) / J ε 0 (Dq X) (crossShift ε w R, R / ε.1))
      R := by
  have hd : HasDerivAt (crossShift ε w) (deriv (crossShift ε w) R) R :=
    (((contDiff_crossShift ε hw hw1).differentiable (by simp)) R).hasDerivAt
  have h := (hasFDerivAt_J ε 0 X (crossShift ε w R, R / ε.1)).comp_hasDerivAt R
    (hd.prodMk ((hasDerivAt_id R).div_const ε.1))
  have h0 : HasDerivAt (fun R => J ε 0 X (crossShift ε w R, id R / ε.1)) 0 R := by
    refine (hasDerivAt_const R w).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact crossShift_spec ε hw hw1 r
  have e := h.unique h0
  simp only [J', zero_add, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one_div] at e
  have hA := (J_Dq_X_pos ε (crossShift ε w R, R / ε.1)).ne'
  refine hd.congr_deriv ?_
  rw [eq_div_iff hA]
  linear_combination e

lemma hasDerivAt_crossB (hw : 0 < w) (hw1 : w < 1) (R : ℝ) :
    HasDerivAt (crossB ε w)
      ((J ε 0 (Dq (X ^ 2)) (crossShift ε w R, R / ε.1) * deriv (crossShift ε w) R
        + J ε 1 (Dq (X ^ 2)) (crossShift ε w R, R / ε.1) / ε.1) / w) R := by
  have hd : HasDerivAt (crossShift ε w) (deriv (crossShift ε w) R) R :=
    (((contDiff_crossShift ε hw hw1).differentiable (by simp)) R).hasDerivAt
  have h := ((hasFDerivAt_J ε 0 (X ^ 2) (crossShift ε w R, R / ε.1)).comp_hasDerivAt R
    (hd.prodMk ((hasDerivAt_id R).div_const ε.1))).div_const w
  refine h.congr_deriv ?_
  simp only [J', zero_add, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one_div]

lemma J_Dq_X (hw : 0 < w) (hw1 : w < 1) :
    J ε 0 (Dq X) (crossShift ε w R, R / ε.1) = w * (1 - crossB ε w R) := by
  have e : J ε 0 (Dq X) (crossShift ε w R, R / ε.1)
      = J ε 0 X (crossShift ε w R, R / ε.1) - J ε 0 (X ^ 2) (crossShift ε w R, R / ε.1) := by
    simp only [J]
    rw [← integral_sub (integrable_integrand ε 0 X (crossShift ε w R, R / ε.1))
      (integrable_integrand ε 0 (X ^ 2) (crossShift ε w R, R / ε.1))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Dq, derivative_X, one_mul, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
    ring
  rw [e, crossShift_spec ε hw hw1, crossB]
  field_simp

lemma abs_J_Dq_X (hw : 0 < w) (hR : 0 ≤ R) :
    |J ε 1 (Dq X) (crossShift ε w R, R / ε.1)| ≤ cv ε w R * (w * (m1 ε + R / 2)) := by
  have hc := cv_pos (ε := ε) (R := R) hw
  have hi : Integrable (fun y => |y| * Dv ε w R y) (gam ε) := by simpa using integrable_abs_Dv (ε := ε) 1
  have h : ∫ y, |y| * Dv ε w R y ∂gam ε ≤ w * (m1 ε + R / 2) := by
    have e := integral_mul_Dv_pow (ε := ε) (w := w) (R := R) (fun y => |y|) 1
    simp only [pow_one, Nat.cast_one, one_mul, sub_self, mul_zero, zero_mul, zero_div, exp_zero,
      mul_one] at e
    rw [e]
    have := integral_shift_abs (ε := ε) (R / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ R / 2)] at this
    exact mul_le_mul_of_nonneg_left this hw.le
  rw [J_one, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (cv ε w R))
    (Eventually.of_forall fun y => ?_)).trans (by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h hc.le)
  have h1 := ell_bounds (ε := ε) (crossShift ε w R) R y
  have h2 : (Dq X).eval (sigmoid (crossShift ε w R + R / ε.1 * y))
      = ell ε (crossShift ε w R) R y * (1 - ell ε (crossShift ε w R) R y) := by
    simp only [Dq, derivative_X, one_mul, eval_mul, eval_sub, eval_one, eval_X, ell_eq]
  have h7 : 1 - ell ε (crossShift ε w R) R y ≤ 1 := by linarith [h1.1]
  have h8 := (mul_le_of_le_one_right h1.1.le h7).trans (ell_le (ε := ε) (R := R) hw y)
  have h9 : 0 ≤ ell ε (crossShift ε w R) R y * (1 - ell ε (crossShift ε w R) R y) :=
    mul_nonneg h1.1.le (sub_nonneg.2 h1.2.le)
  rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg h9]
  refine (mul_le_mul_of_nonneg_left h8 (abs_nonneg y)).trans_eq ?_
  ring

lemma abs_J_Dq_sq (hw : 0 < w) (hR : 0 ≤ R) (a : ℝ) :
    |J ε 0 (Dq (X ^ 2)) (crossShift ε w R, R / ε.1) * a
        + J ε 1 (Dq (X ^ 2)) (crossShift ε w R, R / ε.1) / ε.1|
      ≤ 2 * cv ε w R ^ 2 * (∫ y, Dv ε w R y ^ 2 ∂gam ε) * (|a| + (m1 ε + R) / ε.1) := by
  have hc := cv_pos (ε := ε) (R := R) hw
  have hε := ε.2
  set c := cv ε w R with hcc
  set E2 := ∫ y, Dv ε w R y ^ 2 ∂gam ε with hE2
  have i2 := integrable_Dv (ε := ε) (w := w) (R := R) 2
  have i3 := integrable_abs_Dv (ε := ε) (w := w) (R := R) 2
  have h3 : ∫ y, |y| * Dv ε w R y ^ 2 ∂gam ε ≤ E2 * (m1 ε + R) := by
    have e := integral_mul_Dv_pow (ε := ε) (w := w) (R := R) (fun y => |y|) 2
    have e' : E2 = w ^ 2 * exp (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * R ^ 2 / (4 * ε.1)) := by
      have e0 := integral_mul_Dv_pow (ε := ε) (w := w) (R := R) (fun _ => 1) 2
      simpa [hE2] using e0
    rw [e, ← e']
    have := integral_shift_abs (ε := ε) (((2 : ℕ) : ℝ) * R / 2)
    have h2 : |((2 : ℕ) : ℝ) * R / 2| = R := by
      push_cast
      rw [mul_div_cancel_left₀ _ two_ne_zero, abs_of_nonneg hR]
    rw [h2] at this
    exact mul_le_mul_of_nonneg_left this (integral_nonneg fun _ => sq_nonneg _)
  set α := crossShift ε w R with hα
  have e : J ε 0 (Dq (X ^ 2)) (α, R / ε.1) * a + J ε 1 (Dq (X ^ 2)) (α, R / ε.1) / ε.1
      = ∫ y, (Dq (X ^ 2)).eval (sigmoid (α + R / ε.1 * y)) * (a + y / ε.1) ∂gam ε := by
    rw [J_zero, J_one, ← integral_mul_const, ← integral_div, ← integral_add]
    · exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    · exact (by simpa only [pow_zero, one_mul] using
        integrable_integrand ε 0 (Dq (X ^ 2)) (α, R / ε.1) : Integrable _ (gam ε)).mul_const _
    · exact (by simpa only [pow_one] using
        integrable_integrand ε 1 (Dq (X ^ 2)) (α, R / ε.1) : Integrable _ (gam ε)).div_const _
  have ib : Integrable (fun y => 2 * c ^ 2 * (|a| * Dv ε w R y ^ 2 + |y| * Dv ε w R y ^ 2 / ε.1))
      (gam ε) := ((i2.const_mul |a|).add (i3.div_const _)).const_mul _
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ib (Eventually.of_forall fun y => ?_)).trans ?_
  · have h1 := ell_bounds (ε := ε) α R y
    have hle : ell ε α R y ≤ c * Dv ε w R y := ell_le hw y
    have hq : (Dq (X ^ 2)).eval (sigmoid (α + R / ε.1 * y))
        = 2 * ell ε α R y ^ 2 * (1 - ell ε α R y) := by
      rw [ell_eq]
      simp only [Dq, derivative_X_sq, eval_mul, eval_sub, eval_one, eval_X, eval_C]
      ring
    have h2 : 2 * ell ε α R y ^ 2 * (1 - ell ε α R y) ≤ 2 * c ^ 2 * Dv ε w R y ^ 2 := by
      have h4 := pow_le_pow_left₀ h1.1.le hle 2
      rw [mul_pow] at h4
      have h5 : 2 * ell ε α R y ^ 2 * (1 - ell ε α R y) ≤ 2 * ell ε α R y ^ 2 :=
        mul_le_of_le_one_right (by positivity) (sub_le_self 1 h1.1.le)
      linarith
    have h6 : |a + y / ε.1| ≤ |a| + |y| / ε.1 := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_div, abs_of_pos hε]
    rw [hq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.2 h1.2.le))]
    refine (mul_le_mul h2 h6 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [integral_const_mul, integral_add (i2.const_mul |a|) (i3.div_const _), integral_const_mul,
      integral_div, ← hE2]
    have h4 : (∫ y, |y| * Dv ε w R y ^ 2 ∂gam ε) / ε.1 ≤ E2 * (m1 ε + R) / ε.1 :=
      div_le_div_of_nonneg_right h3 hε.le
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h4) (by positivity)).trans_eq ?_
    ring

/-- **The estimates for `b` (lines 3555-3593)**, uniform for `R²/ε = log(1/w) + a`, `|a| ≤ M`. -/
theorem crossB_estimates (ε : Coeff) (M : ℝ) : ∃ C > 0, ∃ w₀ > 0, ∀ w R : ℝ, 0 < w → w < w₀ →
    0 < R → |R ^ 2 / ε.1 - log (1 / w)| ≤ M →
    1 ≤ cv ε w R ∧ cv ε w R ≤ 1 + C * √w ∧ crossB ε w R ≤ C * √w ∧
      |deriv (crossShift ε w) R| ≤ C * (1 + R) ∧ |deriv (crossB ε w) R| ≤ C * (1 + R) * √w := by
  have hε := ε.2
  have hm := m1_nonneg (ε := ε)
  set K := exp (M / 2) with hK
  have hK0 : 0 < K := exp_pos _
  set A := 4 * (m1 ε + 1) / ε.1 with hA
  have hA0 : 0 ≤ A := by positivity
  set B := 8 * K * (A + (m1 ε + 1) / ε.1) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨2 * K + 4 * K + A + B + 1, by positivity, min (1 / 2) (1 / (64 * K ^ 2)),
    lt_min (by norm_num) (by positivity), fun w R hw hwlt hR ha => ?_⟩
  set C := 2 * K + 4 * K + A + B + 1 with hC
  have hw1 : w < 1 := hwlt.trans_le ((min_le_left _ _).trans (by norm_num))
  set η := √w * K with hη
  have hsw : 0 < √w := sqrt_pos.2 hw
  have hη8 : η ≤ 1 / 8 := by
    have h1 : w ≤ 1 / (64 * K ^ 2) := hwlt.le.trans (min_le_right _ _)
    have h2 : √w ≤ 1 / (8 * K) := by
      rw [sqrt_le_left (by positivity)]
      refine h1.trans_eq ?_
      field_simp
      ring
    calc η ≤ 1 / (8 * K) * K := mul_le_mul_of_nonneg_right h2 hK0.le
      _ = 1 / 8 := by field_simp
  set E2 := ∫ y, Dv ε w R y ^ 2 ∂gam ε with hE2
  have hE20 : 0 ≤ E2 := integral_nonneg fun _ => sq_nonneg _
  have hE : E2 ≤ η * w := by
    have h1 : R ^ 2 / (2 * ε.1) ≤ M / 2 - log w / 2 := by
      have := (abs_le.1 ha).2
      rw [one_div, log_inv] at this
      have e : R ^ 2 / (2 * ε.1) = R ^ 2 / ε.1 / 2 := by field_simp
      rw [e]; linarith
    have h2 : exp (R ^ 2 / (2 * ε.1)) ≤ K / √w := by
      refine (exp_le_exp.2 h1).trans_eq ?_
      rw [exp_sub, ← log_sqrt hw.le, exp_log hsw]
    rw [hE2, integral_Dv_sq]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    have hss := mul_self_sqrt hw.le
    rw [hη]
    field_simp
    rw [sq_sqrt hw.le]
  set c := cv ε w R with hc
  have hc1 : 1 ≤ c := one_le_cv hw hw1
  have hcle : c * (1 - η) ≤ 1 := by
    have h := cv_mul_le (ε := ε) (R := R) hw hw1
    rw [← hc, ← hE2] at h
    have h2 := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (zero_le_one.trans hc1)))
    have : c * (1 - η) * w ≤ 1 * w := by nlinarith
    exact le_of_mul_le_mul_right this hw
  have hc2 : c ≤ 1 + 2 * η := by nlinarith
  have hc2' : c ≤ 2 := by linarith
  have hcsq : c ^ 2 ≤ 4 := by nlinarith
  have hb : crossB ε w R ≤ 4 * η := by
    refine (crossB_le hw).trans ?_
    rw [← hc, ← hE2, div_le_iff₀ hw]
    calc c ^ 2 * E2 ≤ 4 * (η * w) := mul_le_mul hcsq hE hE20 (by norm_num)
      _ = 4 * η * w := by ring
  have hb2 : crossB ε w R ≤ 1 / 2 := by linarith
  have hα : |deriv (crossShift ε w) R| ≤ A * (1 + R) := by
    rw [(hasDerivAt_crossShift hw hw1 R).deriv, J_Dq_X hw hw1, abs_div, abs_neg, abs_div,
      abs_of_pos hε]
    have h1 : 0 < w * (1 - crossB ε w R) := mul_pos hw (by linarith)
    rw [abs_of_pos h1, div_le_iff₀ h1, div_le_iff₀ hε]
    refine (abs_J_Dq_X hw hR.le).trans ?_
    rw [← hc]
    have h3 : m1 ε + R / 2 ≤ (m1 ε + 1) * (1 + R) := by nlinarith
    have e : A * (1 + R) * (w * (1 - crossB ε w R)) * ε.1
        = 4 * (m1 ε + 1) * (1 + R) * (w * (1 - crossB ε w R)) := by
      rw [hA]; field_simp
    rw [e]
    have h4 : c * (w * (m1 ε + R / 2)) ≤ 2 * (w * ((m1 ε + 1) * (1 + R))) :=
      mul_le_mul hc2' (mul_le_mul_of_nonneg_left h3 hw.le) (by positivity) (by norm_num)
    have h5 : 0 ≤ w * ((m1 ε + 1) * (1 + R)) := by positivity
    nlinarith
  refine ⟨hc1, ?_, ?_, ?_, ?_⟩
  · refine hc2.trans (add_le_add le_rfl ?_)
    have : 2 * η = 2 * K * √w := by rw [hη]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hsw.le
  · refine hb.trans ?_
    have : 4 * η = 4 * K * √w := by rw [hη]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hsw.le
  · exact hα.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by linarith))
  · rw [(hasDerivAt_crossB hw hw1 R).deriv, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    refine (abs_J_Dq_sq hw hR.le _).trans ?_
    rw [← hc, ← hE2]
    have h1 : |deriv (crossShift ε w) R| + (m1 ε + R) / ε.1 ≤ (A + (m1 ε + 1) / ε.1) * (1 + R) := by
      have h2 : (m1 ε + R) / ε.1 ≤ (m1 ε + 1) / ε.1 * (1 + R) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hε.le
      rw [add_mul]
      exact add_le_add hα h2
    have h3 : 2 * c ^ 2 * E2 ≤ 8 * (η * w) := by
      have := mul_le_mul hcsq hE hE20 (by norm_num : (0 : ℝ) ≤ 4)
      nlinarith
    refine (mul_le_mul h3 h1 (by positivity) (by positivity)).trans ?_
    have e : 8 * (η * w) * ((A + (m1 ε + 1) / ε.1) * (1 + R)) = B * (1 + R) * √w * w := by
      rw [hη, hB]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [hC]; linarith [hB0]) (by linarith)) hsw.le) hw.le

end SGF.Line
