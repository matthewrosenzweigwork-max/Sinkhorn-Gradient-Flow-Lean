module
public import SinkhornGradientFlow.Defs.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian integrals on the line used in the two-site example (lines 3540-3596)

The law `N(0, ε/2)`, its exponential tilt and integration by parts, and the smooth dependence of
`∫ y^m P(σ(α + t y)) dγ` on `(α, t)`, where `σ` is the logistic function and `P` a polynomial.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF Real Polynomial
open scoped NNReal ContDiff
noncomputable section
namespace SGF.Line

variable (ε : Coeff)

/-- the variance `ε/2` -/
def gv : ℝ≥0 := Coeff.nn ε / 2

/-- the law `N(0, ε/2)` -/
def gam : Measure ℝ := gaussianReal 0 (gv ε)

instance : IsProbabilityMeasure (gam ε) := by unfold gam; infer_instance

lemma coe_gv : (gv ε : ℝ) = ε.1 / 2 := by
  simp only [gv, NNReal.coe_div, NNReal.coe_ofNat]; rfl

lemma gv_ne_zero : gv ε ≠ 0 := by
  intro h
  have h1 := congrArg NNReal.toReal h
  rw [coe_gv, NNReal.coe_zero] at h1
  linarith [ε.2]

lemma integrable_pow (n : ℕ) : Integrable (fun y : ℝ => y ^ n) (gam ε) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := gv ε) (n : ℝ≥0)).integrable_norm_pow'
  change Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 (gv ε))
  refine h.mono' (continuous_id.pow n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp

/-- an integrand bounded by a multiple of `|y|^m` is integrable -/
lemma integrable_of_le_pow {f : ℝ → ℝ} (hf : Continuous f) (m : ℕ) (C : ℝ)
    (h : ∀ y, |f y| ≤ C * |y| ^ m) : Integrable f (gam ε) := by
  refine (((integrable_pow ε m).norm).const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
  exact h y

/-- tilting `N(0, v)` by `e^{ty}` shifts it by `tv` -/
lemma integral_tilt (φ : ℝ → ℝ) (t : ℝ) :
    ∫ y, φ y * exp (t * y - t ^ 2 * (ε.1 / 2) / 2) ∂gam ε = ∫ y, φ (y + t * (ε.1 / 2)) ∂gam ε := by
  have hv := gv_ne_zero ε
  simp only [gam, integral_gaussianReal_eq_integral_smul hv, smul_eq_mul]
  rw [← integral_add_right_eq_self (μ := volume) (fun y => gaussianPDFReal 0 (gv ε) y
    * (φ y * exp (t * y - t ^ 2 * (ε.1 / 2) / 2))) (t * (ε.1 / 2))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : gaussianPDFReal 0 (gv ε) (y + t * (ε.1 / 2))
      * exp (t * (y + t * (ε.1 / 2)) - t ^ 2 * (ε.1 / 2) / 2) = gaussianPDFReal 0 (gv ε) y := by
    have h0 : ε.1 ≠ 0 := ε.2.ne'
    simp only [gaussianPDFReal, coe_gv, sub_zero, mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring
  simp only
  rw [← e]
  ring

/-- Gaussian integration by parts -/
lemma integral_stein {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf'c : Continuous f')
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) (hb' : ∀ y, |f' y| ≤ C) :
    ∫ y, y * f y ∂gam ε = ε.1 / 2 * ∫ y, f' y ∂gam ε := by
  have hv := gv_ne_zero ε
  have h0 : ε.1 ≠ 0 := ε.2.ne'
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have i1 : Integrable f' (gam ε) := integrable_of_le_pow ε hf'c 0 C fun y => by simpa using hb' y
  have i2 : Integrable (fun y => y * f y) (gam ε) := by
    refine integrable_of_le_pow ε (continuous_id.mul hfc) 1 C fun y => ?_
    rw [abs_mul, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
  have i3 : Integrable f (gam ε) := integrable_of_le_pow ε hfc 0 C fun y => by simpa using hb y
  have key : ∀ {g : ℝ → ℝ}, Integrable g (gam ε) →
      Integrable fun y => gaussianPDFReal 0 (gv ε) y * g y := by
    intro g hg
    unfold gam at hg
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 (gv ε)) (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hg
    simpa [toReal_gaussianPDF] using hg
  have hd : ∀ y, HasDerivAt (fun y => gaussianPDFReal 0 (gv ε) y * f y)
      (gaussianPDFReal 0 (gv ε) y * f' y - gaussianPDFReal 0 (gv ε) y * (y * f y) * (2 / ε.1)) y := by
    intro y
    have h1 : HasDerivAt (gaussianPDFReal 0 (gv ε))
        (gaussianPDFReal 0 (gv ε) y * (-(2 * y / ε.1))) y := by
      have h2 : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * (gv ε : ℝ))) (-(2 * y / ε.1)) y := by
        have h3 := ((((hasDerivAt_id y).sub_const 0).pow 2).neg).div_const (2 * (gv ε : ℝ))
        refine h3.congr_deriv ?_
        simp only [id_eq, sub_zero, coe_gv]
        push_cast
        field_simp
      have h4 := (h2.exp).const_mul (√(2 * π * (gv ε : ℝ)))⁻¹
      refine h4.congr_deriv ?_
      simp only [gaussianPDFReal]
      ring
    refine (h1.mul (hf y)).congr_deriv ?_
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((key i1).sub ((key i2).mul_const _)) (key i3)
  rw [integral_sub (key i1) ((key i2).mul_const _), integral_mul_const, sub_eq_zero] at hz
  simp only [gam, integral_gaussianReal_eq_integral_smul hv, smul_eq_mul]
  rw [hz]
  field_simp

/-! ### integrals of polynomials of the logistic function -/

/-- derivative of `P ∘ σ` as a polynomial in `σ` -/
def Dq (P : ℝ[X]) : ℝ[X] := P.derivative * (X * (1 - X))

lemma hasDerivAt_sig (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x => P.eval (sigmoid x)) ((Dq P).eval (sigmoid x)) x := by
  refine ((P.hasDerivAt (sigmoid x)).comp x (hasDerivAt_sigmoid x)).congr_deriv ?_
  simp [Dq]

lemma exists_bound_sig (P : ℝ[X]) : ∃ C, 0 ≤ C ∧ ∀ x, |P.eval (sigmoid x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have h : ∀ x, |P.eval (sigmoid x)| ≤ C := fun x => by
    rw [← Real.norm_eq_abs]
    exact hC _ ⟨sigmoid_nonneg x, sigmoid_le_one x⟩
  exact ⟨C, (abs_nonneg _).trans (h 0), h⟩

/-- `∫ y^m P(σ(α + t y)) dγ` -/
def J (m : ℕ) (P : ℝ[X]) (p : ℝ × ℝ) : ℝ := ∫ y, y ^ m * P.eval (sigmoid (p.1 + p.2 * y)) ∂gam ε

lemma continuous_integrand (m : ℕ) (P : ℝ[X]) (p : ℝ × ℝ) :
    Continuous fun y : ℝ => y ^ m * P.eval (sigmoid (p.1 + p.2 * y)) :=
  (continuous_id.pow m).mul (P.continuous.comp (continuous_sigmoid.comp (by fun_prop)))

lemma abs_integrand {P : ℝ[X]} {C : ℝ} (hC : ∀ x, |P.eval (sigmoid x)| ≤ C) (m : ℕ) (p : ℝ × ℝ) (y : ℝ) :
    |y ^ m * P.eval (sigmoid (p.1 + p.2 * y))| ≤ C * |y| ^ m := by
  rw [abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (pow_nonneg (abs_nonneg _) _)

lemma integrable_integrand (m : ℕ) (P : ℝ[X]) (p : ℝ × ℝ) :
    Integrable (fun y : ℝ => y ^ m * P.eval (sigmoid (p.1 + p.2 * y))) (gam ε) := by
  obtain ⟨C, -, hC⟩ := exists_bound_sig P
  exact integrable_of_le_pow ε (continuous_integrand m P p) m C (abs_integrand hC m p)

def J' (m : ℕ) (P : ℝ[X]) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  J ε m (Dq P) p • ContinuousLinearMap.fst ℝ ℝ ℝ + J ε (m + 1) (Dq P) p • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma hasFDerivAt_J (m : ℕ) (P : ℝ[X]) (p : ℝ × ℝ) : HasFDerivAt (J ε m P) (J' ε m P p) p := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_sig (Dq P)
  set F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q y =>
    (y ^ m * (Dq P).eval (sigmoid (q.1 + q.2 * y))) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (y ^ (m + 1) * (Dq P).eval (sigmoid (q.1 + q.2 * y))) • ContinuousLinearMap.snd ℝ ℝ ℝ with hF'
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gam ε) (F' := F')
    (F := fun q y => y ^ m * P.eval (sigmoid (q.1 + q.2 * y))) (x₀ := p) (s := univ)
    (bound := fun y => C * |y| ^ m + C * |y| ^ (m + 1)) univ_mem
    (Eventually.of_forall fun q => (continuous_integrand m P q).aestronglyMeasurable)
    (integrable_integrand ε m P p)
    (((integrable_integrand ε m (Dq P) p).aestronglyMeasurable.smul_const _).add
      ((integrable_integrand ε (m + 1) (Dq P) p).aestronglyMeasurable.smul_const _))
    (Eventually.of_forall fun y q _ => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
          (abs_integrand hC m q y)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
          (abs_integrand hC (m + 1) q y))
    ((((integrable_pow ε m).norm.congr (Eventually.of_forall fun y => by simp)).const_mul C).add
      (((integrable_pow ε (m + 1)).norm.congr (Eventually.of_forall fun y => by simp)).const_mul C))
    (Eventually.of_forall fun y q _ => by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2 * y)
          (ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        (hasFDerivAt_fst).add ((hasFDerivAt_snd).mul_const y)
      have h2 := ((hasDerivAt_sig P _).comp_hasFDerivAt q h1).const_mul (y ^ m)
      refine h2.congr_fderiv ?_
      simp only [hF', smul_add, smul_smul]
      congr 1
      ring_nf)
  refine h.congr_fderiv ?_
  have i1 := (integrable_integrand ε m (Dq P) p).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have i2 := (integrable_integrand ε (m + 1) (Dq P) p).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
  simp only [hF', J', J]
  rw [integral_add i1 i2, integral_smul_const, integral_smul_const]

lemma contDiff_J_nat (n : ℕ) : ∀ (m : ℕ) (P : ℝ[X]), ContDiff ℝ n (J ε m P) := by
  induction n with
  | zero =>
      intro m P
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (hasFDerivAt_J ε m P p).continuousAt)
  | succ n ih =>
      intro m P
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
      refine ⟨J' ε m P, ?_, hasFDerivAt_J ε m P⟩
      exact ((ih m (Dq P)).smul contDiff_const).add ((ih (m + 1) (Dq P)).smul contDiff_const)

lemma contDiff_J (m : ℕ) (P : ℝ[X]) : ContDiff ℝ ∞ (J ε m P) :=
  contDiff_infty.2 fun n => contDiff_J_nat ε n m P

end SGF.Line
