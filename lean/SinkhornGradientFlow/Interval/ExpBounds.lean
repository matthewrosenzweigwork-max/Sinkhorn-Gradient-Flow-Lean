module
public import SinkhornGradientFlow.Interval.ExpIntegral
public import SinkhornGradientFlow.Interval.StepLimit
import Mathlib.Tactic

/-! # Growth of exponential integrals of measures with a Gaussian moment

For (sc:count), manuscript lines 10855-10878: Cauchy-type bounds for the derivatives of the entire functions `F`, `G`,
obtained from their integral representation. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- `∫ (1 + |y|) e^{L|y|} dν` -/
def expSize (ν : Measure ℝ) (L : ℝ) : ℝ := ∫ y, (1 + |y|) * Real.exp (L * |y|) ∂ν

namespace AllExp
variable {ν : Measure ℝ} (h : AllExp ν)
include h

theorem integrable_size (L : ℝ) : Integrable (fun y => (1 + |y|) * Real.exp (L * |y|)) ν := by
  have h1 (x : ℝ) : Integrable (fun y => (1 + |y|) * Real.exp (x * y)) ν := by
    refine ((h.integrable_pow 0 x).add (h.integrable_pow 1 x)).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply]; ring
  refine ((h1 L).add (h1 (-L))).mono' (by fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; have : 0 ≤ (1 + y) * Real.exp (-L * y) := by rw [← e]; positivity
    linarith
  · have : 0 ≤ (1 + |y|) * Real.exp (L * y) := by positivity
    rw [e] at this ⊢
    rw [show L * -y = -L * y by ring]; linarith

omit h in
theorem expSize_nonneg (_h : AllExp ν) (L : ℝ) : 0 ≤ expSize ν L := integral_nonneg fun y => by positivity

/-- the bounds of the `k`-th and the `(k+1)`-st derivative of `∫ e^{xy} dν` -/
theorem abs_expInt_le (k : ℕ) {x r ρ : ℝ} (hx : |x| ≤ r) (hρ : 0 < ρ) :
    |expInt ν (fun _ => 1) k x| ≤ k.factorial * (ρ⁻¹) ^ k * expSize ν (ρ + r) ∧
      |expInt ν (fun _ => 1) (k + 1) x| ≤ k.factorial * (ρ⁻¹) ^ k * expSize ν (ρ + r) := by
  have key (y : ℝ) : |y| ^ k * Real.exp (x * y) ≤ k.factorial * (ρ⁻¹) ^ k * Real.exp ((ρ + r) * |y|) := by
    have h1 := Real.pow_div_factorial_le_exp (ρ * |y|) (by positivity) k
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    have h2 : x * y ≤ r * |y| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    calc |y| ^ k * Real.exp (x * y) = (ρ⁻¹) ^ k * (ρ ^ k * |y| ^ k) * Real.exp (x * y) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, one_mul]
      _ ≤ (ρ⁻¹) ^ k * (Real.exp (ρ * |y|) * k.factorial) * Real.exp (r * |y|) := by gcongr
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  have hc : 0 ≤ (k.factorial : ℝ) * (ρ⁻¹) ^ k := by positivity
  constructor
  · rw [expInt, expSize, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((h.integrable_size _).const_mul _) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, mul_one, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    refine (key y).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg y])
  · rw [expInt, expSize, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((h.integrable_size _).const_mul _) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, mul_one, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), pow_succ]
    calc _ = |y| * (|y| ^ k * Real.exp (x * y)) := by ring
      _ ≤ |y| * (k.factorial * (ρ⁻¹) ^ k * Real.exp ((ρ + r) * |y|)) := mul_le_mul_of_nonneg_left (key y) (abs_nonneg y)
      _ ≤ (1 + |y|) * (k.factorial * (ρ⁻¹) ^ k * Real.exp ((ρ + r) * |y|)) := by gcongr; linarith
      _ = _ := by ring

theorem iteratedDeriv_expInt (n k : ℕ) : iteratedDeriv k (expInt ν (fun _ => 1) n) = expInt ν (fun _ => 1) (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (h.hasDerivAt aestronglyMeasurable_const (M := 1) (by simp) (n + k) x).deriv

theorem contDiff_expInt (n N : ℕ) : ContDiff ℝ N (expInt ν (fun _ => 1) n) := by
  refine contDiff_of_differentiable_iteratedDeriv fun k _ => ?_
  rw [h.iteratedDeriv_expInt]
  exact fun x => (h.hasDerivAt aestronglyMeasurable_const (M := 1) (by simp) (n + k) x).differentiableAt

end AllExp

/-- with a Gaussian moment the size is at most `C e^{C L²}` -/
theorem exists_expSize_le {ν : Measure ℝ} {b : ℝ} (hb : 0 < b) (hν : Integrable (fun y => Real.exp (b * y ^ 2)) ν) :
    AllExp ν ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, expSize ν L ≤ C * Real.exp (C * L ^ 2) := by
  obtain ⟨M, hM, hM'⟩ := exists_pow_le_exp_sq 1 (δ := b / 2) (by positivity)
  have key (L y : ℝ) : (1 + |y|) * Real.exp (L * |y|) ≤ M * Real.exp (1 / (2 * b) * L ^ 2) * Real.exp (b * y ^ 2) := by
    have h1 := hM' y
    rw [pow_one] at h1
    have h2 : L * |y| ≤ 1 / (2 * b) * L ^ 2 + b / 2 * y ^ 2 := by
      have e : 1 / (2 * b) * L ^ 2 + b / 2 * y ^ 2 - L * |y| = (L - b * |y|) ^ 2 / (2 * b) := by
        rw [← sq_abs y]; field_simp; ring
      have : 0 ≤ (L - b * |y|) ^ 2 / (2 * b) := by positivity
      linarith
    calc _ ≤ M * Real.exp (b / 2 * y ^ 2) * Real.exp (1 / (2 * b) * L ^ 2 + b / 2 * y ^ 2) := by gcongr
      _ = M * Real.exp (1 / (2 * b) * L ^ 2) * (Real.exp (b / 2 * y ^ 2) * Real.exp (b / 2 * y ^ 2)) := by rw [Real.exp_add]; ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  set I := ∫ y, Real.exp (b * y ^ 2) ∂ν
  have hI : 0 ≤ I := integral_nonneg fun y => (Real.exp_pos _).le
  have hA : AllExp ν := fun x => by
    refine (hν.const_mul (M * Real.exp (1 / (2 * b) * |x| ^ 2))).mono' (by fun_prop) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ (key |x| y)
    refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg y]))
    rw [← abs_mul]; exact le_abs_self _
  refine ⟨hA, M * I + 1 / (2 * b) + 1, by positivity, fun L => ?_⟩
  have h1 : expSize ν L ≤ M * Real.exp (1 / (2 * b) * L ^ 2) * I := by
    rw [expSize, ← integral_const_mul]
    exact integral_mono (hA.integrable_size L) (hν.const_mul _) (key L)
  refine h1.trans ?_
  have hb' : 0 ≤ 1 / (2 * b) := by positivity
  have hMI : 0 ≤ M * I := by positivity
  calc _ = M * I * Real.exp (1 / (2 * b) * L ^ 2) := by ring
    _ ≤ _ := by gcongr <;> linarith

end SGF
