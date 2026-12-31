module
public import SinkhornGradientFlow.Linear.Parts

/-! # The square root of the self plan

`kern x y = ∫ sm(z,x) sm(z,y) dz` with `sm(z,y) = c e^{-|z-y|²/ε} √(kern y y)`. This factorization replaces the kernel in l. 5150–5175 of
the text: the operator with kernel `∇_y sm(z,y)` is the square root of the main part of the linearized operator. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ}

/-- the normalising constant -/
def cst (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ε : Coeff) : ℝ := (√(∫ z : V, Real.exp (-(2 / ε.1) * ‖z‖ ^ 2)))⁻¹

theorem cst_sq (ε : Coeff) : cst V ε ^ 2 * ∫ z : V, Real.exp (-(2 / ε.1) * ‖z‖ ^ 2) = 1 := by
  have hε := ε.2
  have h : 0 < ∫ z : V, Real.exp (-(2 / ε.1) * ‖z‖ ^ 2) := integral_exp_pos (integrable_exp_neg_mul_sq_norm (by positivity))
  rw [cst, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem cst_pos (ε : Coeff) : 0 < cst V ε := by
  have hε := ε.2
  have h : 0 < ∫ z : V, Real.exp (-(2 / ε.1) * ‖z‖ ^ 2) := integral_exp_pos (integrable_exp_neg_mul_sq_norm (by positivity))
  unfold cst; positivity

/-- the smoothing kernel -/
def sm (ε : Coeff) (p : PTwo V) (z y : V) : ℝ :=
  cst V ε * Real.exp ((-‖z - y‖ ^ 2 + ‖y‖ ^ 2 / 2 - selfPot ε p y) / ε.1)

/-- its gradient in the second variable -/
def gsm (ε : Coeff) (p : PTwo V) (z y : V) : V := (sm ε p z y * (ε.1)⁻¹) • ((2 : ℝ) • (z - y) + (y - condMean ε p p y))

theorem sm_pos (z y : V) : 0 < sm ε p z y := mul_pos (cst_pos ε) (Real.exp_pos _)

@[fun_prop] theorem continuous_sm : Continuous fun w : V × V => sm ε p w.1 w.2 := by unfold sm; fun_prop
@[fun_prop] theorem continuous_gsm : Continuous fun w : V × V => gsm ε p w.1 w.2 := by unfold gsm; fun_prop

theorem contDiff_sm (z : V) : ContDiff ℝ ∞ (sm ε p z) := by
  have h := contDiff_selfPot ε p
  unfold sm
  have h1 : ContDiff ℝ ∞ fun y : V => ‖z - y‖ ^ 2 := (contDiff_const.sub contDiff_id).norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun y : V => ‖y‖ ^ 2 := contDiff_id.norm_sq ℝ
  exact contDiff_const.mul ((((h1.neg.add (h2.div_const _)).sub h).div_const _).exp)

theorem hasFDerivAt_sm (z y : V) : HasFDerivAt (sm ε p z) (innerSL ℝ (gsm ε p z y)) y := by
  have h1 : HasFDerivAt (fun y : V => ‖z - y‖ ^ 2) (-(2 : ℝ) • innerSL ℝ (z - y)) y := by
    have := ((hasFDerivAt_const z y).sub (hasFDerivAt_id y)).norm_sq
    refine this.congr_fderiv ?_
    ext v; simp; ring
  have h2 : HasFDerivAt (fun y : V => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    have := (hasFDerivAt_id y).norm_sq
    refine this.congr_fderiv ?_
    ext v; simp
  have h3 := ((((h1.neg.add (h2.mul_const (2 : ℝ)⁻¹)).sub (hasFDerivAt_selfPot ε p y)).mul_const (ε.1)⁻¹).exp).const_mul (cst V ε)
  refine h3.congr_fderiv ?_
  ext v
  simp only [gsm, sm, map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply, neg_apply, innerSL_apply_apply, smul_eq_mul,
    div_eq_mul_inv, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem gradient_sm (z y : V) : gradient (sm ε p z) y = gsm ε p z y := by
  rw [gradient, (hasFDerivAt_sm z y).fderiv]
  exact (InnerProductSpace.toDual ℝ V).symm_apply_apply _

/-- **the factorization of the self plan** -/
theorem integral_sm_mul_sm (x y : V) :
    Integrable (fun z => sm ε p z x * sm ε p z y) ∧ ∫ z, sm ε p z x * sm ε p z y = kern ε p x y := by
  have hε := ε.2
  have e : ∀ z, sm ε p z x * sm ε p z y =
      (cst V ε ^ 2 * kern ε p x y) * Real.exp (-(2 / ε.1) * ‖z - (2 : ℝ)⁻¹ • (x + y)‖ ^ 2) := fun z => by
    rw [sm, sm, kern, mul_mul_mul_comm, ← Real.exp_add, ← sq, mul_assoc, ← Real.exp_add]
    congr 2
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_smul, mul_pow, norm_add_sq_real, inner_smul_right, inner_add_right,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    field_simp; ring
  simp only [e]
  have h1 := integrable_exp_neg_mul_sq_norm (V := V) (b := 2 / ε.1) (by positivity)
  refine ⟨(h1.comp_sub_right _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => Real.exp (-(2 / ε.1) * ‖z‖ ^ 2)), mul_right_comm, cst_sq, one_mul]

theorem sm_sq (z y : V) : sm ε p z y ^ 2 = cst V ε ^ 2 * (Real.exp (-(2 / ε.1) * ‖z - y‖ ^ 2) * kern ε p y y) := by
  rw [sm, kern, mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, real_inner_self_eq_norm_sq]
  congr 2; push_cast; ring

/-! ### square integrability -/

/-- linear growth of the conditional mean -/
theorem norm_condMean_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (x : V) :
    ‖condMean ε p p x‖ ≤ ‖condMean ε p p 0‖ + 2 / (m * ε.1) * ‖x‖ := by
  have hε := ε.2
  have ha : 0 < m * ε.1 := mul_pos hm hε
  set D := condMean ε p p x - condMean ε p p 0 with hD
  have h1 := inner_condMean_le_selfPot ε p x (x + (m * ε.1 / 2) • D)
  have h2 := inner_condMean_le_selfPot ε p 0 x
  have h3 := selfPot_le_add (ε := ε) hm hp 0 (x + (m * ε.1 / 2) • D)
  rw [add_sub_cancel_left] at h1
  rw [sub_zero] at h2 h3
  have h4 : ‖x + (m * ε.1 / 2) • D‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ((m * ε.1 / 2) ^ 2 * ‖D‖ ^ 2) := by
    have := norm_add_sq_real x ((m * ε.1 / 2) • D)
    have h5 := norm_sub_sq_real x ((m * ε.1 / 2) • D)
    have h6 : ‖(m * ε.1 / 2) • D‖ ^ 2 = (m * ε.1 / 2) ^ 2 * ‖D‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖x - (m * ε.1 / 2) • D‖]
  have h5 : m * ε.1 / 2 * ‖D‖ ^ 2 = ⟪(m * ε.1 / 2) • D, condMean ε p p x⟫ - ⟪(m * ε.1 / 2) • D, condMean ε p p 0⟫ := by
    rw [← inner_sub_right, ← hD, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h6 : ⟪condMean ε p p 0, x + (m * ε.1 / 2) • D⟫ = ⟪x, condMean ε p p 0⟫ + ⟪(m * ε.1 / 2) • D, condMean ε p p 0⟫ := by
    rw [inner_add_right, real_inner_comm, real_inner_comm ((m * ε.1 / 2) • D)]
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / (2 * m * ε.1))
  have h8 : 1 / (2 * m * ε.1) * (2 * ‖x‖ ^ 2 + 2 * ((m * ε.1 / 2) ^ 2 * ‖D‖ ^ 2)) = ‖x‖ ^ 2 / (m * ε.1) + m * ε.1 / 4 * ‖D‖ ^ 2 := by
    field_simp; ring
  rw [h8] at h7
  have h9 : m * ε.1 / 4 * ‖D‖ ^ 2 ≤ ‖x‖ ^ 2 / (m * ε.1) := by linarith
  have h10 : ‖D‖ ≤ 2 / (m * ε.1) * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ ha] at h9
    nlinarith
  have h11 := norm_le_norm_add_norm_sub (condMean ε p p 0) (condMean ε p p x)
  rw [norm_sub_rev, ← hD] at h11
  linarith

theorem integrable_prod_shift {F : V → ℝ} {w : V → ℝ} (hF : Integrable F) (hw : Integrable w p.meas) :
    Integrable (fun q : V × V => F (q.1 - q.2) * w q.2) (volume.prod p.meas) := by
  have h := Integrable.convolution_integrand (L := (ContinuousLinearMap.mul ℝ ℝ).flip) (μ := (volume : Measure V)) hw hF
  refine h.congr (ae_of_all _ fun q => ?_)
  simp [mul_comm]

/-- a polynomial against the diagonal is integrable -/
theorem integrable_kern_diag_mul_sq (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas) (A B : ℝ) :
    Integrable (fun x => kern ε p x x * (A + B * ‖x‖ ^ 2)) p.meas := by
  obtain ⟨b, hb, h⟩ := hd
  have hkc : Continuous fun x => kern ε p x x := (continuous_kern ε p).comp (by fun_prop : Continuous fun x : V => (x, x))
  refine (h.const_mul (|A| + |B| / b)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have h1 := Real.add_one_le_exp (b * ‖x‖ ^ 2)
  have h0 : 0 ≤ b * ‖x‖ ^ 2 := by positivity
  rw [norm_mul, Real.norm_of_nonneg (kern_pos ε p x x).le, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (kern_pos ε p x x).le
  have h2 : ‖A + B * ‖x‖ ^ 2‖ ≤ |A| + |B| * ‖x‖ ^ 2 := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖x‖)]; rfl
  have h3 : |A| ≤ |A| * Real.exp (b * ‖x‖ ^ 2) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have h4 : |B| * ‖x‖ ^ 2 ≤ |B| / b * Real.exp (b * ‖x‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left (show b * ‖x‖ ^ 2 ≤ Real.exp (b * ‖x‖ ^ 2) by linarith) (abs_nonneg B)]
  rw [add_mul]; linarith

theorem memLp_sm (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas) :
    MemLp (fun w : V × V => sm ε p w.1 w.2) 2 (volume.prod p.meas) := by
  have hε := ε.2
  refine (memLp_two_iff_integrable_sq (continuous_sm).aestronglyMeasurable).2 ?_
  have h1 := integrable_kern_diag_mul_sq hd 1 0
  simp only [zero_mul, add_zero, mul_one] at h1
  have h2 := (integrable_prod_shift (integrable_exp_neg_mul_sq_norm (V := V) (b := 2 / ε.1) (by positivity)) h1).const_mul (cst V ε ^ 2)
  refine h2.congr (ae_of_all _ fun w => ?_)
  simp only [sm_sq]

theorem memLp_gsm (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas) :
    MemLp (fun w : V × V => gsm ε p w.1 w.2) 2 (volume.prod p.meas) := by
  have hε := ε.2
  refine (memLp_two_iff_integrable_sq_norm (continuous_gsm).aestronglyMeasurable).2 ?_
  set b₀ := ‖condMean ε p p 0‖
  set a := 1 + 2 / (m * ε.1) with ha
  have h1 := integrable_kern_diag_mul_sq hd (8 * ε.1 + 4 * b₀ ^ 2) (4 * a ^ 2)
  have h2 := (integrable_prod_shift (integrable_exp_neg_mul_sq_norm (V := V) (b := 1 / ε.1) (by positivity)) h1).const_mul
    ((ε.1)⁻¹ ^ 2 * cst V ε ^ 2)
  have hcg : Continuous fun w : V × V => ‖gsm ε p w.1 w.2‖ ^ 2 := by fun_prop
  refine h2.mono' hcg.aestronglyMeasurable (ae_of_all _ fun ⟨z, y⟩ => ?_)
  simp only
  rw [Real.norm_of_nonneg (sq_nonneg _), gsm, norm_smul, mul_pow, norm_mul, mul_pow, Real.norm_of_nonneg (sm_pos z y).le, sm_sq,
    Real.norm_of_nonneg (inv_pos.2 hε).le]
  have h3 : ‖y - condMean ε p p y‖ ≤ b₀ + a * ‖y‖ := by
    have := norm_condMean_le (ε := ε) hm hp y
    have h4 := norm_sub_le y (condMean ε p p y)
    rw [ha]; linarith
  have h4 : ‖(2 : ℝ) • (z - y) + (y - condMean ε p p y)‖ ^ 2 ≤ 8 * ‖z - y‖ ^ 2 + (4 * b₀ ^ 2 + 4 * a ^ 2 * ‖y‖ ^ 2) := by
    have h5 := norm_add_le ((2 : ℝ) • (z - y)) (y - condMean ε p p y)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h5
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (h5.trans (by gcongr : _ ≤ 2 * ‖z - y‖ + (b₀ + a * ‖y‖))) 2
    nlinarith [sq_nonneg (2 * ‖z - y‖ - (b₀ + a * ‖y‖)), sq_nonneg (b₀ - a * ‖y‖)]
  have h5 : Real.exp (-(2 / ε.1) * ‖z - y‖ ^ 2) = Real.exp (-(1 / ε.1) * ‖z - y‖ ^ 2) * Real.exp (-(1 / ε.1) * ‖z - y‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : Real.exp (-(1 / ε.1) * ‖z - y‖ ^ 2) * ‖z - y‖ ^ 2 ≤ ε.1 := by
    have h7 := Real.add_one_le_exp (1 / ε.1 * ‖z - y‖ ^ 2)
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h8 : ‖z - y‖ ^ 2 = 1 / ε.1 * ‖z - y‖ ^ 2 * ε.1 := by field_simp
    calc ‖z - y‖ ^ 2 = 1 / ε.1 * ‖z - y‖ ^ 2 * ε.1 := h8
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hε.le
  have h7 : Real.exp (-(1 / ε.1) * ‖z - y‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 1 / ε.1 * ‖z - y‖ ^ 2 := by positivity
    linarith)
  have hk := (kern_pos ε p y y).le
  set E := Real.exp (-(1 / ε.1) * ‖z - y‖ ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h8 : E * ‖(2 : ℝ) • (z - y) + (y - condMean ε p p y)‖ ^ 2 ≤ 8 * ε.1 + 4 * b₀ ^ 2 + 4 * a ^ 2 * ‖y‖ ^ 2 := by
    have h9 := mul_le_mul_of_nonneg_left h4 hE0.le
    have h10 : E * (4 * b₀ ^ 2 + 4 * a ^ 2 * ‖y‖ ^ 2) ≤ 4 * b₀ ^ 2 + 4 * a ^ 2 * ‖y‖ ^ 2 := mul_le_of_le_one_left (by positivity) h7
    nlinarith
  rw [h5]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (ε.1)⁻¹ ^ 2 * cst V ε ^ 2 * (E * kern ε p y y))
  calc _ = (ε.1)⁻¹ ^ 2 * cst V ε ^ 2 * (E * kern ε p y y) * (E * ‖(2 : ℝ) • (z - y) + (y - condMean ε p p y)‖ ^ 2) := by ring
    _ ≤ _ := h9
    _ = _ := by ring

end SGF.Lin
