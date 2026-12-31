module
public import SinkhornGradientFlow.Defs.Shared

/-! # The Gaussian kernel of Lemma 3.1

With `k(z) = (2/(πε))^{d/4} e^{-|z|²/ε}` one has `∫ k(z-x) k(z-y) dz = e^{-|x-y|²/(2ε)}` (selfnorm), manuscript
line 2534. All integrals are Lebesgue integrals of nonnegative functions, since the factors `σ` may have infinite
mass. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem lintegral_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫⁻ v : V, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) = ENNReal.ofReal ((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) hb
  rw [← h, ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (by rw [h]; positivity))
    (ae_of_all _ fun v => (Real.exp_pos _).le)]

/-- the Gaussian integral with a linear term -/
theorem lintegral_exp_neg_mul_sq_add_inner {b : ℝ} (hb : 0 < b) (w : V) :
    ∫⁻ v : V, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2 + ⟪w, v⟫)) =
      ENNReal.ofReal ((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2)) * ENNReal.ofReal (Real.exp (‖w‖ ^ 2 / (4 * b))) := by
  have h1 : ∀ v : V, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2 + ⟪w, v⟫)) =
      ENNReal.ofReal (Real.exp (-b * ‖v - (1 / (2 * b)) • w‖ ^ 2)) * ENNReal.ofReal (Real.exp (‖w‖ ^ 2 / (4 * b))) := by
    intro v
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      real_inner_comm v w]
    field_simp
    ring
  simp_rw [h1]
  rw [lintegral_mul_const _ (by fun_prop),
    lintegral_sub_right_eq_self (fun v => ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))), lintegral_exp_neg_mul_sq hb]

/-- `K(x,y) = e^{-|x-y|²/(2ε)}` as an extended nonnegative number -/
@[expose] def gaussK (ε : Coeff) (x y : V) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)))

/-- `k(z) = (2/(πε))^{d/4} e^{-|z|²/ε}` -/
@[expose] def gaussk (ε : Coeff) (z : V) : ℝ :=
  (2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 4) * Real.exp (-‖z‖ ^ 2 / ε.1)

theorem gaussk_nonneg (ε : Coeff) (z : V) : 0 ≤ gaussk ε z := by
  have := ε.2; unfold gaussk; positivity

@[fun_prop]
theorem measurable_gaussk (ε : Coeff) : Measurable (gaussk ε : V → ℝ) := by unfold gaussk; fun_prop

@[fun_prop]
theorem measurable_gaussK (ε : Coeff) : Measurable (fun z : V × V => gaussK ε z.1 z.2) := by
  unfold gaussK; fun_prop

theorem gaussK_comm (ε : Coeff) (x y : V) : gaussK ε x y = gaussK ε y x := by
  unfold gaussK; rw [norm_sub_rev]

theorem lintegral_gaussk_mul (ε : Coeff) (x y : V) :
    ∫⁻ z, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) = gaussK ε x y := by
  have hε := ε.2
  set C : ℝ := (2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 2) with hC
  have h1 : ∀ z : V, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) =
      ENNReal.ofReal (Real.exp (-(2 / ε.1) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2)) *
        (ENNReal.ofReal C * gaussK ε x y) := by
    intro z
    rw [gaussK, ← ENNReal.ofReal_mul (gaussk_nonneg _ _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have h2 : C = (2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 4) *
        (2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ V : ℝ) / 4) := by
      rw [← Real.rpow_add (by positivity), hC]; congr 1; ring
    have h3 : -(2 / ε.1) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 + -‖x - y‖ ^ 2 / (2 * ε.1) =
        -‖z - x‖ ^ 2 / ε.1 + -‖z - y‖ ^ 2 / ε.1 := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, real_inner_comm x z, real_inner_comm y z, real_inner_comm x y]
      simp
      field_simp
      ring
    calc _ = C * (Real.exp (-‖z - x‖ ^ 2 / ε.1) * Real.exp (-‖z - y‖ ^ 2 / ε.1)) := by rw [gaussk, gaussk, h2]; ring
      _ = C * (Real.exp (-(2 / ε.1) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1))) := by
        rw [← Real.exp_add, ← Real.exp_add, h3]
      _ = _ := by ring
  simp_rw [h1]
  rw [lintegral_mul_const _ (by fun_prop),
    lintegral_sub_right_eq_self (fun v => ENNReal.ofReal (Real.exp (-(2 / ε.1) * ‖v‖ ^ 2))),
    lintegral_exp_neg_mul_sq (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    hC, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [show Real.pi / (2 / ε.1) * (2 / (Real.pi * ε.1)) = 1 by field_simp, Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- `k * σ` as an extended nonnegative function -/
@[expose] def gaussConv (ε : Coeff) (σ : Measure V) (z : V) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (gaussk ε (z - x)) ∂σ

@[fun_prop]
theorem measurable_gaussConv (ε : Coeff) (σ : Measure V) [SFinite σ] : Measurable (gaussConv ε σ) := by
  unfold gaussConv
  exact Measurable.lintegral_prod_right' (f := fun z : V × V => ENNReal.ofReal (gaussk ε (z.1 - z.2))) (by fun_prop)

theorem smoothFactor_eq (ε : Coeff) (σ : Measure V) (z : V) : smoothFactor ε σ z = (gaussConv ε σ z).toReal := by
  rw [smoothFactor, gaussConv, integral_eq_lintegral_of_nonneg_ae]
  · rfl
  · exact ae_of_all _ fun x => gaussk_nonneg ε (z - x)
  · exact ((measurable_gaussk ε).comp (measurable_const.sub measurable_id)).aestronglyMeasurable

/-- the correlation of `k * σ` and a translate of `k * τ` is a double integral of `K` -/
theorem lintegral_gaussConv_mul (ε : Coeff) (σ τ : Measure V) [SFinite σ] [SFinite τ] (w : V) :
    ∫⁻ z, gaussConv ε σ z * gaussConv ε τ (z - w) = ∫⁻ x, ∫⁻ y, gaussK ε x (y + w) ∂τ ∂σ := by
  have h1 : ∀ z, gaussConv ε σ z * gaussConv ε τ (z - w) = ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - (y + w))) ∂τ ∂σ := by
    intro z
    rw [gaussConv, gaussConv, ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    simp only [sub_sub, add_comm w]
  simp_rw [h1, ← lintegral_gaussk_mul]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    rw [lintegral_lintegral_swap]
    exact Measurable.aemeasurable (by fun_prop)
  · refine Measurable.aemeasurable ?_
    exact Measurable.lintegral_prod_right' (f := fun p : (V × V) × V =>
      ENNReal.ofReal (gaussk ε (p.1.1 - p.1.2)) * ENNReal.ofReal (gaussk ε (p.1.1 - (p.2 + w)))) (by fun_prop)

theorem lintegral_gaussConv_mul_self (ε : Coeff) (σ τ : Measure V) [SFinite σ] [SFinite τ] :
    ∫⁻ z, gaussConv ε σ z * gaussConv ε τ z = ∫⁻ x, ∫⁻ y, gaussK ε x y ∂τ ∂σ := by
  simpa using lintegral_gaussConv_mul ε σ τ 0

theorem gaussConv_gaussk (ε : Coeff) (σ : Measure V) [SFinite σ] (x : V) :
    ∫⁻ y, gaussK ε x y ∂σ = ∫⁻ z, ENNReal.ofReal (gaussk ε (z - x)) * gaussConv ε σ z := by
  have h := lintegral_gaussConv_mul_self ε (Measure.dirac x) σ
  rw [lintegral_dirac' _ (Measurable.lintegral_prod_right' (f := fun z : V × V => gaussK ε z.1 z.2) (by fun_prop))] at h
  rw [← h]
  refine lintegral_congr fun z => ?_
  rw [gaussConv, lintegral_dirac' _ (by fun_prop)]

/-- Cauchy–Schwarz for the Lebesgue integral -/
theorem lintegral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → ℝ≥0∞} (hF : AEMeasurable F P)
    (hG : AEMeasurable G P) : (∫⁻ z, F z * G z ∂P) ^ 2 ≤ (∫⁻ z, F z ^ 2 ∂P) * ∫⁻ z, G z ^ 2 ∂P := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hF hG
  calc _ ≤ ((∫⁻ z, F z ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) * (∫⁻ z, G z ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr; exact h
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

end SGF
