module
public import SinkhornGradientFlow.Scaling.Average
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! # The gradient of `log P e^v`, and its value at `αx`

Support for Lemma 5.11 (manuscript, l. 7461–7515): `∇ log P e^v = α Q ∇v`, its bound by the barrier, and
`log P e^v (x) = v(αx) + O(...)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {α s : ℝ} {v : V → ℝ} {K M : ℝ}

theorem lipschitz_of_fderiv (hv : ContDiff ℝ 1 v) (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K) (x y : V) : |v x - v y| ≤ K * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => (hv.differentiable one_ne_zero) z) (fun z _ => hK z) (mem_univ y) (mem_univ x)

/-- `∇ P e^v = α P (e^v ∇v)` -/
theorem hasFDerivAt_avg_exp (hv : ContDiff ℝ 1 v) (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K) (hM : ∀ x, |v x| ≤ M) (x : V) :
    HasFDerivAt (avg α s fun y => Real.exp (v y)) (α • ∫ z, Real.exp (v (α • x + √s • z)) • fderiv ℝ v (α • x + √s • z) ∂stdGaussian V) x := by
  have cv := hv.continuous
  have cD : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := stdGaussian V) (F := fun y z => Real.exp (v (α • y + √s • z)))
    (F' := fun y z => α • Real.exp (v (α • y + √s • z)) • fderiv ℝ v (α • y + √s • z)) (bound := fun _ => |α| * (Real.exp M * K)) (x₀ := x)
    (s := univ) univ_mem (.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
    (integrable_comp_of_bdd (Real.continuous_exp.comp cv) (exp_bdd hM) _ _) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z y _ => ?_) (integrable_const _) (ae_of_all _ fun z y _ => ?_)
  · rw [integral_smul] at h1; exact h1
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (exp_bdd hM _) (hK _) (norm_nonneg _) (Real.exp_pos _).le) (abs_nonneg _)
  · have d1 : HasFDerivAt (fun y : V => α • y + √s • z) (α • ContinuousLinearMap.id ℝ V) y := ((hasFDerivAt_id y).const_smul α).add_const _
    have d2 := (((hv.differentiable one_ne_zero) (α • y + √s • z)).hasFDerivAt.comp y d1).exp
    refine d2.congr_fderiv ?_
    ext u
    simp [mul_left_comm]

theorem norm_fderiv_log_avg_le (hα : 0 ≤ α) (hv : ContDiff ℝ 1 v) (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K) (hM : ∀ x, |v x| ≤ M) (x : V) :
    DifferentiableAt ℝ (fun x => Real.log (avg α s (fun y => Real.exp (v y)) x)) x ∧
    ‖fderiv ℝ (fun x => Real.log (avg α s (fun y => Real.exp (v y)) x)) x‖ ≤
      α * (avg α s (fun y => Real.exp (v y) * ‖fderiv ℝ v y‖) x / avg α s (fun y => Real.exp (v y)) x) := by
  have hp := avg_exp_pos (α := α) (s := s) hv.continuous hM x
  have h1 := (hasFDerivAt_avg_exp (α := α) (s := s) hv hK hM x).log hp.ne'
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hα, Real.norm_of_nonneg hp.le, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hα
  rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hp, avg_eq]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- the ratio of moments that bounds the increments of the chain -/
def momentRatio (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (r : ℝ) : ℝ :=
  (∫ z : V, (1 + ‖z‖) ^ 1 * Real.exp (r * ‖z‖) ∂stdGaussian V) / ∫ z : V, Real.exp (-r * ‖z‖) ∂stdGaussian V

theorem momentRatio_nonneg (r : ℝ) : 0 ≤ momentRatio V r :=
  div_nonneg (integral_nonneg fun z => by positivity) (integral_nonneg fun z => by positivity)

/-- the barrier estimate for `∇ log P e^v` -/
theorem norm_fderiv_log_avg_le_barrier (hα : 0 < α) (hα1 : α ≤ 1) (hv : ContDiff ℝ 1 v) (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K) (hM : ∀ x, |v x| ≤ M)
    {A C m : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (h : ∀ y, ‖fderiv ℝ v y‖ ≤ C * barrier A y + m) (x : V) :
    ‖fderiv ℝ (fun x => Real.log (avg α s (fun y => Real.exp (v y)) x)) x‖ ≤
      √α * (1 + √s / A * momentRatio V (K * √s)) * (C * barrier A x) + α * m := by
  have hp := avg_exp_pos (α := α) (s := s) hv.continuous hM x
  have cD : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
  have hB := barrier_pos hA x
  have hs := Real.sqrt_nonneg s
  have ha := Real.sqrt_pos.2 hα
  have h1 := avg_exp_mul_le (α := α) (s := s) hv.continuous (lipschitz_of_fderiv hv hK) hM cD.norm (fun _ => norm_nonneg _)
    (a := C * ((√α)⁻¹ * barrier A x) + m) (b := C * ((√α)⁻¹ * (√s / A) * barrier A x)) (by positivity) x fun z => by
      refine (h _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (barrier_shift hα hα1 hA x (√s • z)) hC
      rw [norm_smul, Real.norm_of_nonneg hs] at h2
      calc _ ≤ _ := add_le_add_left h2 m
        _ = _ := by ring
  rw [← div_le_iff₀ hp] at h1
  refine ((norm_fderiv_log_avg_le hα.le hv hK hM x).2.trans (mul_le_mul_of_nonneg_left h1 hα.le)).trans_eq ?_
  rw [momentRatio]
  have e : α * (√α)⁻¹ = √α := by rw [← div_eq_mul_inv, Real.div_sqrt]
  set q := (∫ z : V, (1 + ‖z‖) ^ 1 * Real.exp (K * √s * ‖z‖) ∂stdGaussian V) / ∫ z : V, Real.exp (-(K * √s) * ‖z‖) ∂stdGaussian V
  calc _ = α * (√α)⁻¹ * (1 + √s / A * q) * (C * barrier A x) + α * m := by ring
    _ = _ := by rw [e]

/-- `log P e^v (x) = v(αx) + O(...)`, with the error controlled by the gradient -/
theorem abs_log_avg_sub_le_barrier (hα : 0 < α) (hα1 : α ≤ 1) (hv : ContDiff ℝ 1 v) (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K) (hM : ∀ x, |v x| ≤ M)
    {A C m : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hm : 0 ≤ m) (h : ∀ y, ‖fderiv ℝ v y‖ ≤ C * barrier A y + m) (x : V) :
    |Real.log (avg α s (fun y => Real.exp (v y)) x) - v (α • x)| ≤
      (C * ((√α)⁻¹ * barrier A x) + m) * (√s * (1 + √s / A) * ∫ z : V, (1 + ‖z‖) ^ 2 * Real.exp (K * √s * ‖z‖) ∂stdGaussian V) := by
  have cv := hv.continuous
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB := barrier_pos hA x
  have hs := Real.sqrt_nonneg s
  have ha := Real.sqrt_pos.2 hα
  have hp := avg_exp_pos (α := α) (s := s) cv hM x
  set E := C * ((√α)⁻¹ * barrier A x) + m with hE
  have hE0 : 0 ≤ E := by positivity
  let X : V → ℝ := fun z => v (α • x + √s • z) - v (α • x)
  have cX : Continuous X := by fun_prop
  have hX1 : ∀ z, |X z| ≤ K * √s * ‖z‖ := fun z => by
    refine (lipschitz_of_fderiv hv hK _ _).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs, mul_assoc]
  have hX2 : ∀ z, |X z| ≤ E * (√s * (1 + √s / A)) * (1 + ‖z‖) ^ 2 := fun z => by
    have h1 : ∀ y ∈ segment ℝ (α • x) (α • x + √s • z), ‖fderiv ℝ v y‖ ≤ E * (1 + √s / A * ‖z‖) := fun y hy => by
      rw [segment_eq_image'] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      refine (h _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (barrier_shift hα hα1 hA x (t • (α • x + √s • z - α • x))) hC
      refine (add_le_add_left h2 m).trans ?_
      have h3 : ‖t • (α • x + √s • z - α • x)‖ / A ≤ √s / A * ‖z‖ := by
        rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht.1, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) ht.2) hA.le
      have h4 : 0 ≤ √s / A * ‖z‖ := by positivity
      calc C * ((√α)⁻¹ * (1 + ‖t • (α • x + √s • z - α • x)‖ / A) * barrier A x) + m
          ≤ C * ((√α)⁻¹ * (1 + √s / A * ‖z‖) * barrier A x) + m * (1 + √s / A * ‖z‖) := by
            gcongr; exact le_mul_of_one_le_right hm (by linarith)
        _ = _ := by rw [hE]; ring
    have h5 := (convex_segment (𝕜 := ℝ) (α • x) (α • x + √s • z)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v)
      (fun y _ => (hv.differentiable one_ne_zero) y) h1 (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs, Real.norm_eq_abs] at h5
    refine h5.trans ?_
    have h6 : 0 ≤ √s / A := by positivity
    have h7 := norm_nonneg z
    have h8 : (1 + √s / A * ‖z‖) * ‖z‖ ≤ (1 + √s / A) * (1 + ‖z‖) ^ 2 := by nlinarith [mul_nonneg h6 h7]
    calc _ = E * √s * ((1 + √s / A * ‖z‖) * ‖z‖) := by ring
      _ ≤ E * √s * ((1 + √s / A) * (1 + ‖z‖) ^ 2) := by gcongr
      _ = _ := by ring
  set S := ∫ z : V, (1 + ‖z‖) ^ 2 * Real.exp (K * √s * ‖z‖) ∂stdGaussian V
  have iS : Integrable (fun z : V => E * (√s * (1 + √s / A)) * ((1 + ‖z‖) ^ 2 * Real.exp (K * √s * ‖z‖))) (stdGaussian V) :=
    (integrable_poly_exp 2 _).const_mul _
  have hXe : ∀ z, |X z| * Real.exp |X z| ≤ E * (√s * (1 + √s / A)) * ((1 + ‖z‖) ^ 2 * Real.exp (K * √s * ‖z‖)) := fun z => by
    rw [← mul_assoc]; exact mul_le_mul (hX2 z) (Real.exp_le_exp.2 (hX1 z)) (Real.exp_pos _).le (by positivity)
  have hXa : ∀ z, |X z| ≤ |X z| * Real.exp |X z| := fun z => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (abs_nonneg _))
  have iX : Integrable X (stdGaussian V) := iS.mono' cX.aestronglyMeasurable (ae_of_all _ fun z => (hXa z).trans (hXe z))
  have ieX : Integrable (fun z => Real.exp (X z)) (stdGaussian V) := by
    refine ((integrable_comp_of_bdd (Real.continuous_exp.comp cv) (exp_bdd hM) (α • x) √s).const_mul (Real.exp (-v (α • x)))).congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, X, ← Real.exp_add]; congr 1; ring
  have e1 : Real.log (avg α s (fun y => Real.exp (v y)) x) - v (α • x) = Real.log (∫ z, Real.exp (X z) ∂stdGaussian V) := by
    have : ∫ z, Real.exp (X z) ∂stdGaussian V = Real.exp (-v (α • x)) * avg α s (fun y => Real.exp (v y)) x := by
      rw [avg_eq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [X, ← Real.exp_add]; congr 1; ring
    rw [this, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]; ring
  have hpX : 0 < ∫ z, Real.exp (X z) ∂stdGaussian V := integral_exp_pos ieX
  have hbd : ∫ z, |X z| * Real.exp |X z| ∂stdGaussian V ≤ E * (√s * (1 + √s / A) * S) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) iS (ae_of_all _ hXe)).trans_eq ?_
    rw [integral_const_mul]; ring
  have iA : Integrable (fun z => |X z| * Real.exp |X z|) (stdGaussian V) :=
    iS.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact hXe z)
  rw [e1]
  refine abs_le.2 ⟨?_, ?_⟩
  · -- Jensen
    set μ := ∫ z, X z ∂stdGaussian V with hμ
    have h1 : -(E * (√s * (1 + √s / A) * S)) ≤ μ := by
      refine neg_le.1 ((neg_le_abs _).trans ((norm_integral_le_integral_norm X).trans ((integral_mono iX.norm iA fun z => hXa z).trans hbd)))
    refine h1.trans ((Real.le_log_iff_exp_le hpX).2 ?_)
    have h2 : ∫ z, Real.exp μ * (X z - μ + 1) ∂stdGaussian V ≤ ∫ z, Real.exp (X z) ∂stdGaussian V :=
      integral_mono (((iX.sub (integrable_const μ)).add (integrable_const 1)).const_mul _) ieX fun z => by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (X z - μ)) (Real.exp_pos μ).le
        rwa [← Real.exp_add, add_sub_cancel] at this
    have h3 : ∫ z, (X z - μ + 1) ∂stdGaussian V = 1 := by
      have i1 : Integrable (fun z => X z - μ) (stdGaussian V) := iX.sub (integrable_const μ)
      rw [integral_add i1 (integrable_const 1), integral_sub iX (integrable_const μ)]; simp [← hμ]
    rwa [integral_const_mul, h3, mul_one] at h2
  · have h1 := Real.log_le_sub_one_of_pos hpX
    have h2 : ∫ z, Real.exp (X z) ∂stdGaussian V - 1 ≤ ∫ z, |X z| * Real.exp |X z| ∂stdGaussian V := by
      have h3 : ∫ z, (Real.exp (X z) - 1) ∂stdGaussian V = ∫ z, Real.exp (X z) ∂stdGaussian V - 1 := by
        rw [integral_sub ieX (integrable_const 1)]; simp
      rw [← h3]
      refine integral_mono (ieX.sub (integrable_const 1)) iA fun z => ?_
      have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-X z)) (Real.exp_pos (X z)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
      have h5 : X z * Real.exp (X z) ≤ |X z| * Real.exp |X z| :=
        mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (le_abs_self _)) (Real.exp_pos _).le (abs_nonneg _)
      change Real.exp (X z) - 1 ≤ _
      linarith
    linarith

end SGF.Scaling
