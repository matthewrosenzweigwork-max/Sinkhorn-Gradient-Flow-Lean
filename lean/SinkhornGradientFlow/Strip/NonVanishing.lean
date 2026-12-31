module
public import SinkhornGradientFlow.Strip.HeatC
import SinkhornGradientFlow.Functional.StronglyLogConcave
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.Background.FactorMeasures
import TauCeti.Analysis.Convex.Strong

/-! # `H f` has no zeros in a strip

Manuscript, l. 7739–7765: the covariance bound for the conditional laws of a strongly log-concave self plan gives a strip without zeros, of a
width that depends only on the convexity constant. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip

/-- a characteristic function does not vanish where the variance is below one -/
theorem integral_cexp_ne_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX : MemLp X 2 Q)
    (hv : variance X Q < 1) : ∫ o, Complex.exp (Complex.I * X o) ∂Q ≠ 0 := by
  intro h0
  set e := ∫ o, X o ∂Q with he
  have hm := hX.aestronglyMeasurable.aemeasurable
  have h1 : Integrable (fun o => (X o - e) ^ 2) Q := (hX.sub (memLp_const e)).integrable_sq
  have hb : ∀ o, ‖Complex.exp (Complex.I * X o)‖ = 1 := fun o => by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h2 : Integrable (fun o => Complex.exp (Complex.I * X o)) Q :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun o => (hb o).le)
  have h3 : ‖∫ o, (Complex.exp (Complex.I * X o) - Complex.exp (Complex.I * e)) ∂Q‖ ≤ ∫ o, ((X o - e) ^ 2 + 1) / 2 ∂Q := by
    refine norm_integral_le_of_norm_le ((h1.add (integrable_const 1)).div_const 2) (ae_of_all _ fun o => ?_)
    have h4 : Complex.exp (Complex.I * X o) - Complex.exp (Complex.I * e) =
        Complex.exp (Complex.I * e) * (Complex.exp (Complex.I * ((X o - e : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h4, norm_mul, mul_comm Complex.I (e : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|X o - e| - 1), sq_abs (X o - e)]
  rw [integral_sub h2 (integrable_const _), h0, integral_const, probReal_univ, one_smul, zero_sub, norm_neg, mul_comm Complex.I (e : ℂ),
    Complex.norm_exp_ofReal_mul_I, integral_div, integral_add h1 (integrable_const 1), integral_const, probReal_univ, one_smul,
    ← variance_eq_integral hm] at h3
  linarith

variable {d : ℕ} {u : E d → ℝ} {c C κ α : ℝ}

theorem heat_eq_mul (u : E d → ℝ) (y : E d) :
    heat 1 u y = Real.exp (-(‖y‖ ^ 2 / 2)) * ∫ w, Real.exp ⟪y, w⟫ * (gauss w * (gaussConst (E d) * u w)) := by
  rw [heat_eq_gconv, gconv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce; rw [gauss_sub_eq]; ring

/-- the potential of the conditional law of the self plan is convex after the quadratic part is added -/
theorem convexOn_log_heat (hu : Continuous u) (hc : 0 < c) (hcu : ∀ x, c ≤ u x) (huC : ∀ x, u x ≤ C) :
    ConvexOn ℝ univ fun y : E d => ‖y‖ ^ 2 / 2 + Real.log (heat 1 u y) := by
  have hg := gaussConst_pos (V := E d)
  set k : E d → ℝ := fun w => gauss w * (gaussConst (E d) * u w) with hk
  have hk0 : ∀ w, 0 < k w := fun w => mul_pos (gauss_pos w) (mul_pos hg (hc.trans_le (hcu w)))
  have ck : Continuous k := by simp only [hk]; fun_prop
  have e1 : ∀ y w : E d, Real.exp ⟪y, w⟫ * k w = Real.exp (⟪y, w⟫ + Real.log (k w)) := fun y w => by rw [Real.exp_add, Real.exp_log (hk0 w)]
  have hC0 : 0 ≤ C := hc.le.trans ((hcu 0).trans (huC 0))
  have hi : ∀ y : E d, Integrable fun w => Real.exp ⟪y, w⟫ * k w := fun y => by
    refine (((integrable_gauss_sub y).mul_const (gaussConst (E d) * C)).const_mul (Real.exp (‖y‖ ^ 2 / 2))).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (hk0 w)).le, gauss_sub_eq]
    calc _ ≤ Real.exp ⟪y, w⟫ * (gauss w * (gaussConst (E d) * C)) := by
          simp only [hk]
          have := (gauss_pos w).le
          gcongr; exact huC w
      _ = _ := by
          have : Real.exp (‖y‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linear_combination (-(Real.exp ⟪y, w⟫ * (gauss w * (gaussConst (E d) * C)))) * this
  have hpos : ∀ y : E d, 0 < ∫ w, Real.exp ⟪y, w⟫ * k w := fun y => by simp_rw [e1]; exact integral_exp_pos (by simpa only [e1] using hi y)
  have e2 : (fun y : E d => ‖y‖ ^ 2 / 2 + Real.log (heat 1 u y)) = fun y => Real.log (∫ w, Real.exp (⟪y, w⟫ + Real.log (k w))) := funext fun y => by
    rw [heat_eq_mul, Real.log_mul (Real.exp_pos _).ne' (hpos y).ne', Real.log_exp]
    simp only [← e1]; ring
  rw [e2]
  have hm : ∀ y : E d, Measurable fun w => ⟪y, w⟫ + Real.log (k w) := fun y => by have := ck.measurable; fun_prop
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  have h1 := (integrable_exp_convex_comb (r := (volume : Measure (E d))) (hm y) (hm z) (by simpa only [e1] using hi y) (by simpa only [e1] using hi z) ha hb hab).2
  have e3 : ∀ w, ⟪a • y + b • z, w⟫ + Real.log (k w) = a * (⟪y, w⟫ + Real.log (k w)) + b * (⟪z, w⟫ + Real.log (k w)) := fun w => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; linear_combination (-(Real.log (k w))) * hab
  simp only [smul_eq_mul, e3]
  exact h1

/-- **no zeros in the strip**, l. 7750–7765. The hypothesis is the strong convexity of the potential of the background with factor `u`. -/
theorem heatC_ne_zero (hu : Continuous u) (hc : 0 < c) (hcu : ∀ x, c ≤ u x) (huC : ∀ x, u x ≤ C) (hκ : 0 < κ)
    (hW : StrongConvexOn univ κ fun v : E d => (1 - α ^ 2) / 2 * ‖v‖ ^ 2 - Real.log (u v) - Real.log (heat 1 u (α • v)))
    {z : CE d} (hz : ‖imC z‖ ^ 2 < κ) : heatC u z ≠ 0 := by
  have hg := gaussConst_pos (V := E d)
  set x := reC z with hx
  set θ := imC z with hθ
  have hup : ∀ v, 0 < u v := fun v => hc.trans_le (hcu v)
  -- the potential of the conditional law
  set P : E d → ℝ := fun v => ‖v‖ ^ 2 / 2 - Real.log (u v) - ⟪x, v⟫ with hP
  have hPc : StrongConvexOn univ κ P := by
    have h1 : ConvexOn ℝ univ fun v : E d => ‖α • v‖ ^ 2 / 2 + Real.log (heat 1 u (α • v)) := by
      refine ⟨convex_univ, fun y _ w _ a b ha hb hab => ?_⟩
      have h := (convexOn_log_heat hu hc hcu huC).2 (mem_univ (α • y)) (mem_univ (α • w)) ha hb hab
      have e : α • (a • y + b • w) = a • α • y + b • α • w := by rw [smul_add, smul_comm α a, smul_comm α b]
      beta_reduce at h ⊢
      rw [e]; exact h
    have h2 : ConvexOn ℝ univ fun v : E d => -⟪x, v⟫ := by
      refine ⟨convex_univ, fun y _ w _ a b _ _ _ => le_of_eq ?_⟩
      beta_reduce
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]; ring
    have h3 := _root_.StrongConvexOn.add_convexOn hW (h1.add h2)
    convert h3 using 1
    funext v
    simp only [hP, Pi.add_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  set Q := volume.tilted fun v : E d => -P v with hQ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted_neg hPc hκ
  have hX : MemLp (fun v => ⟪θ, v⟫) 2 Q := (memLp_id_tilted_neg hPc hκ).const_inner θ
  have hvar : variance (fun v => ⟪θ, v⟫) Q < 1 :=
    (variance_inner_tilted_neg_le hPc hκ θ).trans_lt ((div_lt_one hκ).2 hz)
  have hne := integral_cexp_ne_zero hX hvar
  -- the Gaussian integral is a multiple of the characteristic function
  have e1 : ∀ v, gaussC (z - toC v) * ((gaussConst (E d) * u v : ℝ) : ℂ) =
      (Complex.exp (((‖θ‖ ^ 2 - ‖x‖ ^ 2) / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪θ, x⟫ : ℝ))) * gaussConst (E d)) *
        (Complex.exp (Complex.I * (⟪θ, v⟫ : ℝ)) * ((Real.exp (-P v) : ℝ) : ℂ)) := fun v => by
    have h1 : Real.exp (-P v) = Real.exp (⟪x, v⟫ - ‖v‖ ^ 2 / 2) * u v := by
      rw [show -P v = (⟪x, v⟫ - ‖v‖ ^ 2 / 2) + Real.log (u v) by simp only [hP]; ring, Real.exp_add, Real.exp_log (hup v)]
    have h2 : gaussC (z - toC v) = Complex.exp (((‖θ‖ ^ 2 - ‖x‖ ^ 2) / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪θ, x⟫ : ℝ))) *
        (Complex.exp (Complex.I * (⟪θ, v⟫ : ℝ)) * ((Real.exp (⟪x, v⟫ - ‖v‖ ^ 2 / 2) : ℝ) : ℂ)) := by
      rw [gaussC, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [← pt_eq z, ← hx, ← hθ, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply,
        PiLp.inner_apply]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, pt_apply, toC_apply]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      linear_combination (-(θ i : ℂ) ^ 2 / 2) * Complex.I_sq
    rw [h1, h2]; push_cast; ring
  have hZ : 0 < ∫ v, Real.exp (-P v) := by
    refine integral_exp_pos ?_
    by_contra h
    have h2 : Q = 0 := tilted_of_not_integrable h
    exact IsProbabilityMeasure.ne_zero Q h2
  have e2 : ∫ v, Complex.exp (Complex.I * (⟪θ, v⟫ : ℝ)) ∂Q = (((∫ v, Real.exp (-P v))⁻¹ : ℝ) : ℂ) *
      ∫ v, Complex.exp (Complex.I * (⟪θ, v⟫ : ℝ)) * ((Real.exp (-P v) : ℝ) : ℂ) := by
    rw [hQ, integral_tilted, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [Complex.real_smul]; push_cast; ring
  rw [heatC]
  simp_rw [e1]
  rw [integral_const_mul]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.2 hg.ne')) fun h0 => hne ?_
  rw [e2, h0, mul_zero]

end SGF.Strip
