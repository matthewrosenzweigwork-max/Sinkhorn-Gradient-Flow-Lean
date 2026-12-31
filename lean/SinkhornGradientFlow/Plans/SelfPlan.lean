module
public import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import SinkhornGradientFlow.Plans.GaussianKernel

/-! # Exponential moments of the displacement in the self plan

The first two estimates (eq:subgauss) of Lemma 3.1 of the manuscript (lines 2497–2560): for `(X,X') ∼ π_{q,q}`,
`E e^{v·(X-X')} ≤ e^{ε|v|²/2}` and `E e^{a|X-X'|²} ≤ (1-2aε)^{-d/2}`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}

instance (ε : Coeff) (q : PTwo V) (f : V → ℝ) : SigmaFinite (selfFactor ε q f) := by
  unfold selfFactor; infer_instance

/-- the density of the optimal plan is `K` with respect to the product of the two factors -/
theorem lintegral_dualDensity_mul (ε : Coeff) (q ν : PTwo V) (hf : Measurable f) (hg : Measurable g)
    {F : V × V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) * F z ∂(q.meas.prod ν.meas) =
      ∫⁻ x, ∫⁻ y, gaussK ε x y * F (x, y) ∂(selfFactor ε ν g) ∂(selfFactor ε q f) := by
  rw [lintegral_prod _ (by fun_prop), selfFactor, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (Measurable.lintegral_prod_right' (f := fun z : V × V => gaussK ε z.1 z.2 * F z) (by fun_prop))]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, selfFactor, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← mul_assoc, gaussK, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, dualDensity_eq]
  congr 3
  ring

theorem IsDualPair.lintegral_optimalPlan (h : IsDualPair ε q ν f g) {F : V × V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂optimalPlan ε q ν =
      ∫⁻ x, ∫⁻ y, gaussK ε x y * F (x, y) ∂(selfFactor ε ν g) ∂(selfFactor ε q f) := by
  rw [h.optimalPlan_eq, lintegral_withDensity_eq_lintegral_mul _ h.measurable_density.ennreal_ofReal hF,
    ← lintegral_dualDensity_mul ε q ν h.measurable_left h.measurable_right hF]
  rfl

/-- `‖k * σ_q‖₂ = 1`, (selfnorm) -/
theorem IsDualPair.lintegral_gaussConv_sq (h : IsDualPair ε q q f f) :
    ∫⁻ z, gaussConv ε (selfFactor ε q f) z ^ 2 = 1 := by
  simp_rw [sq]
  rw [lintegral_gaussConv_mul_self]
  have := h.lintegral_optimalPlan (F := fun _ => 1) measurable_const
  simpa using this.symm

/-- `K σ_q ≤ 1` everywhere, (selfnorm) -/
theorem IsDualPair.lintegral_gaussK_le_one (h : IsDualPair ε q q f f) (x : V) :
    ∫⁻ y, gaussK ε x y ∂(selfFactor ε q f) ≤ 1 := by
  rw [gaussConv_gaussk]
  have h1 := lintegral_mul_sq_le (P := (volume : Measure V)) (F := fun z => ENNReal.ofReal (gaussk ε (z - x)))
    (G := gaussConv ε (selfFactor ε q f)) (by fun_prop) (by fun_prop)
  rw [h.lintegral_gaussConv_sq] at h1
  simp_rw [sq (ENNReal.ofReal _)] at h1
  rw [lintegral_gaussk_mul] at h1
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (by simpa [gaussK] using h1)

/-- (eq:subgauss), first part -/
theorem lintegral_exp_inner_sub_le (ε : Coeff) (q : PTwo V) (v : V) :
    ∫⁻ z, ENNReal.ofReal (Real.exp ⟪v, z.1 - z.2⟫) ∂optimalPlan ε q q ≤
      ENNReal.ofReal (Real.exp (ε.1 * ‖v‖ ^ 2 / 2)) := by
  have hε := ε.2
  obtain ⟨f, h⟩ := exists_isDualPair_self ε q
  set S := gaussConv ε (selfFactor ε q f)
  have h1 : ∫⁻ z, S z * S (z - ε.1 • v) ≤ 1 := by
    have h2 := lintegral_mul_sq_le (P := (volume : Measure V)) (F := S) (G := fun z => S (z - ε.1 • v))
      (by fun_prop) ((measurable_gaussConv ε _).comp (measurable_id.sub_const _)).aemeasurable
    rw [lintegral_sub_right_eq_self (fun z => S z ^ 2), h.lintegral_gaussConv_sq] at h2
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (by simpa using h2)
  rw [lintegral_gaussConv_mul] at h1
  rw [h.lintegral_optimalPlan (by fun_prop)]
  calc _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (ε.1 * ‖v‖ ^ 2 / 2)) * gaussK ε x (y + ε.1 • v)
        ∂(selfFactor ε q f) ∂(selfFactor ε q f) := by
        refine lintegral_congr fun x => lintegral_congr fun y => ?_
        rw [gaussK, gaussK, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        rw [← sub_sub, norm_sub_sq_real (x - y), inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε,
          real_inner_comm v]
        field_simp
        ring
    _ = ENNReal.ofReal (Real.exp (ε.1 * ‖v‖ ^ 2 / 2)) * ∫⁻ x, ∫⁻ y, gaussK ε x (y + ε.1 • v)
        ∂(selfFactor ε q f) ∂(selfFactor ε q f) := by
        rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right'
          (f := fun z : V × V => gaussK ε z.1 (z.2 + ε.1 • v)) (by unfold gaussK; fun_prop))]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ (by unfold gaussK; fun_prop)]
    _ ≤ _ := mul_le_of_le_one_right' h1

/-- (eq:subgauss), second part -/
theorem lintegral_exp_sq_sub_le (ε : Coeff) (q : PTwo V) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (2 * ε.1)) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z.1 - z.2‖ ^ 2)) ∂optimalPlan ε q q ≤
      ENNReal.ofReal ((1 - 2 * a * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2)) := by
  have hε := ε.2
  have h2aε : 0 < 1 - 2 * a * ε.1 := by rw [lt_div_iff₀ (by positivity)] at ha'; linarith
  set b := 1 / (4 * a) with hb
  have hb0 : 0 < b := by positivity
  set C : ℝ := (Real.pi / b) ^ (-((Module.finrank ℝ V : ℝ) / 2)) with hC
  have hCp : 0 < C := by positivity
  have h1 : ∀ w : V, ENNReal.ofReal (Real.exp (a * ‖w‖ ^ 2)) =
      ENNReal.ofReal C * ∫⁻ v : V, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2 + ⟪w, v⟫)) := by
    intro w
    rw [lintegral_exp_neg_mul_sq_add_inner hb0, ← mul_assoc, ← ENNReal.ofReal_mul hCp.le, hC,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    congr 2
    rw [hb]; field_simp
  have hbε : 0 < b - ε.1 / 2 := by
    rw [hb, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  calc _ = ENNReal.ofReal C * ∫⁻ v : V, ∫⁻ z, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) *
        ENNReal.ofReal (Real.exp ⟪v, z.1 - z.2⟫) ∂optimalPlan ε q q := by
        simp_rw [h1]
        rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := fun p : (V × V) × V =>
          ENNReal.ofReal (Real.exp (-b * ‖p.2‖ ^ 2 + ⟪p.1.1 - p.1.2, p.2⟫))) (by fun_prop)),
          lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
        congr 1
        refine lintegral_congr fun v => lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, real_inner_comm]
    _ ≤ ENNReal.ofReal C * ∫⁻ v : V, ENNReal.ofReal (Real.exp (-(b - ε.1 / 2) * ‖v‖ ^ 2)) := by
        gcongr with v
        rw [lintegral_const_mul _ (by fun_prop)]
        refine (mul_le_mul_right (lintegral_exp_inner_sub_le ε q v) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
    _ = _ := by
        rw [lintegral_exp_neg_mul_sq hbε, ← ENNReal.ofReal_mul hCp.le]
        congr 1
        rw [hC, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity), neg_div, Real.rpow_neg h2aε.le, ← Real.inv_rpow h2aε.le]
        congr 1
        have h2 : b - ε.1 / 2 = (1 - 2 * a * ε.1) / (4 * a) := by rw [hb]; field_simp; ring
        rw [h2, hb]
        field_simp

end SGF
