module
public import SinkhornGradientFlow.Plans.Tilt
public import SinkhornGradientFlow.Defs.Shared
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Statements of the introduction and Section 2

N009, l. 762–776: where the denominator of (s2:row) is finite near a point, the conditional mean is differentiable there, with the
conditional covariance as derivative. No Gaussian moment is assumed. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the exponential of the sum of the coordinates is below the sum over the vertices -/
theorem exp_sum_abs_le_sum_signs {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (c : ℝ) :
    Real.exp (c * ∑ i, |u i|) ≤ ∑ σ : ι → Bool, Real.exp (c * ∑ i, (if σ i then u i else -u i)) := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun σ : ι → Bool => Real.exp (c * ∑ i, (if σ i then u i else -u i)))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ fun i => decide (0 ≤ u i)))
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ u i
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.1 h)]

/-- **l. 764–770**: the pointwise bound by the exponentials at the vertices of a cube; `σ i = ±1` -/
theorem vertex_bound (d : ℕ) (ε : Coeff) {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ x x' y : E d, (∀ i, |x' i - x i| ≤ a / 2) →
    (1 + ‖y‖ ^ 2) * Real.exp (⟪x', y⟫ / ε.1) ≤
      C * ∑ σ : Fin d → Bool, Real.exp (⟪x + WithLp.toLp 2 (fun i => if σ i then a else -a), y⟫ / ε.1) := by
  have hε := ε.2
  set c := a / (2 * ε.1) with hc
  have c0 : 0 < c := by positivity
  refine ⟨1 + 2 / c ^ 2, fun x x' y hx => ?_⟩
  set s := ∑ i, |y i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hy : ‖y‖ ≤ s := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨s0, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have h1 : 1 + ‖y‖ ^ 2 ≤ (1 + 2 / c ^ 2) * Real.exp (c * s) := by
    have e1 := Real.one_le_exp (show 0 ≤ c * s by positivity)
    have e2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c * s by positivity)
    have e3 : ‖y‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have e4 : s ^ 2 ≤ 2 / c ^ 2 * Real.exp (c * s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg c0.le s0]
    linarith
  have in1 (z : E d) : ⟪z, y⟫ = ∑ i, z i * y i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have h2 : ⟪x', y⟫ / ε.1 ≤ ⟪x, y⟫ / ε.1 + c * s := by
    have : ⟪x', y⟫ ≤ ⟪x, y⟫ + a / 2 * s := by
      rw [in1, in1, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (le_abs_self _).trans ((abs_mul (x' i - x i) (y i)).le.trans (mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)))
      linarith
    calc _ ≤ (⟪x, y⟫ + a / 2 * s) / ε.1 := by gcongr
      _ = _ := by rw [hc]; field_simp
  have h3 := exp_sum_abs_le_sum_signs (fun i => y i) (a / ε.1)
  calc _ ≤ ((1 + 2 / c ^ 2) * Real.exp (c * s)) * (Real.exp (⟪x, y⟫ / ε.1) * Real.exp (c * s)) := by
        rw [← Real.exp_add]; gcongr
    _ = (1 + 2 / c ^ 2) * (Real.exp (⟪x, y⟫ / ε.1) * Real.exp (a / ε.1 * s)) := by
        have : Real.exp (a / ε.1 * s) = Real.exp (c * s) * Real.exp (c * s) := by rw [← Real.exp_add, hc]; congr 1; field_simp; ring
        rw [this]; ring
    _ ≤ (1 + 2 / c ^ 2) * (Real.exp (⟪x, y⟫ / ε.1) * ∑ σ : Fin d → Bool, Real.exp (a / ε.1 * ∑ i, (if σ i then y i else -y i))) := by gcongr
    _ = _ := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Real.exp_add, inner_add_left, in1 (WithLp.toLp 2 fun i => if σ i then a else -a), add_div, Finset.mul_sum, Finset.sum_div]
        congr 1
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        dsimp only
        split_ifs <;> ring

variable {μ : Measure V} {c : ℝ}

/-- finiteness of a Laplace transform near a point gives an exponential moment of the tilted measure -/
theorem exists_exp_norm_tilted {t : ℝ} (ht : 0 < t) {β : Measure V} {x : V}
    (hx : ∀ᶠ x' in 𝓝 x, Integrable (fun y => Real.exp (⟪x', y⟫ / t)) β) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun y => Real.exp (c * ‖y‖)) (β.tilted fun y => ⟪x, y⟫ / t) := by
  set b := stdOrthonormalBasis ℝ V
  let u : (Fin (Module.finrank ℝ V) → Bool) → V := fun σ => ∑ i, (if σ i then b i else -b i)
  have h1 (σ) : Tendsto (fun a : ℝ => x + a • u σ) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun a : ℝ => x + a • u σ := by fun_prop
    have h := this.tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha, a0⟩ := ((eventually_all.2 fun σ => (h1 σ).eventually hx).and self_mem_nhdsWithin).exists
  have a0 : 0 < a := a0
  refine ⟨a / t, by positivity, (integrable_tilted_iff hx.self_of_nhds _).2 ?_⟩
  refine (integrable_finsetSum Finset.univ fun σ _ => ha σ).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  have hy : ‖y‖ ≤ ∑ i, |⟪b i, y⟫| := by
    calc ‖y‖ = ‖∑ i, ⟪b i, y⟫ • b i‖ := by rw [b.sum_repr']
      _ ≤ ∑ i, ‖⟪b i, y⟫ • b i‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ Real.exp (⟪x, y⟫ / t) * Real.exp (a / t * ∑ i, |⟪b i, y⟫|) := by gcongr
    _ ≤ Real.exp (⟪x, y⟫ / t) * ∑ σ : Fin (Module.finrank ℝ V) → Bool, Real.exp (a / t * ∑ i, (if σ i then ⟪b i, y⟫ else -⟪b i, y⟫)) := by
        gcongr; exact exp_sum_abs_le_sum_signs _ _
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Real.exp_add, inner_add_left, inner_smul_left, sum_inner, add_div]
        have e (i) : ⟪if σ i then b i else -b i, y⟫ = if σ i then ⟪b i, y⟫ else -⟪b i, y⟫ := by split_ifs <;> simp
        simp only [e, conj_trivial]
        congr 2; ring

/-- differentiation of a weighted Laplace transform at the origin under an exponential moment -/
theorem hasFDerivAt_laplace_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : V → F} (hc : 0 < c)
    (hμ : Integrable (fun y => Real.exp (c * ‖y‖)) μ) (hw : AEStronglyMeasurable w μ) (hM : ∀ y, ‖w y‖ ≤ ‖y‖ + 1) :
    HasFDerivAt (fun t : V => ∫ y, Real.exp ⟪t, y⟫ • w y ∂μ) (∫ y, (innerSL ℝ y).smulRight (w y) ∂μ) 0 := by
  have hs : AEStronglyMeasurable (fun y => (innerSL ℝ y).smulRight (w y)) μ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V F).continuous₂.comp_aestronglyMeasurable₂ (innerSL ℝ).continuous.aestronglyMeasurable hw
  set k := c / 3 with hk
  have k0 : 0 < k := by positivity
  have b1 (y : V) : ‖y‖ ≤ k⁻¹ * Real.exp (k * ‖y‖) := by
    rw [← div_eq_inv_mul, le_div_iff₀ k0]; linarith [Real.add_one_le_exp (k * ‖y‖)]
  have b2 (y : V) : ‖y‖ + 1 ≤ (k⁻¹ + 1) * Real.exp (k * ‖y‖) := by
    linarith [b1 y, Real.one_le_exp (show 0 ≤ k * ‖y‖ by positivity)]
  have b3 (y : V) : Real.exp (c * ‖y‖) = Real.exp (k * ‖y‖) * (Real.exp (k * ‖y‖) * Real.exp (k * ‖y‖)) := by
    rw [← Real.exp_add, ← Real.exp_add, hk]; congr 1; ring
  have b4 (y : V) : 1 ≤ Real.exp (k * ‖y‖) := Real.one_le_exp (by positivity)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := (0 : V)) (s := Metric.ball 0 k)
    (F := fun t y => Real.exp ⟪t, y⟫ • w y) (F' := fun t y => Real.exp ⟪t, y⟫ • (innerSL ℝ y).smulRight (w y))
    (bound := fun y => k⁻¹ * (k⁻¹ + 1) * Real.exp (c * ‖y‖)) (Metric.ball_mem_nhds _ k0)
    (Eventually.of_forall fun t => AEStronglyMeasurable.smul (by fun_prop) hw) ?_ ?_ ?_ (hμ.const_mul _) ?_
  · simpa using h
  · refine (hμ.const_mul (k⁻¹ + 1)).mono' (AEStronglyMeasurable.smul (by fun_prop) hw) (ae_of_all _ fun y => ?_)
    rw [inner_zero_left, Real.exp_zero, one_smul]
    refine (hM y).trans ((b2 y).trans ?_)
    rw [b3]
    gcongr
    exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le (b4 y) (b4 y))
  · exact AEStronglyMeasurable.smul (f := fun y => Real.exp ⟪(0 : V), y⟫) (by fun_prop) hs
  · refine ae_of_all _ fun y t ht => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, b3]
    have h1 : ⟪t, y⟫ ≤ k * ‖y‖ := (real_inner_le_norm t y).trans (mul_le_mul_of_nonneg_right (by simpa using (Metric.mem_ball.1 ht).le) (norm_nonneg y))
    calc _ ≤ Real.exp (k * ‖y‖) * ((k⁻¹ * Real.exp (k * ‖y‖)) * ((k⁻¹ + 1) * Real.exp (k * ‖y‖))) := by
          gcongr
          · exact b1 y
          · exact (hM y).trans (b2 y)
      _ = _ := by ring
  · refine ae_of_all _ fun y t _ => ?_
    have h1 : HasFDerivAt (fun t : V => ⟪t, y⟫) (innerSL ℝ y) t := by
      have h0 := (innerSL ℝ y).hasFDerivAt (x := t)
      rwa [show (⇑(innerSL ℝ y) : V → ℝ) = fun t => ⟪t, y⟫ from funext fun t => real_inner_comm t y] at h0
    refine (h1.exp.smul_const (w y)).congr_fderiv ?_
    ext v
    simp [mul_smul]

theorem integrable_sq_of_exp (hc : 0 < c) (hμ : Integrable (fun y : V => Real.exp (c * ‖y‖)) μ) : Integrable (fun y : V => ‖y‖ ^ 2) μ := by
  refine (hμ.const_mul (2 / c ^ 2)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c * ‖y‖ by positivity)
  nlinarith [mul_nonneg hc.le (norm_nonneg y)]

/-- the derivative at the origin of the mean of the tilts, in coordinates -/
theorem hasFDerivAt_tiltMean_of_exp [IsProbabilityMeasure μ] (hc : 0 < c) (hμ : Integrable (fun y => Real.exp (c * ‖y‖)) μ) :
    ∃ D : V →L[ℝ] V, HasFDerivAt (tiltMean μ) D 0 ∧ ∀ v w, ⟪D v, w⟫ = ∫ y, ⟪y - ∫ z, z ∂μ, v⟫ * ⟪y - ∫ z, z ∂μ, w⟫ ∂μ := by
  have h1 := hasFDerivAt_laplace_zero (w := fun y : V => y) hc hμ (by fun_prop) fun y => by linarith
  have h2 := hasFDerivAt_laplace_zero (w := fun _ : V => (1 : ℝ)) hc hμ (by fun_prop) fun y => by simp
  simp only [smul_eq_mul, mul_one] at h2
  have hm : MemLp (fun y : V => y) 2 μ := (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (integrable_sq_of_exp hc hμ)
  have hi : Integrable (fun y : V => y) μ := hm.integrable one_le_two
  have e2 : ∫ y, (innerSL ℝ y).smulRight (1 : ℝ) ∂μ = innerSL ℝ (∫ y, y ∂μ) := by
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ext v; rw [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one]
  rw [e2] at h2
  have e0 : ∫ y, Real.exp ⟪(0 : V), y⟫ ∂μ = 1 := by simp
  have e : tiltMean μ = fun t => (∫ y, Real.exp ⟪t, y⟫ ∂μ)⁻¹ • ∫ y, Real.exp ⟪t, y⟫ • y ∂μ := by
    funext t
    rw [tiltMean, integral_tilted, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [smul_smul]; rw [div_eq_inv_mul])
  have h3 := (hasDerivAt_inv (x := ∫ y, Real.exp ⟪(0 : V), y⟫ ∂μ) (by rw [e0]; exact one_ne_zero)).comp_hasFDerivAt (0 : V) h2
  have h4 := h3.smul h1
  refine ⟨∫ y, (innerSL ℝ y).smulRight y ∂μ - (innerSL ℝ (∫ y, y ∂μ)).smulRight (∫ y, y ∂μ), ?_, fun v w => ?_⟩
  · rw [e]
    refine h4.congr_fderiv ?_
    ext v
    simp [sub_eq_add_neg]
  · set m := ∫ y, y ∂μ
    have hT : Integrable (fun y => (innerSL ℝ y).smulRight y) μ := by
      refine (integrable_sq_of_exp hc hμ).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ V V).continuous₂.comp ((innerSL ℝ).continuous.prodMk continuous_id)).aestronglyMeasurable
      · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
    have hv (v : V) : MemLp (fun y => ⟪y, v⟫) 2 μ := hm.inner_const v
    have i1 : Integrable (fun y => ⟪y, v⟫ * ⟪y, w⟫) μ := (hv v).integrable_mul (hv w)
    have i2 (v : V) (a : ℝ) : Integrable (fun y => a * ⟪y, v⟫) μ := ((hv v).integrable one_le_two).const_mul a
    have i3 (v : V) : ∫ y, ⟪y, v⟫ ∂μ = ⟪m, v⟫ := by
      rw [real_inner_comm, ← integral_inner hi v]; simp only [real_inner_comm v]
    have a1 : ⟪(∫ y, (innerSL ℝ y).smulRight y ∂μ) v, w⟫ = ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂μ := by
      rw [ContinuousLinearMap.integral_apply hT, real_inner_comm,
        ← integral_inner (show Integrable (fun y => ((innerSL ℝ y).smulRight y : V →L[ℝ] V) v) μ from (ContinuousLinearMap.apply ℝ V v).integrable_comp hT)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [inner_smul_right, real_inner_comm w]
    have a2 : (fun y : V => ⟪y - m, v⟫ * ⟪y - m, w⟫) = fun y => (⟪y, v⟫ * ⟪y, w⟫ - ⟪m, w⟫ * ⟪y, v⟫ - ⟪m, v⟫ * ⟪y, w⟫) + ⟪m, v⟫ * ⟪m, w⟫ := by
      funext y; rw [inner_sub_left, inner_sub_left]; ring
    have i4 : Integrable (fun y => ⟪y, v⟫ * ⟪y, w⟫ - ⟪m, w⟫ * ⟪y, v⟫) μ := i1.sub (i2 v _)
    have i5 : Integrable (fun y => ⟪y, v⟫ * ⟪y, w⟫ - ⟪m, w⟫ * ⟪y, v⟫ - ⟪m, v⟫ * ⟪y, w⟫) μ := i4.sub (i2 w _)
    rw [a2, integral_add i5 (integrable_const _), integral_sub i4 (i2 w _), integral_sub i1 (i2 v _), integral_const_mul, integral_const_mul, i3, i3,
      _root_.sub_apply, inner_sub_left, a1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left]
    simp
    ring

/-- **l. 762–776**: at every point near which the denominator of (s2:row) is finite the conditional mean defined by (s2:row) is differentiable, and its derivative
is the conditional covariance divided by `ε`. No Gaussian moment is assumed -/
theorem local_row_derivative (ε : Coeff) {β : Measure V} [SFinite β] (hβ : β ≠ 0) {x : V}
    (hx : ∀ᶠ x' in 𝓝 x, Integrable (fun y => Real.exp (⟪x', y⟫ / ε.1)) β) :
    let κ : V → Measure V := fun x' => β.tilted fun y => ⟪x', y⟫ / ε.1
    let B : V → V := fun x' => ∫ y, y ∂κ x'
    Integrable (fun y => ‖y‖ ^ 2) (κ x) ∧ DifferentiableAt ℝ B x ∧
      ∀ v w, ε.1 * ⟪fderiv ℝ B x v, w⟫ = ∫ y, ⟪y - B x, v⟫ * ⟪y - B x, w⟫ ∂κ x := by
  intro κ B
  have hε := ε.2
  obtain ⟨c, hc, hexp⟩ := exists_exp_norm_tilted hε hx
  have : NeZero β := ⟨hβ⟩
  have hP : IsProbabilityMeasure (κ x) := isProbabilityMeasure_tilted hx.self_of_nhds
  obtain ⟨D, h1, h2⟩ := hasFDerivAt_tiltMean_of_exp hc hexp
  have e : B = fun x' => tiltMean (κ x) ((ε.1)⁻¹ • (x' - x)) := by
    funext x'
    simp only [B, κ, tiltMean]
    rw [tilted_tilted hx.self_of_nhds]
    congr 2; funext y
    simp only [Pi.add_apply]
    rw [inner_smul_left, inner_sub_left, conj_trivial]; ring
  have h3 : HasFDerivAt (fun x' : V => (ε.1)⁻¹ • (x' - x)) ((ε.1)⁻¹ • ContinuousLinearMap.id ℝ V) x := ((hasFDerivAt_id x).sub_const x).const_smul _
  have h4 : HasFDerivAt B (D.comp ((ε.1)⁻¹ • ContinuousLinearMap.id ℝ V)) x := by
    rw [e]
    refine HasFDerivAt.comp (g := tiltMean (κ x)) x ?_ h3
    rw [sub_self, smul_zero]; exact h1
  refine ⟨integrable_sq_of_exp hc hexp, h4.differentiableAt, fun v w => ?_⟩
  rw [h4.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, _root_.smul_apply, inner_smul_left, conj_trivial, mul_inv_cancel_left₀ hε.ne', h2]

end SGF
