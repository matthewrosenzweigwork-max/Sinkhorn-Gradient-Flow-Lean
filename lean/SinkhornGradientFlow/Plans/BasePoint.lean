module
public import SinkhornGradientFlow.Plans.Tilt
public import SinkhornGradientFlow.Plans.RowLaw
public import SinkhornGradientFlow.Plans.SelfPlan

/-! # The conditional laws as exponential tilts of one of them

If the weight in (s2:row) of the manuscript (line 748) is integrable at `x₀`, every conditional law is the tilt of the
law at `x₀` by `e^{(x-x₀)·y/ε}`. A base point `x₀` whose law has a Gaussian moment exists when `ν` has a Gaussian moment
and for the self plan (lines 1255-1275). At a base point the conditional mean is a real analytic function. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} {x₀ : V} {b : ℝ}

theorem rowLaw_eq_tilted (hx : Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas) (x : V) :
    rowLaw ε ν g x = (rowLaw ε ν g x₀).tilted fun y => ⟪(ε.1)⁻¹ • (x - x₀), y⟫ := by
  rw [rowLaw, rowLaw, tilted_tilted hx]
  congr with y
  simp only [Pi.add_apply, inner_smul_left, inner_sub_left, conj_trivial]
  ring

theorem rowFinite_of_base (hx : Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas) (hb : 0 < b)
    (hG : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (rowLaw ε ν g x₀)) (x : V) : RowFinite ε ν g x := by
  have e : ∀ y, (⟪x, y⟫ - g y) / ε.1 = (⟪x₀, y⟫ - g y) / ε.1 + ⟪(ε.1)⁻¹ • (x - x₀), y⟫ := fun y => by
    simp only [inner_smul_left, inner_sub_left, conj_trivial]; ring
  refine ⟨((integrable_tilted_iff hx _).1 (integrable_exp_inner_of_gaussian hb hG ((ε.1)⁻¹ • (x - x₀)))).congr
    (ae_of_all _ fun y => ?_), ((integrable_tilted_iff hx _).1
    (integrable_norm_mul_exp_inner hb hG ((ε.1)⁻¹ • (x - x₀)))).congr (ae_of_all _ fun y => ?_)⟩
  · simp only [smul_eq_mul]; rw [e, Real.exp_add]
  · simp only [smul_eq_mul]; rw [e, Real.exp_add]; ring

theorem IsDualPair.condMean_eq_tiltMean (h : IsDualPair ε q ν f g)
    (hx : Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas) (x : V) :
    condMean ε q ν x = tiltMean (rowLaw ε ν g x₀) ((ε.1)⁻¹ • (x - x₀)) := by
  rw [h.condMean_eq, rowLaw_eq_tilted hx, tiltMean]

theorem IsDualPair.analyticOnNhd_condMean (h : IsDualPair ε q ν f g)
    (hx : Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas) (hb : 0 < b)
    (hG : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (rowLaw ε ν g x₀)) :
    AnalyticOnNhd ℝ (condMean ε q ν) univ := by
  rw [funext (h.condMean_eq_tiltMean hx)]
  refine (analyticOnNhd_tiltMean hb hG).comp (g := tiltMean (rowLaw ε ν g x₀)) ?_ (mapsTo_univ _ _)
  exact (analyticOnNhd_id.sub analyticOnNhd_const).const_smul

/-! ### existence of base points -/

theorem integrable_iff_lintegral_ne_top {μ : Measure V} (c : ℝ) :
    Integrable (fun y => Real.exp (c * ‖y‖ ^ 2)) μ ↔ ∫⁻ y, ENNReal.ofReal (Real.exp (c * ‖y‖ ^ 2)) ∂μ ≠ ∞ := by
  rw [← lt_top_iff_ne_top, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
  exact ⟨fun h => h.2, fun h => ⟨by fun_prop, h⟩⟩

/-- a Gaussian moment around `x₀` gives one around the origin -/
theorem lintegral_exp_sq_le_of_shift (μ : Measure V) {a R : ℝ} (ha : 0 ≤ a) (hR : ‖x₀‖ ≤ R) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (a / 2 * ‖y‖ ^ 2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (a * R ^ 2)) * ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖x₀ - y‖ ^ 2)) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  gcongr
  have h1 : ‖y‖ ≤ ‖x₀ - y‖ + ‖x₀‖ := by rw [norm_sub_rev]; simpa using norm_add_le (y - x₀) x₀
  have h2 : ‖y‖ ^ 2 ≤ 2 * ‖x₀ - y‖ ^ 2 + 2 * R ^ 2 := by
    nlinarith [norm_nonneg y, norm_nonneg x₀, norm_nonneg (x₀ - y), sq_nonneg (‖x₀ - y‖ - ‖x₀‖)]
  nlinarith

theorem IsDualPair.lintegral_lintegral_rowLaw_prod (h : IsDualPair ε q ν f g) {F : V × V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (x, y) ∂(rowLaw ε ν g x) ∂q.meas = ∫⁻ z, F z ∂optimalPlan ε q ν := by
  rw [h.optimalPlan_eq_compProd, Measure.lintegral_compProd hF]
  rfl

/-- a base point in a ball with a quantitative bound -/
theorem IsDualPair.exists_base_le (h : IsDualPair ε q ν f g) {F : V × V → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0∞}
    (hC0 : C ≠ 0) (hC : C ≠ ∞) (hFC : ∫⁻ z, F z ∂optimalPlan ε q ν ≤ C) {R : ℝ}
    (hR : q.meas (Metric.closedBall 0 R)ᶜ ≤ 4⁻¹) :
    ∃ x₀, ‖x₀‖ ≤ R ∧ Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas ∧
      ∫⁻ y, F (x₀, y) ∂(rowLaw ε ν g x₀) ≤ 4 * C := by
  have hm : Measurable fun x => ∫⁻ y, F (x, y) ∂(rowLaw ε ν g x) :=
    hF.lintegral_kernel_prod_right' (κ := rowKernel ε ν h.measurable_right)
  have h1 : q.meas {x | 4 * C ≤ ∫⁻ y, F (x, y) ∂(rowLaw ε ν g x)} ≤ 4⁻¹ := by
    refine (meas_ge_le_lintegral_div hm.aemeasurable (by simpa using hC0) (ENNReal.mul_ne_top (by simp) hC)).trans ?_
    rw [h.lintegral_lintegral_rowLaw_prod hF]
    calc _ ≤ C / (4 * C) := by gcongr
      _ = 4⁻¹ := by rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
        ENNReal.inv_mul_cancel hC0 hC, mul_one]
  by_contra! hcon
  have h2 : ∀ᵐ x ∂q.meas, x ∈ (Metric.closedBall 0 R)ᶜ ∪ {x | 4 * C ≤ ∫⁻ y, F (x, y) ∂(rowLaw ε ν g x)} := by
    filter_upwards [h.ae_exp_eq] with x hx
    by_cases hxR : ‖x‖ ≤ R
    · exact Or.inr (hcon x hxR hx.1).le
    · exact Or.inl (by simpa using hxR)
  have h3 : (1 : ℝ≥0∞) ≤ 4⁻¹ + 4⁻¹ := by
    rw [← measure_univ (μ := q.meas)]
    exact (measure_mono_ae (h2.mono fun x hx _ => hx)).trans ((measure_union_le _ _).trans (add_le_add hR h1))
  have h4 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (4⁻¹) by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [h4, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
  norm_num at h3

/-- a base point exists when the second marginal has a Gaussian moment and for the self plan -/
theorem IsDualPair.exists_base (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    ∃ b > 0, ∃ x₀, Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / ε.1)) ν.meas ∧
      Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (rowLaw ε ν g x₀) := by
  rcases hν with ⟨a, ha, hν⟩ | rfl
  · have h1 := (integrable_iff_lintegral_ne_top a).1 hν
    rw [← h.lintegral_lintegral_rowLaw (by fun_prop)] at h1
    have hm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(rowLaw ε ν g x) :=
      Measurable.lintegral_kernel (κ := rowKernel ε ν h.measurable_right) (by fun_prop)
    obtain ⟨x, hx1, hx2⟩ := (h.ae_exp_eq.and (ae_lt_top hm h1)).exists
    exact ⟨a, ha, x, hx1.1, (integrable_iff_lintegral_ne_top a).2 hx2.ne⟩
  · have hε := ε.2
    have hF : Measurable fun z : V × V => ENNReal.ofReal (Real.exp (1 / (4 * ε.1) * ‖z.1 - z.2‖ ^ 2)) := by fun_prop
    have h1 := ((lintegral_exp_sq_sub_le ε ν (a := 1 / (4 * ε.1)) (by positivity)
      (by gcongr; linarith)).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← h.lintegral_lintegral_rowLaw_prod hF] at h1
    have hm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (Real.exp (1 / (4 * ε.1) * ‖x - y‖ ^ 2)) ∂(rowLaw ε ν g x) :=
      hF.lintegral_kernel_prod_right' (κ := rowKernel ε ν h.measurable_right)
    obtain ⟨x, hx1, hx2⟩ := (h.ae_exp_eq.and (ae_lt_top hm h1)).exists
    exact ⟨1 / (4 * ε.1) / 2, by positivity, x, hx1.1, (integrable_iff_lintegral_ne_top _).2
      ((lintegral_exp_sq_le_of_shift _ (by positivity) le_rfl).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx2)).ne⟩

theorem IsDualPair.rowFinite (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    RowFinite ε ν g x :=
  let ⟨_, hb, _, hx, hG⟩ := h.exists_base hν
  rowFinite_of_base hx hb hG x

/-- the conditional mean is real analytic -/
theorem analyticOnNhd_condMean (ε : Coeff) {q ν : PTwo V} (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    AnalyticOnNhd ℝ (condMean ε q ν) univ :=
  let ⟨_, _, h⟩ := exists_isDualPair ε q ν
  let ⟨_, hb, _, hx, hG⟩ := h.exists_base hν
  h.analyticOnNhd_condMean hx hb hG

end SGF
