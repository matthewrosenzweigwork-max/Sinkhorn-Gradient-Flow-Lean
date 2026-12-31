module
public import SinkhornGradientFlow.RankEstimate.RowMoments
public import SinkhornGradientFlow.Plans.GaussianKernel
import SinkhornGradientFlow.Plans.SelfPlan
import SinkhornGradientFlow.Plans.SelfFactor
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Plans.RowLaw

/-! # The self factor on the line

Manuscript, Appendix B, lines 12099–12107 and 12175–12183 ((sc:physical)): `q = g_b b`, `g_b ≤ 1`, `b(I)² ≤ e^{1/2} q(I)` on intervals
of length one, and the formulas for the self displacement `B` and the bound for `S'` by integrals against `b`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- the Gaussian weight `e^{-(x-z)²/2}` -/
@[expose] def wt (x z : ℝ) : ℝ := Real.exp (-(x - z) ^ 2 / 2)

/-- the self factor `b` of the law `q` -/
@[expose] def rowFactor (q : PTwo ℝ) : Measure ℝ := selfFactor unitCoeff q (exists_isDualPair_self unitCoeff q).choose

/-- `g_b(x) = ∫ e^{-(x-z)²/2} b(dz)` -/
@[expose] def factorSum (q : PTwo ℝ) (x : ℝ) : ℝ := ∫ z, wt x z ∂rowFactor q

/-- the self displacement `B(x) = x - S(x)` -/
@[expose] def selfDisp (q : PTwo ℝ) (x : ℝ) : ℝ := x - condMean unitCoeff q q x

theorem wt_pos (x z : ℝ) : 0 < wt x z := Real.exp_pos _
theorem measurable_wt : Measurable fun w : ℝ × ℝ => wt w.1 w.2 := by unfold wt; fun_prop
theorem measurable_wt_right (x : ℝ) : Measurable (wt x) := by unfold wt; fun_prop
theorem continuous_wt_right (x : ℝ) : Continuous (wt x) := by unfold wt; fun_prop

theorem gaussK_unit (x z : ℝ) : gaussK unitCoeff x z = ENNReal.ofReal (wt x z) := by
  simp [gaussK, unitCoeff, wt]

variable (q : PTwo ℝ)

theorem factor_spec : ∃ f, IsDualPair unitCoeff q q f f ∧ rowFactor q = selfFactor unitCoeff q f :=
  ⟨_, (exists_isDualPair_self unitCoeff q).choose_spec, rfl⟩

instance : SigmaFinite (rowFactor q) := by unfold rowFactor; infer_instance

theorem lintegral_wt_le (x : ℝ) : ∫⁻ z, ENNReal.ofReal (wt x z) ∂rowFactor q ≤ 1 := by
  obtain ⟨f, h, e⟩ := factor_spec q
  have := h.lintegral_gaussK_le_one x
  rw [← e] at this
  simpa only [gaussK_unit] using this

theorem integrable_wt (x : ℝ) : Integrable (wt x) (rowFactor q) :=
  ⟨(measurable_wt_right x).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => (wt_pos x z).le)]
    exact (lintegral_wt_le q x).trans_lt ENNReal.one_lt_top⟩

theorem ofReal_factorSum (x : ℝ) : ENNReal.ofReal (factorSum q x) = ∫⁻ z, ENNReal.ofReal (wt x z) ∂rowFactor q :=
  ofReal_integral_eq_lintegral_ofReal (integrable_wt q x) (ae_of_all _ fun z => (wt_pos x z).le)

theorem factorSum_le_one (x : ℝ) : factorSum q x ≤ 1 := by
  have := lintegral_wt_le q x
  rwa [← ofReal_factorSum, ENNReal.ofReal_le_one] at this

theorem factorSum_nonneg (x : ℝ) : 0 ≤ factorSum q x := integral_nonneg fun z => (wt_pos x z).le

theorem measurable_factorSum : Measurable (factorSum q) := by
  have : Measurable fun x => ∫⁻ z, ENNReal.ofReal (wt x z) ∂rowFactor q := measurable_wt.ennreal_ofReal.lintegral_prod_right'
  have e : factorSum q = fun x => (∫⁻ z, ENNReal.ofReal (wt x z) ∂rowFactor q).toReal := funext fun x => by
    rw [← ofReal_factorSum, ENNReal.toReal_ofReal (factorSum_nonneg q x)]
  rw [e]; exact this.ennreal_toReal

/-- the row of the self plan is `g_b(x)⁻¹ e^{-(x-z)²/2} b(dz)`, and `q = g_b b` -/
theorem row_self {f : ℝ → ℝ} (h : IsDualPair unitCoeff q q f f) (e : rowFactor q = selfFactor unitCoeff q f) (x : ℝ) :
    0 < factorSum q x ∧ rowLaw unitCoeff q f x = (rowFactor q).withDensity fun z => ENNReal.ofReal (wt x z / factorSum q x) := by
  obtain ⟨Z, hZ, hr⟩ := h.rowLaw_line (Or.inr rfl) x
  have hf := h.measurable_left
  have key : rowLaw unitCoeff q f x = (rowFactor q).withDensity fun z => ENNReal.ofReal (wt x z / (Z * Real.exp (-x ^ 2 / 2))) := by
    rw [hr, e, selfFactor, ← withDensity_mul _ (by fun_prop) (by have := measurable_wt_right x; fun_prop)]
    congr 1; ext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    simp only [unitCoeff, div_one, Real.norm_eq_abs, sq_abs, wt]
    rw [mul_div_assoc', ← Real.exp_add, div_mul_eq_div_div_swap, ← Real.exp_sub]
    congr 2; ring
  have h1 : factorSum q x = Z * Real.exp (-x ^ 2 / 2) := by
    have hp : rowLaw unitCoeff q f x univ = 1 := by
      have := h.isProbabilityMeasure_rowLaw (Or.inr rfl) x
      exact measure_univ
    rw [key, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hp
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (wt_pos x _).le] at hp
    rw [lintegral_mul_const _ (by have := measurable_wt_right x; fun_prop), ← ofReal_factorSum, ← ENNReal.ofReal_mul (factorSum_nonneg q x),
      ENNReal.ofReal_eq_one, ← div_eq_mul_inv, div_eq_one_iff_eq (by positivity)] at hp
    exact hp
  exact ⟨h1 ▸ by positivity, by rw [h1]; exact key⟩

theorem factorSum_pos (x : ℝ) : 0 < factorSum q x := by
  obtain ⟨f, h, e⟩ := factor_spec q
  exact (row_self q h e x).1

/-- `q = g_b b` -/
theorem eq_withDensity_factor : q.meas = (rowFactor q).withDensity fun z => ENNReal.ofReal (factorSum q z) := by
  obtain ⟨f, h, e⟩ := factor_spec q
  have h1 := h.eq_withDensity_factor
  rw [← e] at h1
  simpa only [ofReal_factorSum, gaussK_unit] using h1

/-- integrals against the row of the self plan -/
theorem integral_self_row {f : ℝ → ℝ} (h : IsDualPair unitCoeff q q f f) (e : rowFactor q = selfFactor unitCoeff q f) (x : ℝ) (φ : ℝ → ℝ) :
    (Integrable φ (rowLaw unitCoeff q f x) ↔ Integrable (fun z => φ z * wt x z) (rowFactor q)) ∧
    ∫ z, φ z ∂rowLaw unitCoeff q f x = (∫ z, φ z * wt x z ∂rowFactor q) / factorSum q x := by
  obtain ⟨h0, hr⟩ := row_self q h e x
  have hm : Measurable fun z => ENNReal.ofReal (wt x z / factorSum q x) := ((measurable_wt_right x).div_const _).ennreal_ofReal
  have e1 (z : ℝ) : (ENNReal.ofReal (wt x z / factorSum q x)).toReal • φ z = φ z * wt x z * (factorSum q x)⁻¹ := by
    rw [ENNReal.toReal_ofReal (div_nonneg (wt_pos x z).le h0.le), smul_eq_mul]; ring
  rw [hr]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    simp_rw [e1]
    exact integrable_mul_const_iff (IsUnit.mk0 _ (inv_ne_zero h0.ne')) _
  · rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    simp_rw [e1]
    rw [integral_mul_const, div_eq_mul_inv]

theorem integrable_pow_wt (n : ℕ) (x : ℝ) : Integrable (fun z => z ^ n * wt x z) (rowFactor q) := by
  obtain ⟨f, h, e⟩ := factor_spec q
  obtain ⟨M, -, -, hi⟩ := h.exists_moments (Or.inr rfl)
  exact (integral_self_row q h e x _).1.1 (hi n x).1

/-- the formula for `B` in (sc:physical) -/
theorem selfDisp_eq (x : ℝ) : Integrable (fun z => (x - z) * wt x z) (rowFactor q) ∧
    selfDisp q x = (∫ z, (x - z) * wt x z ∂rowFactor q) / factorSum q x := by
  obtain ⟨f, h, e⟩ := factor_spec q
  have h0 := factorSum_pos q x
  have i1 : Integrable (fun z => z * wt x z) (rowFactor q) := by simpa using integrable_pow_wt q 1 x
  have i0 : Integrable (fun z => x * wt x z) (rowFactor q) := (integrable_wt q x).const_mul x
  have e1 : (fun z => (x - z) * wt x z) = fun z => x * wt x z - z * wt x z := funext fun z => sub_mul _ _ _
  refine ⟨e1 ▸ i0.sub i1, ?_⟩
  rw [selfDisp, h.condMean_eq, (integral_self_row q h e x _).2, e1, integral_sub i0 i1, integral_const_mul, ← factorSum, sub_div,
    mul_div_cancel_right₀ _ h0.ne']

/-- the derivative of the self mean is the conditional variance; it is at most the conditional second moment about `x` -/
theorem deriv_self_le (x : ℝ) : Integrable (fun z => (x - z) ^ 2 * wt x z) (rowFactor q) ∧
    ∃ D, HasDerivAt (condMean unitCoeff q q) D x ∧ 0 ≤ D ∧ D ≤ (∫ z, (x - z) ^ 2 * wt x z ∂rowFactor q) / factorSum q x := by
  obtain ⟨f, h, e⟩ := factor_spec q
  have i2 : Integrable (fun z => (x - z) ^ 2 * wt x z) (rowFactor q) := by
    have e1 : (fun z => (x - z) ^ 2 * wt x z) = fun z => x ^ 2 * wt x z - 2 * x * (z ^ 1 * wt x z) + z ^ 2 * wt x z := funext fun z => by ring
    rw [e1]
    exact (((integrable_wt q x).const_mul _).sub ((integrable_pow_wt q 1 x).const_mul _)).add (integrable_pow_wt q 2 x)
  obtain ⟨h1, h2, -⟩ := h.hasDerivAt_row (Or.inr rfl) x
  have := h.isProbabilityMeasure_rowLaw (Or.inr rfl) x
  refine ⟨i2, _, h2, variance_nonneg _ _, ?_⟩
  rw [← (integral_self_row q h e x _).2]
  have h3 := variance_le_expectation_sq (μ := rowLaw unitCoeff q f x) (X := fun z => x - z) (by fun_prop)
  have h4 : variance (fun z => x - z) (rowLaw unitCoeff q f x) = variance id (rowLaw unitCoeff q f x) := variance_const_sub (X := id) h1.aestronglyMeasurable x
  rw [h4] at h3
  simpa using h3

end SGF
