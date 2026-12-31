module
public import SinkhornGradientFlow.Cooling.BlockPlan
public import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The entropic cost and the quadratic cost (l. 2322–2348 and 10575–10629) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `L₀(e) = C (1 + log(1 + 1/e))`, l. 2328 and 10579 -/
def logCost (C e : ℝ) : ℝ := C * (1 + Real.log (1 + 1 / e))
/-- `F(e) = ∫₀ᵉ L₀(v) dv`, l. 2331 and 10609 -/
def costIntegral (C e : ℝ) : ℝ := ∫ v in (0 : ℝ)..e, logCost C v
/-- the corrected energy `𝓔(t) = S_{ε(t)}(q_t,p) + F(ε(t))`, l. 2343 and 10633 -/
def corrected (C : ℝ) (e : ℝ → Coeff) (p : PTwo V) (q : ℝ → PTwo V) (t : ℝ) : ℝ := sinkhornDiv (e t) (q t) p + costIntegral C (e t).1

/-- the entropy of the optimal plan -/
def planEntropy (e : Coeff) (q p : PTwo V) : ℝ := (InformationTheory.klDiv (optimalPlan e q p) (q.meas.prod p.meas)).toReal

theorem planEntropy_nonneg (e : Coeff) (q p : PTwo V) : 0 ≤ planEntropy e q p := ENNReal.toReal_nonneg

/-- testing with a plan of finite entropy -/
theorem entropicCost_le (e : Coeff) (q p : PTwo V) {π : Measure (V × V)} (hπ : IsCoupling π q.meas p.meas)
    (hk : InformationTheory.klDiv π (q.meas.prod p.meas) ≠ ⊤) :
    entropicCost e q p ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π + e.1 * (InformationTheory.klDiv π (q.meas.prod p.meas)).toReal := by
  have h := (entropicCost_isLeast e q p).2.2 π hπ
  have he := e.2
  have h0 : 0 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π := integral_nonneg fun z => by positivity
  rw [lintegral_halfSqCost_eq hπ, ← ENNReal.ofReal_toReal hk, show (Coeff.nn e : ℝ≥0∞) = ENNReal.ofReal e.1 from ?_,
    ← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_add h0 (by positivity)] at h
  · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  · rw [ENNReal.ofReal]; congr 1; ext; simp [he.le]

theorem entropicCost_eq (e : Coeff) (q p : PTwo V) :
    entropicCost e q p = ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂(optimalPlan e q p) + e.1 * planEntropy e q p := by
  have he := e.2
  have hk := klDiv_optimalPlan_ne_top e q p
  have h0 : 0 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂(optimalPlan e q p) := integral_nonneg fun z => by positivity
  refine le_antisymm (entropicCost_le e q p (isCoupling_optimalPlan e q p) hk) ?_
  have h := (entropicCost_isLeast e q p).1
  rw [lintegral_halfSqCost_eq (isCoupling_optimalPlan e q p), ← ENNReal.ofReal_toReal hk, show (Coeff.nn e : ℝ≥0∞) = ENNReal.ofReal e.1 from ?_,
    ← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_add h0 (by positivity)] at h
  · exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).1 h.ge
  · rw [ENNReal.ofReal]; congr 1; ext; simp [he.le]

theorem half_dist_sq_le {q p : PTwo V} {π : Measure (V × V)} (hπ : IsCoupling π q.meas p.meas) : dist q p ^ 2 / 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂π := by
  have h := (dist_sq_isLeast q p).2 π hπ
  have h2 : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun z => by positivity)]
    · exact lintegral_congr fun z => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    · exact ((integrable_sq_sub_of_isCoupling hπ).const_mul 2).congr (ae_of_all _ fun z => by ring)
  rw [integral_div]
  have h3 : dist q p ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => by positivity)).1 (h.trans_eq h2)
  linarith

/-- the lower half of (sh:envelope) -/
theorem mul_planEntropy_le (e : Coeff) (q p : PTwo V) : e.1 * planEntropy e q p ≤ entropicCost e q p - dist q p ^ 2 / 2 := by
  rw [entropicCost_eq]; linarith [half_dist_sq_le (isCoupling_optimalPlan e q p)]

theorem half_dist_sq_le_entropicCost (e : Coeff) (q p : PTwo V) : dist q p ^ 2 / 2 ≤ entropicCost e q p := by
  have h := mul_planEntropy_le e q p
  have := mul_nonneg e.2.le (planEntropy_nonneg e q p)
  linarith

/-- the cost at a larger coefficient, tested with the plan of the smaller one -/
theorem entropicCost_sub_le (a b : Coeff) (q p : PTwo V) : entropicCost b q p - entropicCost a q p ≤ (b.1 - a.1) * planEntropy a q p := by
  have h1 := entropicCost_le b q p (isCoupling_optimalPlan a q p) (klDiv_optimalPlan_ne_top a q p)
  have h2 := entropicCost_eq a q p
  rw [planEntropy] at *
  linarith

theorem entropicCost_mono {a b : Coeff} (h : a.1 ≤ b.1) (q p : PTwo V) : entropicCost a q p ≤ entropicCost b q p := by
  have h1 := entropicCost_sub_le b a q p
  have := mul_nonneg (sub_nonneg.2 h) (planEntropy_nonneg b q p)
  linarith

theorem log_one_add_one_div_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ Real.log (1 + 1 / e) := Real.log_nonneg (by linarith [one_div_nonneg.2 he])

/-- **l. 2322–2331 and 10575–10607, (sh:envelope)**: the entropic cost exceeds the quadratic cost by at most `e L₀(e)`, for all laws with second moments at most `M` and all
coefficients at most `E₀` -/
theorem cost_envelope (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (M E₀ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ q p : PTwo V, ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ M → ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M → ∀ e : Coeff, e.1 ≤ E₀ →
      let K := InformationTheory.klDiv (optimalPlan e q p) (q.meas.prod p.meas)
      K ≠ ⊤ ∧ e.1 * K.toReal ≤ entropicCost e q p - dist q p ^ 2 / 2 ∧ entropicCost e q p - dist q p ^ 2 / 2 ≤ e.1 * logCost C e.1 := by
  set d := Module.finrank ℝ V
  refine ⟨√(d * |M|) + d * (4 + |M|) + 1, by positivity, fun C hC q p hq hp e _ => ⟨klDiv_optimalPlan_ne_top e q p, mul_planEntropy_le e q p, ?_⟩⟩
  have he := e.2
  obtain ⟨π, h1, h2, h3, -, h4, h5⟩ := exists_block_plan (stdOrthonormalBasis ℝ V) (p := p) (hq.trans (le_abs_self M)) he
  have h6 := entropicCost_le e q p h1 h3
  have h7 := mul_le_mul_of_nonneg_left (h4.trans h5) he.le
  have h8 : √(d * ∫ y, ‖y‖ ^ 2 ∂p.meas) ≤ √(d * |M|) := Real.sqrt_le_sqrt (by gcongr; exact hp.trans (le_abs_self M))
  have h9 := mul_le_mul_of_nonneg_left h8 he.le
  have hl := log_one_add_one_div_nonneg he.le
  have h10 : √(d * |M|) + d * (4 + |M|) * (1 + Real.log (1 + 1 / e.1)) ≤ logCost C e.1 := by
    rw [logCost]
    have := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ 1 + Real.log (1 + 1 / e.1))
    have h11 := mul_nonneg (Real.sqrt_nonneg (d * |M|)) hl
    nlinarith
  have h12 := mul_le_mul_of_nonneg_left h10 he.le
  linarith

end SGF.CoolText
