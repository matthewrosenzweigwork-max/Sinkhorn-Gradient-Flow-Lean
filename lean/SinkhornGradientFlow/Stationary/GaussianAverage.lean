module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import SinkhornGradientFlow.DefsB.Rest2
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Averages over `x + √τ Z`, uniformly down to `τ = 0`

The convolution with the heat kernel, written so that it includes the time zero. Used for the convergence of `u_τ`
as `τ ↓ 0` (manuscript, line 10893) and for Lemma A.1. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SGF

/-- `E φ(x + √τ Z)` -/
def gaussAvg (φ : ℝ → ℝ) (τ x : ℝ) : ℝ := ∫ z, φ (x + √τ * z) ∂gaussianReal 0 1

/-- growth below the Gaussian of variance one -/
def HeatGrowth (κ : ℝ) (φ : ℝ → ℝ) : Prop := Continuous φ ∧ ∃ K, ∀ y, |φ y| ≤ K * Real.exp (κ * y ^ 2 / 2)

theorem gaussAvg_zero (φ : ℝ → ℝ) (x : ℝ) : gaussAvg φ 0 x = φ x := by simp [gaussAvg]

theorem integrable_exp_sq_gaussianReal {κ : ℝ} (hκ : κ < 1) :
    Integrable (fun z => Real.exp (κ * z ^ 2 / 2)) (gaussianReal 0 1) := by
  have hv : gaussianReal 0 1 = volume.withDensity fun y => ((gaussianPDFReal 0 1 y).toNNReal : ENNReal) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
  have hm : Measurable fun y => (gaussianPDFReal 0 1 y).toNNReal := (measurable_gaussianPDFReal 0 1).real_toNNReal
  rw [hv, integrable_withDensity_iff_integrable_smul hm]
  refine ((integrable_exp_neg_mul_sq (b := (1 - κ) / 2) (by linarith)).const_mul (√(2 * Real.pi))⁻¹).congr
    (ae_of_all _ fun y => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

namespace HeatGrowth
variable {κ : ℝ} {φ : ℝ → ℝ}

/-- a bound that is uniform for bounded `x` and `τ ≤ 1` -/
theorem uniform (h : HeatGrowth κ φ) (h0 : 0 < κ) (h1 : κ < 1) (R : ℝ) : ∃ K' : ℝ, ∀ τ ≤ (1 : ℝ), ∀ x, |x| ≤ R →
    ∀ z, |φ (x + √τ * z)| ≤ K' * Real.exp ((1 + κ) / 2 * z ^ 2 / 2) := by
  obtain ⟨hc, K, hK⟩ := h
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    simpa using this
  set η := (1 - κ) / (2 * κ) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  refine ⟨K * Real.exp (κ * (1 + 1 / η) * R ^ 2 / 2), fun τ hτ x hx z => (hK _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have hs : √τ ^ 2 ≤ 1 := by
    rcases le_total τ 0 with h | h
    · rw [Real.sqrt_eq_zero_of_nonpos h]; norm_num
    · rw [Real.sq_sqrt h]; exact hτ
  have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [neg_abs_le x]) ((le_abs_self x).trans hx)
  have h2 : (x + √τ * z) ^ 2 ≤ (1 + η) * z ^ 2 + (1 + 1 / η) * R ^ 2 := by
    have h3 : (x + √τ * z) ^ 2 ≤ (1 + 1 / η) * x ^ 2 + (1 + η) * (√τ * z) ^ 2 := by
      have : (1 + 1 / η) * x ^ 2 + (1 + η) * (√τ * z) ^ 2 - (x + √τ * z) ^ 2 = (x - η * (√τ * z)) ^ 2 / η := by
        field_simp; ring
      have : 0 ≤ (x - η * (√τ * z)) ^ 2 / η := by positivity
      linarith
    have h4 : (√τ * z) ^ 2 ≤ z ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg z) hs
    have h5 : (1 + 1 / η) * x ^ 2 ≤ (1 + 1 / η) * R ^ 2 := by gcongr
    nlinarith
  have h6 : κ * (1 + η) = (1 + κ) / 2 := by rw [hη]; field_simp; ring
  calc κ * (x + √τ * z) ^ 2 / 2 ≤ κ * ((1 + η) * z ^ 2 + (1 + 1 / η) * R ^ 2) / 2 := by gcongr
    _ = κ * (1 + 1 / η) * R ^ 2 / 2 + κ * (1 + η) * z ^ 2 / 2 := by ring
    _ = _ := by rw [h6]

theorem integrable_avg (h : HeatGrowth κ φ) (h0 : 0 < κ) (h1 : κ < 1) {τ : ℝ} (hτ : τ ≤ 1) (x : ℝ) :
    Integrable (fun z => φ (x + √τ * z)) (gaussianReal 0 1) := by
  obtain ⟨K', hK'⟩ := h.uniform h0 h1 |x|
  have hc := h.1
  exact ((integrable_exp_sq_gaussianReal (κ := (1 + κ) / 2) (by linarith)).const_mul K').mono'
    (by fun_prop) (ae_of_all _ fun z => hK' τ hτ x le_rfl z)

/-- joint continuity up to time zero -/
theorem continuousOn_avg (h : HeatGrowth κ φ) (h0 : 0 < κ) (h1 : κ < 1) :
    ContinuousOn (Function.uncurry (gaussAvg φ)) (Icc 0 1 ×ˢ univ) := by
  rintro ⟨τ, x⟩ -
  obtain ⟨K', hK'⟩ := h.uniform h0 h1 (|x| + 1)
  have hc := h.1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => K' * Real.exp ((1 + κ) / 2 * z ^ 2 / 2)) (Eventually.of_forall fun p => by fun_prop) ?_
    ((integrable_exp_sq_gaussianReal (κ := (1 + κ) / 2) (by linarith)).const_mul K') (ae_of_all _ fun z => ?_)
  · have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ univ] (τ, x), |p.2| ≤ |x| + 1 := by
      refine nhdsWithin_le_nhds ?_
      have : Tendsto (fun p : ℝ × ℝ => |p.2|) (𝓝 (τ, x)) (𝓝 |x|) := (continuous_snd.abs).tendsto _
      exact (this.eventually (gt_mem_nhds (lt_add_one |x|))).mono fun p hp => le_of_lt hp
    filter_upwards [h2, self_mem_nhdsWithin] with p hp hp'
    exact ae_of_all _ fun z => hK' p.1 hp'.1.2 p.2 hp z
  · have : Continuous fun p : ℝ × ℝ => φ (p.2 + √p.1 * z) := by fun_prop
    exact (this.tendsto (τ, x)).mono_left nhdsWithin_le_nhds

/-- differentiation under the integral sign -/
theorem hasDerivAt_avg {φ' : ℝ → ℝ} (h : HeatGrowth κ φ) (h' : HeatGrowth κ φ') (hd : ∀ y, HasDerivAt φ (φ' y) y)
    (h0 : 0 < κ) (h1 : κ < 1) {τ : ℝ} (hτ : τ ≤ 1) (x : ℝ) : HasDerivAt (gaussAvg φ τ) (gaussAvg φ' τ x) x := by
  obtain ⟨K', hK'⟩ := h'.uniform h0 h1 (|x| + 1)
  have hc := h.1
  have hc' := h'.1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun x z => φ (x + √τ * z)) (F' := fun x z => φ' (x + √τ * z)) (s := Metric.ball x 1)
    (bound := fun z => K' * Real.exp ((1 + κ) / 2 * z ^ 2 / 2)) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun p => by fun_prop) (h.integrable_avg h0 h1 hτ x) (by fun_prop)
    (ae_of_all _ fun z w hw => ?_) ((integrable_exp_sq_gaussianReal (κ := (1 + κ) / 2) (by linarith)).const_mul K')
    (ae_of_all _ fun z w _ => ?_)).2
  · refine hK' τ hτ w ?_ z
    have := abs_add_le (w - x) x
    rw [sub_add_cancel] at this
    rw [Metric.mem_ball, Real.dist_eq] at hw
    linarith
  · exact ((hd (w + √τ * z)).comp w ((hasDerivAt_id w).add_const (√τ * z))).congr_deriv (mul_one _)

theorem continuous_avg (h : HeatGrowth κ φ) (h0 : 0 < κ) (h1 : κ < 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Continuous (gaussAvg φ τ) := by
  have := (h.continuousOn_avg h0 h1).comp_continuous (f := fun x => (τ, x)) (by fun_prop) fun x => ⟨hτ, mem_univ _⟩
  exact this

theorem avg_pos (h : HeatGrowth κ φ) (h0 : 0 < κ) (h1 : κ < 1) (hφ : ∀ y, 0 < φ y) {τ : ℝ} (hτ : τ ≤ 1) (x : ℝ) :
    0 < gaussAvg φ τ x := by
  rw [gaussAvg, integral_pos_iff_support_of_nonneg (fun z => (hφ _).le) (h.integrable_avg h0 h1 hτ x)]
  have : Function.support (fun z => φ (x + √τ * z)) = univ := eq_univ_of_forall fun z => (hφ _).ne'
  rw [this]
  simp

end HeatGrowth

/-- the average as a convolution -/
theorem gaussAvg_eq_integral (φ : ℝ → ℝ) (hφ : Continuous φ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    gaussAvg φ τ x = ∫ r, heatKernel τ (x - r) * φ r := by
  have h1 : (gaussianReal 0 1).map (fun z => x + √τ * z) = gaussianReal x ⟨τ, hτ.le⟩ := by
    have h2 : (fun z => x + √τ * z) = (fun y => x + y) ∘ fun z => √τ * z := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]; exact Real.sq_sqrt hτ.le
  have hv : (⟨τ, hτ.le⟩ : ℝ≥0) ≠ 0 := fun h => hτ.ne' (congrArg NNReal.toReal h)
  rw [gaussAvg, ← integral_map (φ := fun z => x + √τ * z) (f := φ) (by fun_prop) hφ.aestronglyMeasurable, h1,
    integral_gaussianReal_eq_integral_smul hv]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [gaussianPDFReal, heatKernel, smul_eq_mul, NNReal.coe_mk]
  congr 4
  ring

end SGF
