module
public import SinkhornGradientFlow.Stationary.PotentialBounds
public import SinkhornGradientFlow.Comparison.MeshLimit
import TauCeti.Analysis.Calculus.MetricVariation
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # `𝒱` is an admissible potential, and the bridge kernel is continuous

The bounds of Lemma A.1 give the hypotheses (sc:D) of Lemma A.2 for `D = 𝒱`; used in (sc:kernel) and in the proof of
Lemma A.3 of the manuscript. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set unitInterval
open scoped ENNReal NNReal
noncomputable section
namespace SGF

theorem lintegral_rpow_three_quarters {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ τ in Icc (0 : ℝ) 1, ENNReal.ofReal (K * τ ^ (-(3 / 4) : ℝ)) = ENNReal.ofReal (4 * K) := by
  have hi : IntervalIntegrable (fun τ : ℝ => K * τ ^ (-(3 / 4) : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K
  rw [← restrict_Ioc_eq_restrict_Icc, ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun τ hτ => mul_nonneg hK (Real.rpow_nonneg hτ.1.le _))),
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num))]
  congr 1
  rw [Real.one_rpow, Real.zero_rpow (by norm_num)]; norm_num; ring

/-- the variation is at most the integral of the derivative -/
theorem eVariationOn_le_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L A : ℝ} (hL : 0 < L) (hA : ∫ x in (-L)..L, |deriv f x| ≤ A) :
    eVariationOn f (Icc (-L) L) ≤ ENNReal.ofReal A := by
  have hc : Continuous fun x => |deriv f x| := (hf.continuous_deriv le_rfl).abs
  have hle : -L ≤ L := by linarith
  rw [eVariationOn_eq_lintegral_enorm_derivWithin hf.contDiffOn]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hA)
  rw [intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (.of_forall fun _ => abs_nonneg _), restrict_Ioc_eq_restrict_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [((hf.differentiable one_ne_zero) x).derivWithin ((uniqueDiffOn_Icc (by linarith)) x hx), Real.enorm_eq_ofReal_abs]

/-- `𝒱` satisfies (sc:D), with a constant that depends only on the constants of the weight -/
theorem IsHeatWeight.exists_isBridgePotential {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ W : ℝ → ℝ, IsHeatWeight W m C → IsBridgePotential K (weightV W) := by
  obtain ⟨K₂, h₂, H₂⟩ := IsHeatWeight.exists_le_weightV hm hC
  obtain ⟨K₃, h₃, H₃⟩ := IsHeatWeight.exists_integral_abs_deriv_le hm hC
  have h₄ : 0 ≤ 1 / m := by positivity
  refine ⟨1 + K₂ + 4 * K₃ + 1 / m, by positivity, fun W w => ⟨w.continuousOn_weightV, fun τ hτ x => ?_, fun τ hτ x => ?_, fun τ hτ x => ?_, fun L hL => ?_⟩⟩
  · exact (w.weightV_le hτ x).trans (by linarith)
  · refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (by positivity))) (H₂ _ w τ hτ x)
    linarith
  · refine le_trans (neg_le_neg (div_le_div_of_nonneg_right ?_ hτ.1.le)) (w.neg_inv_le_weightV hτ x)
    linarith
  · have hL0 : 0 < L := by linarith
    have h0 : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), eVariationOn (weightV W τ) (Icc (-L) L) ≤
        ENNReal.ofReal (K₃ * L * τ ^ (-(3 / 4) : ℝ)) := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun τ hτ =>
        eVariationOn_le_of_contDiff (w.contDiff_weightV hτ) hL0 (H₃ W w τ hτ L hL))
    refine (lintegral_mono_ae h0).trans ?_
    rw [lintegral_rpow_three_quarters (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg h₂ hL0.le, mul_nonneg h₄ hL0.le]

section
variable {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D)
include hD

theorem IsBridgePotential.continuous_integrand : Continuous fun q : ((ℝ × ℝ) × C(I, ℝ)) × I =>
    D q.2 ((1 - (q.2 : ℝ)) * q.1.1.2 + q.2 * q.1.1.1 + q.1.2 q.2) := by
  have h1 : Continuous fun q : ((ℝ × ℝ) × C(I, ℝ)) × I =>
      ((q.2 : ℝ), (1 - (q.2 : ℝ)) * q.1.1.2 + q.2 * q.1.1.1 + q.1.2 q.2) := by fun_prop
  exact hD.continuousOn.comp_continuous h1 fun q => ⟨q.2.2, mem_univ _⟩

theorem IsBridgePotential.continuous_action (w : C(I, ℝ)) : Continuous fun p : ℝ × ℝ =>
    ∫ τ : I, D τ ((1 - (τ : ℝ)) * p.2 + τ * p.1 + w τ) := by
  have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (τ : I) => D τ ((1 - (τ : ℝ)) * p.2 + τ * p.1 + w τ)) :=
    hD.continuous_integrand.comp (f := fun q : (ℝ × ℝ) × I => ((q.1, w), q.2)) (by fun_prop)
  exact (continuous_parametric_integral_of_continuous (μ := (volume : Measure I)) (s := univ) h1 isCompact_univ).congr fun p => by simp

theorem IsBridgePotential.measurable_action (p : ℝ × ℝ) : StronglyMeasurable fun w : C(I, ℝ) =>
    ∫ τ : I, D τ ((1 - (τ : ℝ)) * p.2 + τ * p.1 + w τ) := by
  have h1 : Continuous fun q : C(I, ℝ) × I => D q.2 ((1 - (q.2 : ℝ)) * p.2 + q.2 * p.1 + q.1 q.2) :=
    hD.continuous_integrand.comp (f := fun q : C(I, ℝ) × I => ((p, q.1), q.2)) (by fun_prop)
  exact h1.stronglyMeasurable.integral_prod_right'

theorem IsBridgePotential.action_le (p : (ℝ × ℝ) × C(I, ℝ)) :
    ∫ τ : I, D τ ((1 - (τ : ℝ)) * p.1.2 + τ * p.1.1 + p.2 τ) ≤ C := by
  have h1 : Continuous fun τ : I => D τ ((1 - (τ : ℝ)) * p.1.2 + τ * p.1.1 + p.2 τ) := by
    have h1 : Continuous fun τ : I => ((τ : ℝ), (1 - (τ : ℝ)) * p.1.2 + τ * p.1.1 + p.2 τ) := by fun_prop
    exact hD.continuousOn.comp_continuous h1 fun τ => ⟨τ.2, mem_univ _⟩
  refine (integral_mono (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const C)
    fun τ => hD.le τ τ.2 _).trans ?_
  simp

/-- the bridge kernel is continuous in both variables -/
theorem IsBridgePotential.continuous_bridgeKernel : Continuous fun p : ℝ × ℝ => bridgeKernel D p.1 p.2 := by
  refine Continuous.mul (by unfold heatKernel; fun_prop) ?_
  refine continuous_of_dominated (bound := fun _ => Real.exp C) (fun p => ?_) (fun p => .of_forall fun w => ?_) (integrable_const _)
    (.of_forall fun w => ?_)
  · exact (Real.continuous_exp.comp_stronglyMeasurable (hD.measurable_action p)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (hD.action_le (p, w))
  · exact Real.continuous_exp.comp (hD.continuous_action w)

end

end SGF
