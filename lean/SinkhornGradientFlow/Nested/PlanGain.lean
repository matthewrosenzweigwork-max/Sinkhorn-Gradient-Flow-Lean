module
public import SinkhornGradientFlow.Linear.ZeroMeans
import SinkhornGradientFlow.Linear.LogMoment
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-! # The upper bound for the gain under displacements of the marginals

Manuscript, l. 5288–5321: the functional `𝒥_δ`, the entropy variational inequality and its second-order expansion, and the minimization over `a(X) + b(Y)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory Asymptotics SGF.Lin
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `D = (H(X)·Y + X·J(Y))/ε`, l. 5290 -/
@[expose] def planSlope (ε : Coeff) (H J : V → V) (z : V × V) : ℝ := (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) / ε.1

/-- `𝒥_δ(π') = ∫ (δD + δ²E) dπ' - KL(π'|π)` with `E = H(X)·J(Y)/ε`, l. 5288 -/
@[expose] def planGain (ε : Coeff) (p : PTwo V) (H J : V → V) (δ : ℝ) (ϖ : Measure (V × V)) : ℝ :=
  (∫ z, (δ * planSlope ε H J z + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1)) ∂ϖ) - (klDiv ϖ (optimalPlan ε p p)).toReal

namespace Lin
variable {m L : ℝ} {ε : Coeff} {p : PTwo V} {H J : V → V} {ϖ : Measure (V × V)} {a b : V → ℝ}

theorem planSlope_bound (ε : Coeff) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    Continuous (planSlope ε H J) ∧ Continuous (fun z : V × V => ⟪H z.1, J z.2⟫ / ε.1) ∧
    ∃ K, 0 ≤ K ∧ (∀ z : V × V, |planSlope ε H J z| ≤ K * (‖z.1‖ + ‖z.2‖)) ∧ ∀ z : V × V, |⟪H z.1, J z.2⟫ / ε.1| ≤ K := by
  have cH := hH.continuous
  have cJ := hJ.continuous
  have hε := ε.2
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous cH
  obtain ⟨N, hN⟩ := hJc.exists_bound_of_continuous cJ
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  refine ⟨by unfold planSlope; fun_prop, by fun_prop, (M + N + M * N) / ε.1, by positivity, fun z => ?_, fun z => ?_⟩
  · rw [planSlope, abs_div, abs_of_pos hε, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hε.le
    have h1 : |⟪H z.1, z.2⟫| ≤ M * ‖z.2‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    have h2 : |⟪z.1, J z.2⟫| ≤ ‖z.1‖ * N := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _))
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith [mul_nonneg M0 N0, norm_nonneg z.1, norm_nonneg z.2, mul_nonneg M0 (norm_nonneg z.1), mul_nonneg N0 (norm_nonneg z.2),
      mul_nonneg (mul_nonneg M0 N0) (norm_nonneg z.1), mul_nonneg (mul_nonneg M0 N0) (norm_nonneg z.2)]
  · rw [abs_div, abs_of_pos hε]
    refine div_le_div_of_nonneg_right ?_ hε.le
    have h1 : |⟪H z.1, J z.2⟫| ≤ M * N := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hM _) (hN _) (norm_nonneg _) M0)
    linarith

/-- exponential moments under any coupling of `p` with itself -/
theorem integrable_exp_norms (hG : HasGaussianMoment p.meas) (hϖ : IsCoupling ϖ p.meas p.meas) (c : ℝ) :
    Integrable (fun z : V × V => Real.exp (c * (‖z.1‖ + ‖z.2‖))) ϖ := by
  have h1 : MeasurePreserving Prod.fst ϖ p.meas := ⟨measurable_fst, hϖ.fst_eq⟩
  have h2 : MeasurePreserving Prod.snd ϖ p.meas := ⟨measurable_snd, hϖ.snd_eq⟩
  have i : Integrable (fun z : V × V => Real.exp (c * ‖z.1‖) * Real.exp (c * ‖z.2‖)) ϖ :=
    ((memLp_exp_norm hG c).comp_measurePreserving h1).integrable_mul ((memLp_exp_norm hG c).comp_measurePreserving h2)
  refine i.congr (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← Real.exp_add, mul_add]

/-- functions of linear growth have exponential moments -/
theorem integrable_exp_of_growth (hG : HasGaussianMoment p.meas) (hϖ : IsCoupling ϖ p.meas p.meas) {F : V × V → ℝ} (hF : Measurable F) {K B : ℝ}
    (h : ∀ z, F z ≤ K * (‖z.1‖ + ‖z.2‖) + B) : Integrable (fun z => Real.exp (F z)) ϖ := by
  refine ((integrable_exp_norms hG hϖ K).const_mul (Real.exp B)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
  linarith [h z]

theorem memLp_of_growth (hG : HasGaussianMoment p.meas) (hϖ : IsCoupling ϖ p.meas p.meas) {F : V × V → ℝ} (hF : Measurable F) {K B : ℝ}
    (h : ∀ z, |F z| ≤ K * (‖z.1‖ + ‖z.2‖) + B) : MemLp F 2 ϖ := by
  refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ?_
  have i := integrable_exp_of_growth hG hϖ (F := fun z => 2 * |F z|) (by fun_prop) (K := 2 * K) (B := 2 * B) fun z => by linarith [h z]
  refine i.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have := Real.quadratic_le_exp_of_nonneg (x := 2 * |F z|) (by positivity)
  nlinarith [abs_nonneg (F z)]

end Lin
end SGF
