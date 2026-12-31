module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Strict.Labels
public import SinkhornGradientFlow.Strict.AnalyticApprox
import SinkhornGradientFlow.Dense.EntropyTarget
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Foundation.WassersteinDistance
import SinkhornGradientFlow.Strict.BoundedRatio
import TauCeti.Probability.Distributions.Chi.Gaussian

/-! # An initial law near a finite law with density comparable to the target

Manuscript, l. 7964–7982. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.OneTarget

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {n : ℕ}

/-- the smoothed finite law as a pushforward of the label and the noise -/
theorem conv_discrete (a : Weights n) (z : Fin n → V) (σ : ℝ) :
    (discrete a z).meas ∗ (stdGaussian V).map (σ • ·) = ((weightLaw a).prod (stdGaussian V)).map fun w => z w.1 + σ • w.2 := by
  have hz : Measurable z := measurable_of_finite z
  have h1 : (discrete a z).meas = (weightLaw a).map z := by rw [← lawOf_labelMap, lawOf_meas, Measure.map_congr (coeFn_labelMap a z)]
  have hs : Measurable fun x : V => σ • x := by fun_prop
  rw [h1, Measure.conv, Measure.map_prod_map _ _ hz hs, Measure.map_map (by fun_prop) (hz.prodMap hs)]
  rfl

/-- `W₂(s * N(0,σ²I), s)² ≤ dσ²`, with the coupling of the text -/
theorem lintegral_smoothing (a : Weights n) (z : Fin n → V) (σ : ℝ) :
    ∃ π : Measure (V × V), IsCoupling π ((discrete a z).meas ∗ (stdGaussian V).map (σ • ·)) (discrete a z).meas ∧
      ∫⁻ w, ‖w.1 - w.2‖ₑ ^ 2 ∂π = ENNReal.ofReal (Module.finrank ℝ V * σ ^ 2) := by
  have hz : Measurable z := measurable_of_finite z
  have h1 : (discrete a z).meas = (weightLaw a).map z := by rw [← lawOf_labelMap, lawOf_meas, Measure.map_congr (coeFn_labelMap a z)]
  have hT : Measurable fun w : Fin n × V => (z w.1 + σ • w.2, z w.1) := by fun_prop
  refine ⟨((weightLaw a).prod (stdGaussian V)).map fun w => (z w.1 + σ • w.2, z w.1), ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hT, conv_discrete]; rfl
  · rw [Measure.snd, Measure.map_map measurable_snd hT, h1, show Prod.snd ∘ (fun w : Fin n × V => (z w.1 + σ • w.2, z w.1)) = z ∘ Prod.fst from rfl,
      ← Measure.map_map hz measurable_fst, measurePreserving_fst.map_eq]
  · rw [lintegral_map (by fun_prop) hT]
    have h2 : ∀ w : Fin n × V, ‖z w.1 + σ • w.2 - z w.1‖ₑ ^ 2 = ENNReal.ofReal (σ ^ 2 * ‖w.2‖ ^ 2) := fun w => by
      rw [add_sub_cancel_left, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : MeasurePreserving (Prod.snd : Fin n × V → V) ((weightLaw a).prod (stdGaussian V)) (stdGaussian V) := measurePreserving_snd
    have i1 : Integrable (fun x : V => σ ^ 2 * ‖x‖ ^ 2) (stdGaussian V) := ((IsGaussian.memLp_two_id (μ := stdGaussian V)).integrable_norm_pow two_ne_zero).const_mul _
    simp only [h2]
    rw [h3.lintegral_comp (f := fun x : V => ENNReal.ofReal (σ ^ 2 * ‖x‖ ^ 2)) (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => by positivity),
      integral_const_mul, TauCeti.Probability.integral_norm_sq_stdGaussian, mul_comm]

/-- the square of the distance to a fixed law along a mixture -/
theorem dist_sq_mixture_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {q₀ p s : PTwo V} {μ : Measure V} {A : ℝ} (hA : 0 ≤ A)
    (hq : q₀.meas = ENNReal.ofReal (1 - δ) • μ + ENNReal.ofReal δ • p.meas) (hμ : ∃ π : Measure (V × V), IsCoupling π μ s.meas ∧ ∫⁻ w, ‖w.1 - w.2‖ₑ ^ 2 ∂π = ENNReal.ofReal A) :
    dist q₀ s ^ 2 ≤ (1 - δ) * A + δ * dist p s ^ 2 := by
  obtain ⟨π, hπ, h1⟩ := hμ
  obtain ⟨π', hπ', h2⟩ := (dist_sq_isLeast p s).1
  have hs : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by rw [← ENNReal.ofReal_add (by linarith) hδ, sub_add_cancel, ENNReal.ofReal_one]
  have h3 : IsCoupling (ENNReal.ofReal (1 - δ) • π + ENNReal.ofReal δ • π') q₀.meas s.meas := by
    rw [hq]; exact hπ.smul_add_smul_left hπ' hs
  have h4 := (dist_sq_isLeast q₀ s).2 _ h3
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, h1, ← h2, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (mul_nonneg (by linarith) hA) (by positivity)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by linarith) hA) (by positivity))).1 h4

/-- **l. 7976–7982**: for `σ⁻² > L` the mixture is bounded by a multiple of the target -/
theorem exists_mixtureDensity_le_of_lt {U : V → ℝ} (hU : IsClass m L U) (a : Weights n) (z : Fin n → V) {σ : ℝ} (hσ : 0 < σ) (hσL : L < (σ ^ 2)⁻¹) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, mixtureDensity a z σ x ≤ B * Real.exp (-U x) := by
  set c := (σ ^ 2)⁻¹ - L with hc
  have hc0 : 0 < c := by linarith
  set N := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ V : ℝ) / 2) with hN
  have hN0 : 0 ≤ N := by positivity
  set w : Fin n → V := fun i => gradient U 0 + (σ ^ 2)⁻¹ • z i with hw
  refine ⟨∑ i, a.1 i * (N * Real.exp (U 0 + ‖w i‖ ^ 2 / (2 * c))), Finset.sum_nonneg fun i _ => mul_nonneg (a.2.1 i) (by positivity), fun x => ?_⟩
  rw [mixtureDensity, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc (a.1 i), mul_assoc N, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hN0) (a.2.1 i)
  have h1 := ratio_bound hU hσ (z i) x
  have h2 : ⟪w i, x⟫ - c * ‖x‖ ^ 2 / 2 ≤ ‖w i‖ ^ 2 / (2 * c) := by
    have h3 : 0 ≤ ‖w i - c • x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h3
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [neg_div]
  linarith

theorem mixture_initial_general (a : Weights n) (z : Fin n → V) (hm : 0 < m) {p : PTwo V} (hp : p ∈ targetClass ⊤ m L) (hpa : HasAnalyticDensity p.meas)
    {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ) :
    ∃ q₀ : PTwo V, q₀.meas = ENNReal.ofReal (1 - δ) • ((discrete a z).meas ∗ (stdGaussian V).map (σ • ·)) + ENNReal.ofReal δ • p.meas ∧
      dist q₀ (discrete a z) ^ 2 ≤ (1 - δ) * Module.finrank ℝ V * σ ^ 2 + δ * dist p (discrete a z) ^ 2 ∧ HasAnalyticDensity q₀.meas ∧
      (L < (σ ^ 2)⁻¹ → ∃ (K : ℝ) (ρ : V → ℝ), Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ q₀.meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) := by
  have _ := hm
  obtain ⟨C, -, H⟩ := exists_mixture_law a z
  obtain ⟨μ, -, hμ⟩ := H σ hσ
  have hμc : μ.meas = (discrete a z).meas ∗ (stdGaussian V).map (σ • ·) := by rw [hμ, conv_discrete, map_label_add_gaussian a z hσ]
  obtain ⟨q₀, hq₀⟩ := exists_convexComb μ p hδ.le hδ1.le
  have hmix0 := fun x => mixtureDensity_pos a z hσ x
  have hmixm : Measurable (mixtureDensity a z σ) := (analyticOnNhd_mixtureDensity a z σ).continuous.measurable
  refine ⟨q₀, by rw [hq₀, hμc], ?_, ?_, fun hσL => ?_⟩
  · rw [mul_assoc]
    exact dist_sq_mixture_le hδ.le hδ1.le (by positivity) (by rw [hq₀, hμc]) (lintegral_smoothing a z σ)
  · obtain ⟨ρ, h1, h2, h3⟩ := hpa
    refine ⟨fun x => (1 - δ) * mixtureDensity a z σ x + δ * ρ x, (analyticOnNhd_const.mul (analyticOnNhd_mixtureDensity a z σ)).add (analyticOnNhd_const.mul h1), fun x => ?_, ?_⟩
    · have := mul_pos (sub_pos.2 hδ1) (hmix0 x)
      linarith [mul_pos hδ (h2 x)]
    · rw [hq₀, hμ, h3, withDensity_convexComb hmixm h1.continuous.measurable (fun x => (hmix0 x).le) (fun x => (h2 x).le) hδ.le hδ1.le]
  · obtain ⟨U, hU1, hU2, hU3, hpU⟩ := hp
    have hU : IsClass m L U := ⟨hU1, hU2, hU3⟩
    obtain ⟨B, hB, hB1⟩ := exists_mixtureDensity_le_of_lt hU a z hσ hσL
    obtain ⟨hZ, hpd⟩ := hpU.density
    set Z := ∫ y, Real.exp (-U y) with hZd
    have hUm : Measurable U := hU1.continuous.measurable
    refine ⟨(1 - δ) * (B * Z) + δ, fun x => (1 - δ) * (mixtureDensity a z σ x * (Z * Real.exp (U x))) + δ, by fun_prop, fun x => ⟨?_, ?_⟩, ?_⟩
    · have := mul_nonneg (sub_pos.2 hδ1).le (mul_nonneg (hmix0 x).le (mul_nonneg hZ.le (Real.exp_pos (U x)).le))
      linarith
    · refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sub_pos.2 hδ1).le) δ
      calc _ ≤ B * Real.exp (-U x) * (Z * Real.exp (U x)) := mul_le_mul_of_nonneg_right (hB1 x) (by positivity)
        _ = B * Z * (Real.exp (-U x) * Real.exp (U x)) := by ring
        _ = B * Z := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · rw [hq₀, hμ, hpd, withDensity_convexComb hmixm (by fun_prop) (fun x => (hmix0 x).le) (fun x => by positivity) hδ.le hδ1.le, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e2 : Real.exp (-U x) * Real.exp (U x) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp
      linear_combination (-(Z * mixtureDensity a z σ x * (1 - δ))) * e2

end general

variable {d : ℕ} {m L : ℝ}

/-- **l. 7964–7982**: the mixture near a finite law, positive and analytic, with density ratio to `p` bounded above and below -/
theorem mixture_initial {n : ℕ} (a : Weights n) (z : Fin n → E d) (hm : 0 < m) {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m L) (hpa : HasAnalyticDensity p.meas)
    {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ) :
    ∃ q₀ : PTwo (E d), q₀.meas = ENNReal.ofReal (1 - δ) • ((discrete a z).meas ∗ (stdGaussian (E d)).map (σ • ·)) + ENNReal.ofReal δ • p.meas ∧
      dist q₀ (discrete a z) ^ 2 ≤ (1 - δ) * d * σ ^ 2 + δ * dist p (discrete a z) ^ 2 ∧ HasAnalyticDensity q₀.meas ∧
      (L < (σ ^ 2)⁻¹ → ∃ (K : ℝ) (ρ : E d → ℝ), Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ q₀.meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) := by
  simpa using mixture_initial_general a z hm hp hpa hδ hδ1 hσ

end SGF.OneTarget
