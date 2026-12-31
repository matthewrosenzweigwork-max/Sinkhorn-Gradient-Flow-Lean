module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import SinkhornGradientFlow.Flow.SampleDistance
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Empirical.SelfSystem
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.Probability.Cdf.Density

/-! # Tools for the sampling event

Manuscript, lines 12243–12300: measurability of the distance of a sample, Markov's inequality for it, the change of units, and the uniform continuity
of the Gaussian quantiles. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

theorem measurable_empiricalMeasure (l : ℕ) : Measurable fun x : Fin l → ℝ => empiricalMeasure x := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun x : Fin l → ℝ => empiricalMeasure x s) = fun x => (l : ℝ≥0∞)⁻¹ * ∑ i, s.indicator 1 (x i) := by
    funext x
    simp [empiricalMeasure, Measure.dirac_apply' _ hs]
  rw [e]
  exact (Finset.measurable_sum _ fun i _ => (measurable_one.indicator hs).comp (measurable_pi_apply i)).const_mul _

theorem measurable_dist_const (r : ProbabilityMeasure ℝ) : Measurable fun q : ProbabilityMeasure ℝ => wassersteinEDist 4 q.toMeasure r.toMeasure :=
  (measurable_wassersteinEDist (X := ℝ) 4).comp (f := fun q : ProbabilityMeasure ℝ => (q, r)) (measurable_id.prodMk measurable_const)

/-- the measurability that the use of `sample_wasserstein` needs -/
theorem measurable_dist_empirical {Ω : Type} [MeasurableSpace Ω] {l : ℕ} [NeZero l] (r : PTwo ℝ) (Pr : Measure Ω) {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, AEMeasurable (ξ i) Pr) :
    AEMeasurable (fun w => wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas r.meas) Pr := by
  have h4 : AEMeasurable (fun w => fun i : Fin l => ξ i w) Pr := aemeasurable_pi_iff.2 fun i : Fin l => hξ i
  have h1 : Measurable fun x : Fin l → ℝ => (⟨empiricalMeasure x, isProbabilityMeasure_empiricalMeasure x⟩ : ProbabilityMeasure ℝ) :=
    (measurable_empiricalMeasure l).subtype_mk
  have h2 := ((measurable_dist_const (r : ProbabilityMeasure ℝ)).comp h1).comp_aemeasurable h4
  refine h2.congr (ae_of_all _ fun w => ?_)
  exact congrArg (fun m : Measure ℝ => wassersteinEDist 4 m r.meas) (empirical_meas _).symm

theorem strictMono_cdf_gauss (v : ℝ≥0) (hv : v ≠ 0) : StrictMono (cdf (gaussianReal 0 v)) :=
  Probability.strictMono_cdf_of_eq_withDensity (f := gaussianPDFReal 0 v) (gaussianReal_of_var_ne_zero 0 hv) (measurable_gaussianPDFReal 0 v).aemeasurable
    fun t => gaussianPDFReal_pos 0 v t hv

/-- the Gaussian quantiles are uniformly continuous on compact rank intervals -/
theorem gauss_uniform {τ κ e : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (he : 0 < e) : ∃ η : ℝ, 0 < η ∧ η ≤ κ / 2 ∧ ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) →
    ∀ s ∈ Icc κ (1 - κ), |Γ.meas.quantile (s + η) - Γ.meas.quantile s| ≤ e ∧ |Γ.meas.quantile (s - η) - Γ.meas.quantile s| ≤ e := by
  set μ := (gaussianReal 0 1).map (fun x : ℝ => x / τ) with hμ
  obtain ⟨v, hv, hg⟩ : ∃ v : ℝ≥0, v ≠ 0 ∧ μ = gaussianReal 0 v := by
    refine ⟨_, ?_, (gaussianReal_map_div_const τ).trans (by rw [zero_div])⟩
    refine div_ne_zero one_ne_zero fun h => (pow_pos hτ 2).ne' ?_
    exact congrArg NNReal.toReal h
  have hc : ContinuousOn μ.quantile (Ioo 0 1) := Measure.continuousOn_quantile μ ((by rw [hg]; exact strictMono_cdf_gauss _ hv : StrictMono (cdf μ)).strictMonoOn _)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hc.mono (show Icc (κ / 2) (1 - κ / 2) ⊆ Ioo 0 1 from fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff.1 hu e he
  refine ⟨min (κ / 2) (d / 2), by positivity, min_le_left _ _, fun Γ hΓ s hs => ?_⟩
  rw [hΓ]
  have a1 := min_le_left (κ / 2) (d / 2)
  have a2 := min_le_right (κ / 2) (d / 2)
  have a3 : 0 < min (κ / 2) (d / 2) := by positivity
  have ms : s ∈ Icc (κ / 2) (1 - κ / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  constructor
  · have := hd _ (show s + min (κ / 2) (d / 2) ∈ Icc (κ / 2) (1 - κ / 2) from ⟨by linarith [hs.1], by linarith [hs.2]⟩) s ms (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos a3]; linarith)
    exact this.le
  · have := hd _ (show s - min (κ / 2) (d / 2) ∈ Icc (κ / 2) (1 - κ / 2) from ⟨by linarith [hs.1], by linarith [hs.2]⟩) s ms (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos a3]; linarith)
    exact this.le

theorem empirical_div {l : ℕ} [NeZero l] {τ : ℝ} (x : Fin l → ℝ) : (empirical fun i => x i / τ).meas = (empirical x).meas.map fun y => τ⁻¹ • y := by
  rw [empirical_meas, empirical_meas, map_empiricalMeasure x (by fun_prop)]
  congr 1; funext i; rw [smul_eq_mul, div_eq_inv_mul]

theorem moment_dilate {q q' : PTwo ℝ} {τ a C : ℝ} (hτ : 0 < τ) (h : q'.meas = q.meas.map fun y => τ⁻¹ • y) (hq : GaussianMomentLE a C q.meas) : GaussianMomentLE (a * τ ^ 2) C q'.meas := by
  rw [GaussianMomentLE, h, lintegral_map (by fun_prop) (by fun_prop)]
  refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) hq
  congr 2
  rw [smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs τ⁻¹, sq_abs]
  field_simp

theorem moment_of_integral' {l : ℕ} [NeZero l] (x : Fin l → ℝ) {a C : ℝ} (h : ∫ y, Real.exp (a * y ^ 2) ∂(empirical x).meas ≤ C) : GaussianMomentLE a C (empirical x).meas := by
  have hi : Integrable (fun y : ℝ => Real.exp (a * y ^ 2)) (empirical x).meas := by
    have hf : Measurable fun y : ℝ => Real.exp (a * y ^ 2) := by fun_prop
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_empirical x (by fun_prop)]
    exact ENNReal.mul_lt_top (by simp [NeZero.ne l, pos_iff_ne_zero]) (ENNReal.sum_lt_top.2 fun i _ => by simp)
  rw [GaussianMomentLE]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h

/-- Markov's inequality for the distance of a sample -/
theorem sample_dist {c : ℝ} (hc : 0 < c) (C : ℝ) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) : ∃ l₀ : ℕ, ∀ r : PTwo ℝ, GaussianMomentLE c C r.meas →
    ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ), (∀ i, HasLaw (ξ i) r.meas Pr) → iIndepFun ξ Pr →
      ∀ (l : ℕ) [NeZero l], l₀ ≤ l → Pr {w | ENNReal.ofReal t ≤ wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas r.meas} ≤ ENNReal.ofReal δ := by
  obtain ⟨l₀, H⟩ := sample_wasserstein hc C (t ^ 4 * δ) (by positivity)
  refine ⟨l₀, fun r hr Ω _ Pr _ ξ hξ hi l _ hl => ?_⟩
  have h1 := H r hr Ω Pr ξ hξ hi l hl
  have hm := (measurable_dist_empirical (l := l) r Pr fun i => (hξ i).aemeasurable).pow_const 4
  have h2 := meas_ge_le_lintegral_div hm (ε := ENNReal.ofReal t ^ 4) (by simp [ht]) (by simp)
  refine (measure_mono fun w hw => ?_).trans (h2.trans ?_)
  · have hw : ENNReal.ofReal t ≤ wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas r.meas := hw
    exact pow_le_pow_left₀ zero_le hw 4
  · rw [ENNReal.div_le_iff (by simp [ht]) (by simp), ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul hδ.le, mul_comm δ]
    exact h1

end SGF.IterationText
