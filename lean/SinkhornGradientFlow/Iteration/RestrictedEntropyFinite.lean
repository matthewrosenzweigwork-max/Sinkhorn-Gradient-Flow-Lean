module
public import SinkhornGradientFlow.Iteration.RestrictedEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Discard
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Nested.Trim
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # The entropies of the restricted measures are finite

Manuscript, Section 7.2, lines 9039–9058: the logarithm of the density of `μ_j` is integrable for `j ≤ n`, and
`H(μ) = m KL(μ/m | γ_d) + m log m + ∫ log γ_d dμ` for a finite measure of mass `m > 0`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- the logarithm of the density of `γ_d`; the Lebesgue measure is absolutely continuous with respect to `γ_d` -/
theorem logDensity_stdGaussian (d : ℕ) : volume ≪ stdGaussian (E d) ∧
    ∃ c : ℝ, ∀ᵐ x : E d, logDensity (stdGaussian (E d)) x = c - ‖x‖ ^ 2 / 2 := by
  have h1 := Probability.map_smul_stdGaussian_eq_withDensity_norm (E d) (c := 1) one_ne_zero
  have e : (stdGaussian (E d)).map (fun x => (1 : ℝ) • x) = stdGaussian (E d) := by simp
  rw [e] at h1
  set c : ℝ := (2 * Real.pi * 1 ^ 2) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  have hm : Measurable fun x : E d => ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / (2 * 1 ^ 2))) := by fun_prop
  have h2 := Measure.rnDeriv_withDensity (volume : Measure (E d)) hm
  constructor
  · rw [h1]
    exact withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (by positivity)).ne')
  · refine ⟨Real.log c, ?_⟩
    rw [← h1] at h2
    filter_upwards [h2] with x a2
    rw [logDensity, a2, ENNReal.toReal_ofReal (by positivity), Real.log_mul hc0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- **l. 9056**: `H(μ) = m KL(μ/m | γ_d) + m log m + ∫ log γ_d dμ`, with a finite divergence -/
theorem negEntropy_eq_klDiv {d : ℕ} {μ : Measure (E d)} [IsFiniteMeasure μ] (hμ : μ ≪ volume) (hi : Integrable (logDensity μ) μ)
    (h2 : Integrable (fun x => ‖x‖ ^ 2) μ) (hm : 0 < μ.real univ) :
    InformationTheory.klDiv ((μ univ)⁻¹ • μ) (stdGaussian (E d)) ≠ ⊤ ∧ Integrable (logDensity (stdGaussian (E d))) μ ∧
      negEntropy μ = μ.real univ * (InformationTheory.klDiv ((μ univ)⁻¹ • μ) (stdGaussian (E d))).toReal +
        μ.real univ * Real.log (μ.real univ) + ∫ x, logDensity (stdGaussian (E d)) x ∂μ := by
  obtain ⟨hvg, c, hc⟩ := logDensity_stdGaussian d
  set γ := stdGaussian (E d)
  set m := μ.real univ with hmdef
  have hm0 : μ univ ≠ 0 := fun h => by simp [hmdef, Measure.real, h] at hm
  have hmt : μ univ ≠ ⊤ := measure_ne_top _ _
  have hne : NeZero μ := ⟨fun h => hm0 (by simp [h])⟩
  set ν := (μ univ)⁻¹ • μ with hν
  have hνp : IsProbabilityMeasure ν := isProbabilityMeasureSMul
  have hνμ : ν ≪ μ := Measure.smul_absolutelyContinuous
  have hνγ : ν ≪ γ := (hνμ.trans hμ).trans hvg
  have hc' : ∀ᵐ x ∂μ, logDensity γ x = c - ‖x‖ ^ 2 / 2 := hμ.ae_le hc
  have iγ : Integrable (logDensity γ) μ := ((integrable_const c).sub (h2.div_const 2)).congr (hc'.mono fun x hx => hx.symm)
  have hinv : ((μ univ)⁻¹).toReal = m⁻¹ := ENNReal.toReal_inv _
  have e : ∀ᵐ x ∂μ, llr ν γ x = logDensity μ x - Real.log m - logDensity γ x := by
    have r1 := Measure.rnDeriv_mul_rnDeriv (κ := volume) hνγ
    have r2 := Measure.rnDeriv_smul_left_of_ne_top μ (volume : Measure (E d)) (ENNReal.inv_ne_top.2 hm0)
    filter_upwards [hμ.ae_le r1, hμ.ae_le r2, Measure.rnDeriv_pos hμ, hμ.ae_le (Measure.rnDeriv_lt_top μ volume)] with x a1 a2 a3 a4
    rw [a2] at a1
    have a5 := congrArg ENNReal.toReal a1
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, hinv] at a5
    have a6 : 0 < (μ.rnDeriv volume x).toReal := ENNReal.toReal_pos a3.ne' a4.ne
    have a7 : 0 < m⁻¹ * (μ.rnDeriv volume x).toReal := by positivity
    rw [← a5] at a7
    have a8 := (mul_ne_zero_iff.1 a7.ne')
    have a9 := congrArg Real.log a5
    rw [Real.log_mul a8.1 a8.2, Real.log_mul (by positivity) a6.ne', Real.log_inv] at a9
    simp only [llr, logDensity]
    linarith
  have i3 : Integrable (fun x => logDensity μ x - Real.log m) μ := hi.sub (integrable_const _)
  have il : Integrable (llr ν γ) μ := ((hi.sub (integrable_const _)).sub iγ).congr (e.mono fun x hx => hx.symm)
  have il' : Integrable (llr ν γ) ν := il.smul_measure (ENNReal.inv_ne_top.2 hm0)
  refine ⟨InformationTheory.klDiv_ne_top hνγ il', iγ, ?_⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq hνγ (by simp [γ]), hν, integral_smul_measure, hinv, ← hν, smul_eq_mul,
    integral_congr_ae e, integral_sub i3 iγ, integral_sub hi (integrable_const _), integral_const, smul_eq_mul,
    show negEntropy μ = ∫ x, logDensity μ x ∂μ from integral_rnDeriv_smul hμ, ← hmdef]
  field_simp
  ring

/-- under the hypotheses of `restricted_entropy`, the logarithms of the densities are integrable, so the entropies in
that theorem are finite, and the entropy is given by the divergence from `γ_d` -/
theorem restricted_entropy_integrable (d : ℕ) (ε : Coeff) : ∃ η : ℝ, 0 < η ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
    ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (n : ℕ) (S : Set (E d)), MeasurableSet S →
      (∀ x ∈ S, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ δ / √h) →
      let Q (j : ℕ) : PTwo (E d) := iterate ε p (fun _ => h) γ j
      let μ (j : ℕ) : Measure (E d) := (γ.meas.restrict S).map (iterMap ε p h γ j)
      (∀ j ≤ n, Integrable (logDensity (μ j)) (μ j)) ∧
      (∀ j < n, Integrable (fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det) (μ j)) ∧
      ∀ j ≤ n, 0 < (μ j).real univ →
        InformationTheory.klDiv ((μ j univ)⁻¹ • μ j) (stdGaussian (E d)) ≠ ⊤ ∧ Integrable (logDensity (stdGaussian (E d))) (μ j) ∧
        negEntropy (μ j) = (μ j).real univ * (InformationTheory.klDiv ((μ j univ)⁻¹ • μ j) (stdGaussian (E d))).toReal +
          (μ j).real univ * Real.log ((μ j).real univ) + ∫ x, logDensity (stdGaussian (E d)) x ∂(μ j) := by
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨η, hη, hη1, H1⟩ := exists_small_derivative d ε
  refine ⟨η, hη, fun γ p U hγ hU h δ h0 hh hδ hδ1 n S hS hSR => ?_⟩
  intro Q μ
  obtain ⟨hp, hQ, -⟩ := H p U hU
  have hQ := hQ γ hγ (fun _ => h) fun _ => ⟨h0.le, hh.trans hη1⟩
  have hpG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have mp (j : ℕ) : MeasurePreserving (iterMap ε p h γ j) γ.meas (Q j).meas := measurePreserving_iterMap ε p h γ j
  have hfin (j : ℕ) : IsFiniteMeasure (μ j) := Measure.isFiniteMeasure_map _ _
  have c1 (j : ℕ) : μ j ≤ (Q j).meas := by
    rw [← (mp j).map_eq]
    exact Measure.map_mono Measure.restrict_le_self (mp j).measurable
  have c2 (j : ℕ) : μ (j + 1) = (μ j).map (stepMap ε p h (Q j)) := by
    rw [Measure.map_map (measurable_stepMap ε p h (Q j)) (mp j).measurable]
    rfl
  set B := Metric.closedBall (0 : E d) (δ / √h) with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have c3 (j : ℕ) (hj : j < n) : ∀ᵐ x ∂μ j, x ∈ B := by
    refine (ae_map_iff (p := fun x => x ∈ B) (mp j).measurable.aemeasurable hBm).2 ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    simpa [hB] using hSR x hx j hj
  have st (j : ℕ) := stepMap_monotone (ε := ε) (R := δ / √h) hpG h0.le (Q j) fun x hx => H1 γ p U hγ hU h δ h0 hh hδ hδ1 j x hx
  have hT (j : ℕ) : Differentiable ℝ (stepMap ε p h (Q j)) := fun x => (hasFDerivAt_stepMap hpG h (Q j) x).differentiableAt
  have hdet (j : ℕ) (x : E d) (hx : x ∈ B) : 0 < (fderiv ℝ (stepMap ε p h (Q j)) x).det :=
    lt_of_lt_of_le (by positivity) ((st j).2.2 x (by simpa [hB] using hx)).1
  have hlog (j : ℕ) (hj : j < n) : Integrable (fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det) (μ j) := by
    have hm : Measurable fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det :=
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)).log
    have hcont : ContinuousOn (fun x => Real.log (fderiv ℝ (stepMap ε p h (Q j)) x).det) B := by
      have cV : ContDiff ℝ 1 (velocity ε (Q j) p) :=
        (contDiff_condMean_of ε (q := Q j) (Or.inl hpG) 1).sub (contDiff_condMean_of ε (q := Q j) (ν := Q j) (Or.inr rfl) 1)
      have cT : ContDiff ℝ 1 (stepMap ε p h (Q j)) := contDiff_id.add (cV.const_smul h)
      have : Continuous fun x => (fderiv ℝ (stepMap ε p h (Q j)) x).det :=
        ContinuousLinearMap.continuous_det.comp (cT.continuous_fderiv (by norm_num))
      exact this.continuousOn.log fun x hx => (hdet j x hx).ne'
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E d) (δ / √h)).exists_bound_of_continuousOn hcont
    exact Integrable.of_bound hm.aestronglyMeasurable K ((c3 j hj).mono fun x hx => hK x hx)
  have e0 : μ 0 = (stdGaussian (E d)).restrict S := by
    change (γ.meas.restrict S).map (fun x => x) = _
    rw [Measure.map_id', hγ]
  obtain ⟨z1, z2⟩ := integrable_logDensity_restrict_stdGaussian d hS
  have ind : ∀ j ≤ n, μ j ≪ volume ∧ Integrable (logDensity (μ j)) (μ j) ∧
      ∑ i ∈ Finset.range j, ∫ x, Real.log (fderiv ℝ (stepMap ε p h (Q i)) x).det ∂(μ i) = negEntropy (μ 0) - negEntropy (μ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, by rw [e0]; exact z1, by simp⟩
      rw [e0]; exact Measure.restrict_le_self.absolutelyContinuous.trans (rnDeriv_stdGaussian_le d).1
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have := hfin j
      obtain ⟨k1, -⟩ := density_map_of_injOn i1 hBm (c3 j hj) (hT j) (st j).2.1 (hdet j)
      obtain ⟨k2, k3⟩ := negEntropy_map_of_injOn i1 hBm (c3 j hj) (hT j) (st j).2.1 (hdet j) (hlog j hj) i2
      rw [← c2] at k1 k2 k3
      exact ⟨k1, k2, by rw [Finset.sum_range_succ, i3, k3]; ring⟩
  refine ⟨fun j hj => (ind j hj).2.1, hlog, fun j hj hm => ?_⟩
  have := hfin j
  have i1 : Integrable (fun x : E d => ‖x‖ ^ 2) (Q j).meas := (Q j).memLp_id.integrable_norm_pow two_ne_zero
  exact negEntropy_eq_klDiv (ind j hj).1 (ind j hj).2.1 (i1.mono_measure (c1 j)) hm

end SGF
