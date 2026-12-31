module
public import SinkhornGradientFlow.Background.FactorJets
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # The band-limited factor of Lemma 8.3

Support for Lemma 8.3 (manuscript, Section 8.2, line 9985): `v = 1 + g` with `g` Schwartz and of compact Fourier support
is the Fourier integral of a finite measure in a ball with a measurable phase. A dilation `v (c ·)` with `0 < c ≤ 1` keeps
the mass of the measure and the ball. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Real FourierTransform
noncomputable section
namespace SGF

/-- `u` is the Fourier integral of the phase `θ` against the finite measure `ν` in the ball of radius `K` -/
structure FactorRep {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] (ν : Measure V)
    (θ : V → ℂ) (K : ℝ) (u : V → ℝ) : Prop where
  finite : IsFiniteMeasure ν
  meas : Measurable θ
  phase : ∀ x, ‖θ x‖ ≤ 1
  K_nonneg : 0 ≤ K
  band : ν (Metric.closedBall 0 K)ᶜ = 0
  fourier : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ν : Measure V} {θ : V → ℂ} {K : ℝ} {u : V → ℝ}

theorem FactorRep.scale (h : FactorRep ν θ K u) {c : ℝ} (hc : 0 < c) :
    FactorRep (ν.map fun x => c • x) (fun x => θ (c⁻¹ • x)) (c * K) (fun w => u (c • w)) := by
  have := h.finite
  have hm : Measurable fun x : V => c • x := measurable_const_smul c
  have hθ := h.meas
  refine ⟨inferInstance, by fun_prop, fun x => h.phase _, mul_nonneg hc.le h.K_nonneg, ?_, fun w => ?_⟩
  · rw [Measure.map_apply hm Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null (fun x hx => ?_) h.band
    simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hc.le] at hx
    exact lt_of_mul_lt_mul_left hx hc.le
  · rw [h.fourier, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem FactorRep.mono (h : FactorRep ν θ K u) {K' : ℝ} (hK : K ≤ K') : FactorRep ν θ K' u :=
  { h with
    K_nonneg := h.K_nonneg.trans hK
    band := measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall hK)) h.band }

omit [FiniteDimensional ℝ V] in
theorem real_map_smul {c : ℝ} : (ν.map fun x => c • x).real univ = ν.real univ := by
  rw [map_measureReal_apply (measurable_const_smul c) MeasurableSet.univ, preimage_univ]

/-- one plus the inverse Fourier transform of an integrable function in a ball -/
theorem exists_factorRep [Nontrivial V] {f : V → ℂ} (hf : Continuous f) (hfi : Integrable f) {R : ℝ}
    (hR : ∀ ξ, R < ‖ξ‖ → f ξ = 0) (hu : ∀ w, (u w : ℂ) = 1 + ∫ ξ, Complex.exp (Complex.I * (⟪ξ, w⟫ : ℝ)) * f ξ) :
    ∃ (ν : Measure V) (θ : V → ℂ) (K : ℝ), FactorRep ν θ K u := by
  classical
  set ν₁ : Measure V := volume.withDensity fun ξ => (‖f ξ‖₊ : ℝ≥0∞) with hν₁
  set θ : V → ℂ := fun ξ => if ξ = 0 then 1 else f ξ / ‖f ξ‖ with hθ
  have hfm : Measurable f := hf.measurable
  have hθm : Measurable θ := Measurable.ite (measurableSet_singleton 0) measurable_const
    (hfm.div (Complex.measurable_ofReal.comp hfm.norm))
  have hθ1 : ∀ ξ, ‖θ ξ‖ ≤ 1 := fun ξ => by
    simp only [hθ]
    split_ifs
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm]; exact div_self_le_one _
  have hfin : IsFiniteMeasure ν₁ := isFiniteMeasure_withDensity hfi.2.ne
  have h0 : ν₁ (Metric.closedBall 0 (max R 0))ᶜ = 0 := by
    rw [hν₁, withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
    refine (setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl fun ξ hξ => ?_).trans (lintegral_zero)
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
    simp [hR ξ ((le_max_left _ _).trans_lt hξ)]
  refine ⟨Measure.dirac 0 + ν₁, θ, max R 0, inferInstance, hθm, hθ1, le_max_right _ _, ?_, fun w => ?_⟩
  · rw [add_apply, h0, add_zero, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
    simp
  · have hm : Measurable fun x : V => Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x := by fun_prop
    have hb : ∀ x : V, ‖Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x‖ ≤ 1 := fun x => by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hθ1 x
    have hi : ∀ (μ : Measure V) [IsFiniteMeasure μ], Integrable (fun x : V => Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x) μ :=
      fun μ _ => (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
    rw [integral_add_measure (hi _) (hi _), integral_dirac' _ _ hm.stronglyMeasurable, hu w]
    congr 1
    · simp [hθ]
    · rw [hν₁, integral_withDensity_eq_integral_smul hfm.nnNorm]
      have hz : ∀ᵐ ξ : V, ξ ≠ 0 := by
        have : (volume : Measure V) {0} = 0 := measure_singleton 0
        exact measure_eq_zero_iff_ae_notMem.1 this
      refine integral_congr_ae ?_
      filter_upwards [hz] with ξ hξ
      simp only [hθ, ite_eq_right hξ, NNReal.smul_def, coe_nnNorm, Complex.real_smul]
      rcases eq_or_ne (f ξ) 0 with h | h
      · simp [h]
      · have : (‖f ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
        field_simp
end general

/-- the factor of Lemma 8.3 is a Fourier integral -/
theorem IsBandLimitedFactor.exists_rep {d : ℕ} [NeZero d] {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    ∃ (ν : Measure (E d)) (θ : E d → ℂ) (K : ℝ), FactorRep ν θ K v := by
  obtain ⟨-, g, R, hg, hR⟩ := hv
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨0⟩
    infer_instance
  have e : ((𝓕 g : SchwartzMap (E d) ℂ) : E d → ℂ) = 𝓕 (g : E d → ℂ) := SchwartzMap.fourier_coe g
  have h1 : 𝓕⁻ (𝓕 (g : E d → ℂ)) = g := by
    refine g.continuous.fourierInv_fourier_eq g.integrable ?_
    rw [← e]; exact (𝓕 g : SchwartzMap (E d) ℂ).integrable
  have h2 : ∀ w, ((fun w => v ((2 * π)⁻¹ • w)) w : ℂ) = 1 + ∫ ξ, Complex.exp (Complex.I * (⟪ξ, w⟫ : ℝ)) *
      (𝓕 (g : E d → ℂ)) ξ := fun w => by
    have h3 := congrFun h1 ((2 * π)⁻¹ • w)
    rw [Real.fourierInv_eq'] at h3
    simp only [hg, ← h3]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [smul_eq_mul, real_inner_smul_right]
    congr 2
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  obtain ⟨ν, θ, K, h⟩ := exists_factorRep (u := fun w => v ((2 * π)⁻¹ • w)) (f := 𝓕 (g : E d → ℂ))
    (by rw [← e]; exact (𝓕 g : SchwartzMap (E d) ℂ).continuous) (by rw [← e]; exact (𝓕 g : SchwartzMap (E d) ℂ).integrable)
    hR h2
  have h3 := h.scale (c := 2 * π) (by positivity)
  have h4 : (fun w => v ((2 * π)⁻¹ • (2 * π) • w)) = v := by
    funext w
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [h4] at h3
  exact ⟨_, _, _, h3⟩
end SGF
