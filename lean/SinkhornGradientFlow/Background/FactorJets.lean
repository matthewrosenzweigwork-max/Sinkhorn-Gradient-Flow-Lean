module
public import SinkhornGradientFlow.Background.CorrFamily

/-! # The factor `u` and its Gaussian convolution

Support for Proposition 5.5 (manuscript, line 6150). A factor with compactly supported Fourier measure is
analytic with bounded derivatives, and so is its Gaussian convolution, with the same lower and upper bounds. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} (hν : ν (Metric.closedBall 0 K)ᶜ = 0) {θ : V → ℂ}
  (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {u : V → ℝ}
  (hu : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν)

include hu in
omit [FiniteDimensional ℝ V] [BorelSpace V] [IsFiniteMeasure ν] in
theorem factor_eq_rwave : u = rwave ν (fun x => x) θ := by
  funext w
  have h : wave ν (fun x => x) θ w = u w := (hu w).symm
  rw [rwave, h, Complex.ofReal_re]

include hν hθ hθ1 in
theorem integrable_factor : Integrable (fun x : V => Real.exp ‖x‖ * ‖θ x‖) ν ∧
    Integrable (fun x : V => Real.exp ‖x‖ * ‖θ x * gauss x‖) ν := by
  have h1 : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : V) K := mem_ae_iff.2 hν
  have hg : Measurable (gauss : V → ℝ) := continuous_gauss.measurable
  constructor
  · refine (integrable_const (Real.exp K)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (h1.mono fun x hx => ?_)
    have : ‖x‖ ≤ K := by simpa using hx
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ Real.exp K * 1 := by gcongr; exact hθ1 x
      _ = _ := mul_one _
  · refine (integrable_const (Real.exp K)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (h1.mono fun x hx => ?_)
    have : ‖x‖ ≤ K := by simpa using hx
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
    calc _ ≤ Real.exp K * (1 * 1) := by
          have := (gauss_pos x).le
          gcongr; exacts [hθ1 x, gauss_le_one x]
      _ = _ := by ring

include hν hθ hθ1 hu in
theorem heat_factor_eq : heat 1 u = rwave ν (fun x => x) fun x => θ x * gauss x := by
  funext y
  have h := heat_rwave (M := ν) (S := fun x : V => x) measurable_id
    (integrable_of_exp hθ.aestronglyMeasurable (integrable_factor hν hθ hθ1).1) y
  rwa [← factor_eq_rwave hu] at h

include hν hθ hθ1 hu in
theorem analyticOnNhd_factor : AnalyticOnNhd ℝ u univ ∧ AnalyticOnNhd ℝ (heat 1 u) univ := by
  have hg : Measurable (gauss : V → ℝ) := continuous_gauss.measurable
  obtain ⟨h1, h2⟩ := integrable_factor hν hθ hθ1
  constructor
  · rw [factor_eq_rwave hu]
    exact analyticOnNhd_rwave aestronglyMeasurable_id hθ.aestronglyMeasurable h1
  · rw [heat_factor_eq hν hθ hθ1 hu]
    exact analyticOnNhd_rwave aestronglyMeasurable_id (Measurable.aestronglyMeasurable (by fun_prop)) h2

include hν hθ hθ1 hu in
theorem bddJets_factor {ι : Type*} (L : Filter ι) : BddJets L (fun _ => u) ∧ BddJets L (fun _ => heat 1 u) := by
  have hg : Measurable (gauss : V → ℝ) := continuous_gauss.measurable
  obtain ⟨h1, h2⟩ := integrable_factor hν hθ hθ1
  have key : ∀ {C : V → ℂ}, Measurable C → Integrable (fun x : V => Real.exp ‖x‖ * ‖C x‖) ν →
      BddJets L fun _ => rwave ν (fun x => x) C := fun {C} hC h n => by
    refine ⟨max 1 (n ! * waveMass ν (fun x => x) C), le_max_left _ _, .of_forall fun _ x j hj => ?_⟩
    refine (norm_iteratedFDeriv_rwave_le_waveMass aestronglyMeasurable_id hC.aestronglyMeasurable h j x).trans
      (le_trans ?_ (le_max_right _ _))
    have : 0 ≤ waveMass ν (fun x => x) C := integral_nonneg fun x => by positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) this
  constructor
  · have := key hθ h1; rwa [← factor_eq_rwave hu] at this
  · have := key (C := fun x => θ x * gauss x) (by fun_prop) h2; rwa [← heat_factor_eq hν hθ hθ1 hu] at this

include hν hθ hθ1 hu in
theorem exists_factor_bound : ∃ U ≥ 1, ∀ w, |u w| ≤ U := by
  obtain ⟨C, hC, h⟩ := (bddJets_factor hν hθ hθ1 hu (⊤ : Filter Unit)).1 0
  exact ⟨C, hC, fun w => (h.exists.choose_spec w).abs_le⟩

omit [FiniteDimensional ℝ V] in
theorem heat_mem_Icc [FiniteDimensional ℝ V] {f : V → ℝ} (hf : Continuous f) {c U : ℝ} (h1 : ∀ w, c ≤ f w)
    (h2 : ∀ w, |f w| ≤ U) (y : V) : c ≤ heat 1 f y ∧ |heat 1 f y| ≤ U := by
  have hi := integrable_comp_shift hf h2 y
  unfold heat
  constructor
  · have := integral_mono (integrable_const c) hi fun g => h1 _
    simpa using this
  · have := norm_integral_le_of_norm_le_const (μ := stdGaussian V) (f := fun g => f (y + √1 • g)) (C := U)
      (ae_of_all _ fun g => h2 _)
    simpa using this
end SGF
