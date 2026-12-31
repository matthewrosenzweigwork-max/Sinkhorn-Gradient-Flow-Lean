module
public import SinkhornGradientFlow.Background.Wave
public import SinkhornGradientFlow.Background.LatticeSum
public import SinkhornGradientFlow.DefsB.Rest1

/-! # Real parts of plane-wave superpositions, and heat flow on them

Support for Proposition 5.5 (manuscript, Section 5.4, "Inverting the Gaussian convolution", from line 6420): Gaussian
convolution multiplies the amplitude at frequency `S` by `e^{-|S|²/2}`, also for a general finite measure of
frequencies. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω]
  {M : Measure Ω} {S : Ω → V} {C C' : Ω → ℂ}

theorem integrable_of_exp (hC : AEStronglyMeasurable C M) (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) :
    Integrable C M :=
  h.mono' hC (ae_of_all _ fun ω => le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (norm_nonneg _)))

theorem integrable_wave_integrand (hS : AEStronglyMeasurable S M) (hC : Integrable C M) (y : V) :
    Integrable (fun ω => cexp (I * ⟪S ω, y⟫) * C ω) M := by
  have he : Continuous fun s : V => cexp (I * ⟪s, y⟫) := by fun_prop
  refine hC.norm.mono' ((he.comp_aestronglyMeasurable hS).mul hC.1) (ae_of_all _ fun ω => ?_)
  rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]

theorem wave_sub (hS : AEStronglyMeasurable S M) (hC : Integrable C M) (hC' : Integrable C' M) (y : V) :
    wave M S C y - wave M S C' y = wave M S (fun ω => C ω - C' ω) y := by
  rw [wave, wave, ← integral_sub (integrable_wave_integrand hS hC y) (integrable_wave_integrand hS hC' y)]
  congr 1; funext ω; ring

/-- the real part of a superposition of plane waves -/
def rwave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℝ := (wave M S C y).re

theorem rwave_sub (hS : AEStronglyMeasurable S M) (hC : Integrable C M) (hC' : Integrable C' M) (y : V) :
    rwave M S C y - rwave M S C' y = rwave M S (fun ω => C ω - C' ω) y := by
  rw [rwave, rwave, ← sub_re, wave_sub hS hC hC', rwave]

theorem analyticOnNhd_rwave (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) : AnalyticOnNhd ℝ (rwave M S C) univ :=
  reCLM.comp_analyticOnNhd (analyticOnNhd_wave hS hC h)

theorem contDiff_rwave (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) {n : WithTop ℕ∞} : ContDiff ℝ n (rwave M S C) :=
  (analyticOnNhd_rwave hS hC h).contDiff

theorem norm_iteratedFDeriv_rwave_le (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) (n : ℕ) (y : V) :
    ‖iteratedFDeriv ℝ n (rwave M S C) y‖ ≤ ∫ ω, ‖S ω‖ ^ n * ‖C ω‖ ∂M := by
  have h1 := reCLM.norm_iteratedFDeriv_comp_left (n := n) (N := n) (x := y)
    (contDiff_wave hS hC h).contDiffAt le_rfl
  rw [reCLM_norm, one_mul] at h1
  exact h1.trans (norm_iteratedFDeriv_wave_le hS hC h n y)

section heat
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integral_cexp_stdGaussian (s : V) : ∫ g, cexp (I * ⟪s, g⟫) ∂stdGaussian V = gauss s := by
  have h := charFun_stdGaussian s
  rw [charFun_apply] at h
  rw [gauss, ofReal_exp]
  convert h using 1
  · congr 1; funext g; rw [real_inner_comm, mul_comm]
  · congr 1; push_cast; ring

/-- Gaussian convolution of a plane-wave superposition -/
theorem heat_rwave [SFinite M] (hS : Measurable S) (hC : Integrable C M) (y : V) :
    heat 1 (rwave M S C) y = rwave M S (fun ω => C ω * gauss (S ω)) y := by
  have hF : Integrable (Function.uncurry fun (g : V) (ω : Ω) => cexp (I * ⟪S ω, y + √1 • g⟫) * C ω)
      ((stdGaussian V).prod M) := by
    have h1 : Integrable (fun p : V × Ω => (1 : ℂ) * C p.2) ((stdGaussian V).prod M) :=
      Integrable.mul_prod (integrable_const _) hC
    refine h1.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · refine AEStronglyMeasurable.mul ?_ (by simpa using h1.1)
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Function.uncurry, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, one_mul]
  have h2 : ∫ g, wave M S C (y + √1 • g) ∂stdGaussian V = wave M S (fun ω => C ω * gauss (S ω)) y := by
    unfold wave
    rw [integral_integral_swap hF]
    congr 1; funext ω
    have : ∀ g : V, cexp (I * ⟪S ω, y + √1 • g⟫) * C ω = cexp (I * ⟪S ω, y⟫) * C ω * cexp (I * ⟪S ω, g⟫) := by
      intro g
      rw [Real.sqrt_one, one_smul, inner_add_right, ofReal_add, mul_add, Complex.exp_add]; ring
    simp_rw [this]
    rw [integral_const_mul, integral_cexp_stdGaussian]; ring
  have h3 : Integrable (fun g => wave M S C (y + √1 • g)) (stdGaussian V) := hF.integral_prod_left
  rw [rwave, ← h2]
  exact integral_re h3
end heat

section count
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Γ : Type} [MeasurableSpace Γ] [Countable Γ]
  [MeasurableSingletonClass Γ] {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ}
  {E : Type} [NormedAddCommGroup E]

/-- integrals over a countable set times a ball, bounded fibre by fibre -/
theorem integrable_count_prod (hν : ν (Metric.closedBall 0 K)ᶜ = 0) {f : Γ × V → E}
    (hf : AEStronglyMeasurable f (Measure.count.prod ν)) {b : Γ → ℝ} (hb : Summable b)
    (h : ∀ m η, ‖η‖ ≤ K → ‖f (m, η)‖ ≤ b m) :
    Integrable f (Measure.count.prod ν) ∧ ∫ ω, ‖f ω‖ ∂(Measure.count.prod ν) ≤ (∑' m, b m) * ν.real univ := by
  have h1 : ∀ᵐ ω ∂(Measure.count : Measure Γ).prod ν, ω.2 ∈ Metric.closedBall (0 : V) K :=
    Measure.quasiMeasurePreserving_snd.ae (mem_ae_iff.2 hν)
  have h2 : ∀ᵐ ω ∂(Measure.count : Measure Γ).prod ν, ‖f ω‖ ≤ b ω.1 * 1 := by
    filter_upwards [h1] with ω hω
    rw [mul_one]; exact h ω.1 ω.2 (by simpa using hω)
  have h3 : Integrable b (Measure.count : Measure Γ) := integrable_count_iff.2 hb.norm
  have h4 : Integrable (fun ω : Γ × V => b ω.1 * 1) (Measure.count.prod ν) :=
    Integrable.mul_prod h3 (integrable_const _)
  refine ⟨h4.mono' hf h2, (integral_mono_ae (h4.mono' hf h2).norm h4 h2).trans_eq ?_⟩
  rw [integral_prod_mul (fun m => b m) fun _ : V => (1 : ℝ), integral_const, smul_eq_mul, mul_one]
  congr 1
  rw [MeasureTheory.integral_countable h3]
  simp
end count
end SGF
