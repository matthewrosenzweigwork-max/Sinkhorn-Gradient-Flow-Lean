module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Scaling.JetTools
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The cutoff in frequency

l. 7567–7575: a function in `C_c^∞` is the limit, with all derivatives, of functions whose Fourier measure is finite with compact support.
The text convolves with `ψ_δ`; here the Fourier integral is restricted to a ball. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace SchwartzMap FourierTransform
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the Fourier integral of `k`, a bounded function supported in a ball -/
def IsBandLimited (G : V → ℝ) : Prop :=
  ∃ (k : V → ℂ) (B N : ℝ), Measurable k ∧ 0 < B ∧ (∀ ξ, ‖k ξ‖ ≤ B) ∧ (∀ ξ, ξ ∉ Metric.closedBall (0 : V) N → k ξ = 0) ∧
    ∀ x, (G x : ℂ) = ∫ ξ, Complex.exp (((-(2 * Real.pi) * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) * k ξ

/-- the tails of a Schwartz function -/
theorem tendsto_tail_moment (H : 𝓢(V, ℂ)) (k : ℕ) :
    Tendsto (fun N : ℕ => ∫ ξ, ‖ξ‖ ^ k * ‖(Metric.closedBall (0 : V) N)ᶜ.indicator H ξ‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ∫ ξ, ‖ξ‖ ^ k * ‖(Metric.closedBall (0 : V) N)ᶜ.indicator H ξ‖) atTop (𝓝 (∫ _ : V, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖ξ‖ ^ k * ‖H ξ‖) (fun N => ?_) (H.integrable_pow_mul volume k) (fun N => ae_of_all _ fun ξ => ?_)
      (ae_of_all _ fun ξ => ?_)
    · exact (by fun_prop : Continuous fun ξ : V => ‖ξ‖ ^ k).aestronglyMeasurable.mul
        (H.continuous.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet.compl).norm
    · rw [norm_mul, norm_norm, norm_pow, norm_norm]
      exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (by positivity)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
      filter_upwards [eventually_ge_atTop n] with N hN
      rw [indicator_of_notMem, norm_zero, mul_zero]
      rw [mem_compl_iff, not_not, Metric.mem_closedBall, dist_zero_right]
      exact hn.trans (by exact_mod_cast hN)
  simpa using h1

theorem integrable_pow_mul_indicator (H : 𝓢(V, ℂ)) {S : Set V} (hS : MeasurableSet S) (k : ℕ) : Integrable fun ξ => ‖ξ‖ ^ k * ‖S.indicator H ξ‖ :=
  (H.integrable_pow_mul volume k).mono' ((by fun_prop : Continuous fun ξ : V => ‖ξ‖ ^ k).aestronglyMeasurable.mul
    (H.continuous.aestronglyMeasurable.indicator hS).norm) (ae_of_all _ fun ξ => by
      rw [norm_mul, norm_norm, norm_pow, norm_norm]
      exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (by positivity))

theorem norm_iteratedFDeriv_fourier_indicator_le (H : 𝓢(V, ℂ)) {S : Set V} (hS : MeasurableSet S) (k : ℕ) (x : V) :
    ContDiff ℝ ∞ (𝓕 (S.indicator H)) ∧ ‖iteratedFDeriv ℝ k (𝓕 (S.indicator H)) x‖ ≤ (2 * Real.pi * ‖innerSL ℝ (E := V)‖) ^ k * ∫ ξ, ‖ξ‖ ^ k * ‖S.indicator H ξ‖ := by
  have h1 : ∀ n : ℕ, (n : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable fun ξ => ‖ξ‖ ^ n * ‖S.indicator H ξ‖ := fun n _ => integrable_pow_mul_indicator H hS n
  refine ⟨Real.contDiff_fourier h1, ?_⟩
  rw [Real.iteratedFDeriv_fourier h1 (H.continuous.aestronglyMeasurable.indicator hS) le_top, Real.fourier_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h1 k le_top).const_mul _) (ae_of_all _ fun ξ => ?_)
  rw [Circle.norm_smul]
  exact (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans_eq (by ring)

theorem integrable_exp_mul {h : V → ℂ} (hi : Integrable h) (x : V) :
    Integrable fun ξ => Complex.exp (((-(2 * Real.pi) * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) * h ξ :=
  hi.norm.mono' ((by fun_prop : Continuous fun ξ : V => Complex.exp (((-(2 * Real.pi) * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.mul hi.1)
    (ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

theorem fourier_eq_integral (h : V → ℂ) (x : V) : 𝓕 h x = ∫ ξ, Complex.exp (((-(2 * Real.pi) * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) * h ξ := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [smul_eq_mul, neg_mul]

/-- the real part of the Fourier integral over a ball -/
theorem isBandLimited_re {h : V → ℂ} (hm : Measurable h) (hi : Integrable h) {B N : ℝ} (hB : 0 < B) (hhB : ∀ ξ, ‖h ξ‖ ≤ B)
    (h0 : ∀ ξ, ξ ∉ Metric.closedBall (0 : V) N → h ξ = 0) : IsBandLimited fun x => (𝓕 h x).re := by
  refine ⟨fun ξ => (h ξ + (starRingEnd ℂ) (h (-ξ))) / 2, B, N, ?_, hB, fun ξ => ?_, fun ξ hξ => ?_, fun x => ?_⟩
  · exact (hm.add (Complex.continuous_conj.measurable.comp (hm.comp measurable_neg))).div_const 2
  · rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]; linarith [hhB ξ, hhB (-ξ)]
  · beta_reduce
    rw [h0 ξ hξ, h0 (-ξ) (by simpa using hξ), map_zero, add_zero, zero_div]
  · have hi' : Integrable fun ξ => (starRingEnd ℂ) (h (-ξ)) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hi.comp_neg
    have e1 : (starRingEnd ℂ) (𝓕 h x) = ∫ ξ, Complex.exp (((-(2 * Real.pi) * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) (h (-ξ)) := by
      rw [fourier_eq_integral, ← integral_conj, ← integral_neg_eq_self]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
      congr 2; push_cast; ring
    have e2 : ((𝓕 h x).re : ℂ) = (𝓕 h x + (starRingEnd ℂ) (𝓕 h x)) / 2 := by rw [Complex.add_conj]; push_cast; ring
    rw [e2, e1, fourier_eq_integral, ← integral_add (integrable_exp_mul hi x) (integrable_exp_mul hi' x), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun ξ => by simp only; ring)

/-- **the cutoff in frequency** -/
theorem exists_band_limited {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ G : ℕ → V → ℝ, (∀ N, ContDiff ℝ ∞ (G N) ∧ IsBandLimited (G N)) ∧ SmallJets atTop fun N x => G N x - g x := by
  have hgC : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have hgc' : HasCompactSupport fun x => (g x : ℂ) := hgc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  set S : 𝓢(V, ℂ) := hgc'.toSchwartzMap hgC
  set H : 𝓢(V, ℂ) := 𝓕⁻ S
  have hH : ∀ x, 𝓕 (H : V → ℂ) x = g x := fun x => by
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]; rfl
  let b : ℕ → Set V := fun N => Metric.closedBall (0 : V) N
  have hb : ∀ N, MeasurableSet (b N) := fun N => Metric.isClosed_closedBall.measurableSet
  have hi : ∀ {T : Set V}, MeasurableSet T → Integrable (T.indicator H) := fun hT => H.integrable.indicator hT
  have hsplit : ∀ N x, 𝓕 ((b N).indicator H) x - g x = -𝓕 ((b N)ᶜ.indicator H) x := fun N x => by
    have h1 : 𝓕 (H : V → ℂ) x = 𝓕 ((b N).indicator H) x + 𝓕 ((b N)ᶜ.indicator H) x := by
      rw [fourier_eq_integral, fourier_eq_integral, fourier_eq_integral, ← integral_add (integrable_exp_mul (hi (hb N)) x) (integrable_exp_mul (hi (hb N).compl) x)]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [← mul_add]
      rw [← Pi.add_apply, indicator_self_add_compl]
    rw [← hH, h1]; ring
  refine ⟨fun N x => (𝓕 ((b N).indicator H) x).re, fun N => ⟨?_, ?_⟩, .of_forall fun j δ hδ => ?_⟩
  · exact Complex.reCLM.contDiff.comp (norm_iteratedFDeriv_fourier_indicator_le H (hb N) 0 0).1
  · obtain ⟨B, hB, hB'⟩ := H.decay 0 0
    refine isBandLimited_re (H.continuous.measurable.indicator (hb N)) (hi (hb N)) hB (fun ξ => (norm_indicator_le_norm_self _ _).trans ?_) (N := N)
      fun ξ hξ => indicator_of_notMem hξ _
    simpa using hB' ξ
  · have h1 := (tendsto_tail_moment H j).const_mul ((2 * Real.pi * ‖innerSL ℝ (E := V)‖) ^ j)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iic_mem_nhds hδ)] with N hN x
    have h2 := norm_iteratedFDeriv_fourier_indicator_le H (hb N).compl j x
    have e : (fun x => (𝓕 ((b N).indicator H) x).re - g x) = (-Complex.reCLM) ∘ 𝓕 ((b N)ᶜ.indicator H) := funext fun x => by
      have := congrArg Complex.re (hsplit N x)
      simpa using this
    rw [e]
    refine ((-Complex.reCLM).norm_iteratedFDeriv_comp_left (h2.1.of_le (by exact_mod_cast le_top)).contDiffAt le_rfl).trans ?_
    rw [norm_neg, Complex.reCLM_norm, one_mul]
    exact h2.2.trans hN

/-- one plus a band-limited function, bounded below, is a factor in the sense of l. 6150; the argument is rescaled -/
theorem isFactor_of_bandLimited {G : V → ℝ} (hG : IsBandLimited G) {c₀ : ℝ} (hc₀ : 0 < c₀) (h : ∀ x, c₀ ≤ 1 + G x) {c : ℝ} (hc : 0 < c) :
    IsFactor fun w => 1 + G (c • w) := by
  classical
  refine ⟨⟨c₀, hc₀, fun w => h _⟩, ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨ENNReal.ofReal (1 + G 0) • Measure.dirac 0, fun _ => 1, 0, Measure.smul_finite _ ENNReal.ofReal_ne_top, measurable_const, fun _ => by simp, ?_, fun w => ?_⟩
    · have : (Metric.closedBall (0 : V) 0)ᶜ = ∅ := by ext x; simp [Subsingleton.elim x 0]
      rw [this, measure_empty]
    · have h1 := hc₀.le.trans (h 0)
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h1]
      beta_reduce
      rw [Subsingleton.elim (c • w) 0]
      simp
  · obtain ⟨k, B, N, hk, hB, hkB, hk0, hG⟩ := hG
    set r := 2 * Real.pi * c with hr
    have hr0 : 0 < r := by positivity
    let e : V ≃ₜ V := Homeomorph.smulOfNeZero (-r) (by linarith : -r ≠ 0)
    have he : ∀ ξ, e ξ = -r • ξ := fun ξ => rfl
    set μ : Measure V := volume.restrict (Metric.closedBall (0 : V) N) with hμ
    have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    let θ : V → ℂ := fun y => if y = 0 then 1 else k (e.symm y) / B
    have hθ : Measurable θ := Measurable.ite (measurableSet_singleton 0) measurable_const ((hk.comp e.symm.measurable).div_const _)
    have hθ1 : ∀ y, ‖θ y‖ ≤ 1 := fun y => by
      by_cases hy : y = 0
      · simp [θ, hy]
      · simp only [θ, hy, if_false]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le, div_le_one hB]; exact hkB _
    have hfin : IsFiniteMeasure (ENNReal.ofReal B • μ.map e) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine ⟨Measure.dirac 0 + ENNReal.ofReal B • μ.map e, θ, |r * N|, inferInstance, hθ, hθ1, ?_, fun w => ?_⟩
    · have hm : MeasurableSet (Metric.closedBall (0 : V) |r * N|)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
      rw [add_apply, smul_apply, Measure.map_apply e.measurable hm, Measure.dirac_apply' _ hm, indicator_of_notMem (by simp; positivity), hμ,
        Measure.restrict_apply (e.measurable hm)]
      have : e ⁻¹' (Metric.closedBall (0 : V) |r * N|)ᶜ ∩ Metric.closedBall 0 N = ∅ := by
        refine eq_empty_of_forall_notMem fun ξ hξ => hξ.1 ?_
        have h2 := hξ.2
        rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
        rw [he, norm_smul, norm_neg, Real.norm_of_nonneg hr0.le]
        exact (mul_le_mul_of_nonneg_left h2 hr0.le).trans (le_abs_self _)
      rw [this, measure_empty, smul_zero, add_zero]
    · have hF : Measurable fun x : V => Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x := (by fun_prop : Continuous fun x : V => Complex.exp (Complex.I * (⟪x, w⟫ : ℝ))).measurable.mul hθ
      have hF1 : ∀ x, ‖Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x‖ ≤ 1 := fun x => by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hθ1 x
      have hint : ∀ (m : Measure V) [IsFiniteMeasure m], Integrable (fun x : V => Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x) m := fun m _ =>
        Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hF1)
      rw [integral_add_measure (hint _) (hint _), integral_dirac, integral_smul_measure, ENNReal.toReal_ofReal hB.le, integral_map e.measurable.aemeasurable hF.aestronglyMeasurable]
      have h3 : ∫ ξ, Complex.exp (Complex.I * (⟪e ξ, w⟫ : ℝ)) * θ (e ξ) ∂μ = ∫ ξ in Metric.closedBall (0 : V) N, Complex.exp (((-(2 * Real.pi) * ⟪ξ, c • w⟫ : ℝ) : ℂ) * Complex.I) * k ξ / B := by
        have h4 : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by
          rw [hμ]; exact ae_restrict_of_ae (Measure.ae_ne volume 0)
        refine integral_congr_ae (h4.mono fun ξ hξ => ?_)
        have h5 : e ξ ≠ 0 := by rw [he]; exact smul_ne_zero (by linarith) hξ
        simp only [θ, h5, if_false, Homeomorph.symm_apply_apply]
        rw [he, inner_smul_left, inner_smul_right, hr, mul_div_assoc]
        congr 2; push_cast; simp; ring
      rw [h3, setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => by rw [hk0 ξ hξ, mul_zero, zero_div], integral_div, ← hG]
      simp [θ]
      field_simp

end SGF.Scaling
