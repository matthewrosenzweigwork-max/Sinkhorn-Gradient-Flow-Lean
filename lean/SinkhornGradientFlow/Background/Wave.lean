module
public import SinkhornGradientFlow.Defs.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Superpositions of plane waves

Support for Proposition 5.5 (manuscript, Section 5.4). All band-limited functions of the proof are integrals
`y ↦ ∫ e^{i S(ω)·y} C(ω) dM(ω)`. Such a function is real analytic, and its `n`-th derivative is at most
`∫ |S|^n |C| dM`. The proof integrates the exponential series, as `TauCeti.Analysis.Analytic.ExponentialIntegral` does
for real exponents. -/

@[expose] public section
open MeasureTheory Filter Topology Set Complex ContinuousMultilinearMap
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type} [MeasurableSpace Ω]
  {M : Measure Ω} {S : Ω → V} {C : Ω → ℂ}

/-- a superposition of plane waves with frequencies `S ω` and amplitudes `C ω` -/
def wave (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : ℂ := ∫ ω, cexp (I * ⟪S ω, y⟫) * C ω ∂M

/-- the linear functional `y ↦ i s·y` -/
def waveForm (s : V) : V →L[ℝ] ℂ := I • (ofRealCLM.comp (innerSL ℝ s))

theorem waveForm_apply (s y : V) : waveForm s y = I * ⟪s, y⟫ := by simp [waveForm]

theorem norm_waveForm_le (s : V) : ‖waveForm s‖ ≤ ‖s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [waveForm_apply, norm_mul, norm_I, one_mul, norm_real]; exact norm_inner_le_norm _ _

theorem continuous_waveForm : Continuous (waveForm : V → V →L[ℝ] ℂ) := by
  unfold waveForm
  exact ((ContinuousLinearMap.compL ℝ V ℝ ℂ ofRealCLM).continuous.comp (innerSL ℝ (E := V)).continuous).const_smul I

/-- the integrand of a coefficient of the power series -/
def waveTerm (S : Ω → V) (C : Ω → ℂ) (y : V) (n : ℕ) (ω : Ω) : V [×n]→L[ℝ] ℂ :=
  (cexp (I * ⟪S ω, y⟫) * C ω) • (NormedSpace.expSeries ℝ ℂ n).compContinuousLinearMap fun _ ↦ waveForm (S ω)

/-- the power series of a superposition of plane waves -/
def waveSeries (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) (y : V) : FormalMultilinearSeries ℝ V ℂ :=
  fun n ↦ ∫ ω, waveTerm S C y n ω ∂M

private theorem norm_cexp_inner (s y : V) : ‖cexp (I * ⟪s, y⟫)‖ = 1 := by
  rw [mul_comm]; exact norm_exp_ofReal_mul_I _

private theorem aestronglyMeasurable_waveTerm (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (y : V) (n : ℕ) : AEStronglyMeasurable (waveTerm S C y n) M := by
  let L := compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin n ↦ V) (fun _ ↦ ℂ) ℂ
  have hc : Continuous fun s : V ↦ (NormedSpace.expSeries ℝ ℂ n).compContinuousLinearMap fun _ ↦ waveForm s := by
    have h := L.cont.comp (continuous_pi fun _ ↦ continuous_waveForm (V := V))
    exact h.clm_apply (continuous_const (y := NormedSpace.expSeries ℝ ℂ n))
  have he : Continuous fun s : V => cexp (I * ⟪s, y⟫) := by fun_prop
  exact ((he.comp_aestronglyMeasurable hS).mul hC).smul (hc.comp_aestronglyMeasurable hS)

private theorem norm_waveTerm_le (y : V) (n : ℕ) (ω : Ω) :
    ‖waveTerm S C y n ω‖ ≤ ‖S ω‖ ^ n / n ! * ‖C ω‖ := by
  have hn : ‖NormedSpace.expSeries ℝ ℂ n‖ = ((n ! : ℕ) : ℝ)⁻¹ := by
    simp [NormedSpace.expSeries, norm_smul]
  rw [waveTerm, norm_smul, norm_mul, norm_cexp_inner, one_mul, mul_comm]
  gcongr
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  rw [hn, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_eq_inv_mul]
  gcongr
  exact norm_waveForm_le _

private theorem integrable_waveTerm (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) (y : V) (n : ℕ) : Integrable (waveTerm S C y n) M :=
  h.mono' (aestronglyMeasurable_waveTerm hS hC y n) (ae_of_all _ fun ω => (norm_waveTerm_le y n ω).trans (by
    gcongr; exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) n))

/-- a superposition of plane waves with an exponential moment is the sum of its power series on unit balls -/
theorem hasFPowerSeriesOnBall_wave (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) (y : V) :
    HasFPowerSeriesOnBall (wave M S C) (waveSeries M S C y) y 1 := by
  have hb : ∀ n ω, ‖waveTerm S C y n ω‖ ≤ Real.exp ‖S ω‖ * ‖C ω‖ := fun n ω =>
    (norm_waveTerm_le y n ω).trans (by gcongr; exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) n)
  refine ⟨?_, one_pos, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (∫ ω, Real.exp ‖S ω‖ * ‖C ω‖ ∂M) (r := 1) fun n ↦ ?_
    rw [NNReal.coe_one, one_pow, mul_one]
    exact norm_integral_le_of_norm_le h (ae_of_all _ (hb n))
  · intro v hv
    have hv' : ‖v‖ ≤ 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hv; exact hv.le
    have hs (ω : Ω) : HasSum (fun n : ℕ ↦ ‖S ω‖ ^ n / n ! * ‖C ω‖) (Real.exp ‖S ω‖ * ‖C ω‖) := by
      have := (NormedSpace.expSeries_div_hasSum_exp ‖S ω‖).mul_right ‖C ω‖
      rwa [← Real.exp_eq_exp_ℝ] at this
    have hl := hasSum_integral_of_dominated_convergence (fun (n : ℕ) ω => ‖S ω‖ ^ n / n ! * ‖C ω‖)
      (F := fun n ω => waveTerm S C y n ω fun _ => v) (f := fun ω => cexp (I * ⟪S ω, y + v⟫) * C ω) (μ := M)
      (fun n ↦ (ContinuousMultilinearMap.apply ℝ _ ℂ (fun _ : Fin n ↦ v)).continuous
        |>.comp_aestronglyMeasurable (aestronglyMeasurable_waveTerm hS hC y n))
      (fun n ↦ ae_of_all _ fun ω => ((waveTerm S C y n ω).le_opNorm _).trans (by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv')).trans
          (norm_waveTerm_le y n ω)))
      (ae_of_all _ fun ω ↦ (hs ω).summable) (by simpa only [funext fun ω ↦ (hs ω).tsum_eq] using h)
      (ae_of_all _ fun ω ↦ by
        have := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (waveForm (S ω) v)).mul_left (cexp (I * ⟪S ω, y⟫) * C ω)
        rw [← Complex.exp_eq_exp_ℂ, waveForm_apply] at this
        have e : cexp (I * ⟪S ω, y + v⟫) * C ω = cexp (I * ⟪S ω, y⟫) * C ω * cexp (I * ⟪S ω, v⟫) := by
          rw [inner_add_right, ofReal_add, mul_add, Complex.exp_add]; ring
        rw [e]
        refine this.congr_fun fun n => ?_
        rw [waveTerm, ContinuousMultilinearMap.smul_apply, compContinuousLinearMap_apply, waveForm_apply, smul_eq_mul])
    simpa only [waveSeries, wave, ContinuousMultilinearMap.integral_apply (integrable_waveTerm hS hC h y _)] using hl

theorem analyticOnNhd_wave (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) : AnalyticOnNhd ℝ (wave M S C) univ :=
  fun y _ => (hasFPowerSeriesOnBall_wave hS hC h y).analyticAt

theorem contDiff_wave (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) {n : WithTop ℕ∞} : ContDiff ℝ n (wave M S C) :=
  (analyticOnNhd_wave hS hC h).contDiff

/-- the `n`-th derivative of a superposition of plane waves is at most `∫ |S|^n |C| dM` -/
theorem norm_iteratedFDeriv_wave_le (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) (n : ℕ) (y : V) :
    ‖iteratedFDeriv ℝ n (wave M S C) y‖ ≤ ∫ ω, ‖S ω‖ ^ n * ‖C ω‖ ∂M := by
  have hI : Integrable (fun ω => ‖S ω‖ ^ n / n ! * ‖C ω‖) M :=
    h.mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr; exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) n)
  have h1 : ‖waveSeries M S C y n‖ ≤ ∫ ω, ‖S ω‖ ^ n / n ! * ‖C ω‖ ∂M :=
    norm_integral_le_of_norm_le hI (ae_of_all _ fun ω => norm_waveTerm_le y n ω)
  have h2 : (n ! : ℝ) * ∫ ω, ‖S ω‖ ^ n / n ! * ‖C ω‖ ∂M = ∫ ω, ‖S ω‖ ^ n * ‖C ω‖ ∂M := by
    rw [← integral_const_mul]; congr 1; funext ω; field_simp
  have h0 : 0 ≤ ∫ ω, ‖S ω‖ ^ n / n ! * ‖C ω‖ ∂M := integral_nonneg fun ω => by positivity
  rw [← h2]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [(hasFPowerSeriesOnBall_wave hS hC h y).iteratedFDeriv_eq_sum_of_completeSpace]
  have key : ∀ σ : Equiv.Perm (Fin n), ‖waveSeries M S C y n (fun i => v (σ i))‖ ≤
      (∫ ω, ‖S ω‖ ^ n / n ! * ‖C ω‖ ∂M) * ∏ i, ‖v i‖ := fun σ => by
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Equiv.prod_comp σ fun i => ‖v i‖]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => key σ).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring
end SGF
