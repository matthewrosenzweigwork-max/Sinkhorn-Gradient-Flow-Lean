module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Background.Jets
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # Smoothing of bounded functions by the Gaussian average

Support for Lemma 5.11 (manuscript, l. 7414–7580). All derivatives of `P h(x) = E h(αx + √s g)` are bounded by constants times `sup |h|`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- integration of `h` against the translates of a Schwartz kernel -/
def sconv (K : 𝓢(V, F)) (h : V → ℝ) (x : V) : F := ∫ y, h y • K (y - x)

theorem exists_kernel_bound (K : 𝓢(V, F)) : ∃ b : V → ℝ, Integrable b ∧ ∀ y t : V, ‖t‖ ≤ 1 → ‖K (y - t)‖ ≤ b y := by
  set n := Module.finrank ℝ V + 1
  set C := 2 ^ n * (Finset.Iic (n, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) K
  have h1 := fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) le_rfl le_rfl K x
  refine ⟨fun y => (2 ^ n * C) * (1 + ‖y‖) ^ (-(n : ℝ)), (integrable_one_add_norm (by simp [n])).const_mul _, fun y t ht => ?_⟩
  have h2 := h1 (y - t)
  rw [norm_iteratedFDeriv_zero] at h2
  have h3 : 1 + ‖y‖ ≤ 2 * (1 + ‖y - t‖) := by
    have := norm_add_le (y - t) t
    rw [sub_add_cancel] at this
    linarith [norm_nonneg (y - t)]
  have h4 : (1 + ‖y‖) ^ n ≤ 2 ^ n * (1 + ‖y - t‖) ^ n := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3 n
  beta_reduce
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖K (y - t)‖ * (1 + ‖y‖) ^ n ≤ ‖K (y - t)‖ * (2 ^ n * (1 + ‖y - t‖) ^ n) := by gcongr
    _ = 2 ^ n * ((1 + ‖y - t‖) ^ n * ‖K (y - t)‖) := by ring
    _ ≤ 2 ^ n * C := by gcongr

theorem hasFDerivAt_sconv (K : 𝓢(V, F)) {h : V → ℝ} (hm : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (x₀ : V) :
    HasFDerivAt (sconv K h) (sconv (-SchwartzMap.fderivCLM ℝ V F K) h x₀) x₀ := by
  obtain ⟨b, hb, hb'⟩ := exists_kernel_bound (SchwartzMap.fderivCLM ℝ V F K)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hs : ∀ (G : Type _) [NormedAddCommGroup G] [NormedSpace ℝ G] (K : 𝓢(V, G)) x, AEStronglyMeasurable (fun y => h y • K (y - x)) volume := by
    intro G _ _ K x
    exact hm.aestronglyMeasurable.smul (K.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x y => h y • (-SchwartzMap.fderivCLM ℝ V F K) (y - x))
    (bound := fun y => M * b (y - x₀)) (Metric.ball_mem_nhds x₀ one_pos)
    (.of_forall fun x => hs _ K x) ?_ (hs _ _ _) (ae_of_all _ fun y x hx => ?_) ((hb.comp_sub_right x₀).const_mul M) (ae_of_all _ fun y x _ => ?_)
  · refine (K.integrable.comp_sub_right x₀).norm.const_mul M |>.mono' (hs _ K x₀) (ae_of_all _ fun y => ?_)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  · have h1 := hb' (y - x₀) (x - x₀) (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx).le)
    rw [sub_sub_sub_cancel_right] at h1
    rw [norm_smul, neg_apply, norm_neg]
    exact mul_le_mul (hM y) h1 (norm_nonneg _) hM0
  · have h1 := ((K.hasFDerivAt (y - x)).comp x ((hasFDerivAt_id x).const_sub y)).const_smul (h y)
    refine h1.congr_fderiv ?_
    ext v
    simp

theorem fderiv_sconv (K : 𝓢(V, F)) {h : V → ℝ} (hm : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) :
    fderiv ℝ (sconv K h) = sconv (-SchwartzMap.fderivCLM ℝ V F K) h := funext fun x => (hasFDerivAt_sconv K hm hM x).fderiv

theorem norm_sconv_le (K : 𝓢(V, F)) {h : V → ℝ} {M : ℝ} (hM : ∀ x, |h x| ≤ M) (x : V) : ‖sconv K h x‖ ≤ M * ∫ y, ‖K y‖ := by
  rw [← integral_sub_right_eq_self _ x, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((K.integrable.comp_sub_right x).norm.const_mul M) (ae_of_all _ fun y => ?_)
  rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)

theorem exists_sconv_bound (k : ℕ) : ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : 𝓢(V, F)), ∃ C ≥ 0, ∀ (h : V → ℝ) (M : ℝ), Measurable h → (∀ x, |h x| ≤ M) →
    ContDiff ℝ k (sconv K h) ∧ ∀ x, ‖iteratedFDeriv ℝ k (sconv K h) x‖ ≤ C * M := by
  induction k with
  | zero =>
    intro F _ _ K
    refine ⟨∫ y, ‖K y‖, by positivity, fun h M hm hM => ⟨?_, fun x => ?_⟩⟩
    · exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hasFDerivAt_sconv K hm hM x).continuousAt)
    · rw [norm_iteratedFDeriv_zero, mul_comm]; exact norm_sconv_le K hM x
  | succ k ih =>
    intro F _ _ K
    obtain ⟨C, hC, h1⟩ := ih (-SchwartzMap.fderivCLM ℝ V F K)
    refine ⟨C, hC, fun h M hm hM => ⟨?_, fun x => ?_⟩⟩
    · have h2 := (h1 h M hm hM).1
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      exact ⟨fun x => (hasFDerivAt_sconv K hm hM x).differentiableAt, by simp, by rwa [fderiv_sconv K hm hM]⟩
    · rw [← norm_iteratedFDeriv_fderiv, fderiv_sconv K hm hM]
      exact (h1 h M hm hM).2 x

/-- the Gaussian average is an integral against a Schwartz kernel -/
theorem exists_heat_kernel {s : ℝ} (hs : 0 < s) : ∃ K : 𝓢(V, ℝ), ∀ h : V → ℝ, heat s h = sconv K h := by
  have hb : 0 < (((2 * s)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  set c := (2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) with hc
  have hr : 0 < √s := Real.sqrt_pos.2 hs
  refine ⟨(c * (√s ^ Module.finrank ℝ V)⁻¹) • (SchwartzMap.gaussian hb).postcompCLM Complex.reCLM, fun h => funext fun x => ?_⟩
  have h1 : ∀ z : V, ENNReal.ofReal (c * Real.exp (-‖z‖ ^ 2 / 2)) = ((c * Real.exp (-‖z‖ ^ 2 / 2)).toNNReal : ℝ≥0∞) := fun z => rfl
  rw [heat, Probability.stdGaussian_eq_withDensity_norm V]
  simp only [← hc, h1]
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  have e1 : ∀ z : V, (c * Real.exp (-‖z‖ ^ 2 / 2)).toNNReal • h (x + √s • z) = (fun w : V => c * Real.exp (-‖w‖ ^ 2 / (2 * s)) * h (x + w)) (√s • z) := fun z => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]
    simp only [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, Real.sq_sqrt hs.le]
    congr 3; field_simp
  rw [integral_congr_ae (ae_of_all _ e1), Measure.integral_comp_smul_of_nonneg _ (fun w : V => c * Real.exp (-‖w‖ ^ 2 / (2 * s)) * h (x + w)) _ (hR := hr.le),
    ← integral_sub_right_eq_self _ x, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_apply, SchwartzMap.postcompCLM_apply, SchwartzMap.coe_gaussian_ofReal, Complex.reCLM_apply, Complex.ofReal_re, smul_eq_mul, add_sub_cancel]
  rw [show -((2 * s)⁻¹ * ‖y - x‖ ^ 2) = -‖y - x‖ ^ 2 / (2 * s) by field_simp]
  ring

/-- `P h(x) = E h(αx + √s g)` -/
def avg (α s : ℝ) (h : V → ℝ) (x : V) : ℝ := heat s h (α • x)

/-- **smoothing**: the derivatives of `P h` are bounded by `sup |h|` -/
theorem exists_avg_bound (α : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) : ∃ C ≥ 0, ∀ (h : V → ℝ) (M : ℝ), Measurable h → (∀ x, |h x| ≤ M) →
    ContDiff ℝ ∞ (avg α s h) ∧ ∀ x, ‖iteratedFDeriv ℝ k (avg α s h) x‖ ≤ C * M := by
  obtain ⟨K, hK⟩ := exists_heat_kernel (V := V) hs
  obtain ⟨C, hC, h1⟩ := exists_sconv_bound k K
  have e : ∀ h, avg α s h = sconv K h ∘ (α • ContinuousLinearMap.id ℝ V) := fun h => by funext x; simp [avg, hK]
  refine ⟨‖α • ContinuousLinearMap.id ℝ V‖ ^ k * C, by positivity, fun h M hm hM => ?_⟩
  have hsm : ContDiff ℝ ∞ (sconv K h) := contDiff_infty.2 fun n => by
    obtain ⟨_, _, h2⟩ := exists_sconv_bound n K
    exact (h2 h M hm hM).1
  refine ⟨by rw [e]; exact hsm.comp (ContinuousLinearMap.contDiff _), fun x => ?_⟩
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hsm x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left ((h1 h M hm hM).2 _) (by positivity)

end SGF.Scaling
