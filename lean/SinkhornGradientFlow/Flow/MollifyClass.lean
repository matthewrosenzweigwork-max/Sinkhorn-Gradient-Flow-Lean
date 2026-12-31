module
public import SinkhornGradientFlow.Dense.Class
import SinkhornGradientFlow.Flow.ParamIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Mollification in the classes of potentials

Manuscript, l. 10329–10346: a potential of class `C^l` with curvature between `m` and `L` is approximated, locally with all derivatives
through order `l`, by smooth potentials with the same curvature bounds. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Convolution
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}

/-- potentials of class `C^k` with curvature between `m` and `L` -/
def IsClassOf (k : ℕ∞) (m L : ℝ) (U : V → ℝ) : Prop := ContDiff ℝ k U ∧ HessianGE m U ∧ HessianLE L U

theorem isClassOf_top {U : V → ℝ} : IsClassOf ⊤ m L U ↔ IsClass m L U := Iff.rfl

/-- **mollification in the class** -/
theorem IsClassOf.exists_near {l : ℕ} (hl : 2 ≤ l) {U : V → ℝ} (hU : IsClassOf l m L U) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U' : V → ℝ, IsClass m L U' ∧ Near R δ l U' U := by
  obtain ⟨cU, h1, h2⟩ := hU
  have cU : ContDiff ℝ l U := cU
  have cD : ∀ i ≤ l, Continuous (iteratedFDeriv ℝ i U) := fun i hi => cU.continuous_iteratedFDeriv (by exact_mod_cast hi)
  -- the radius of the mollifier
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i ≤ l, ∀ x z : V, ‖x‖ ≤ R → ‖z‖ ≤ r → ‖iteratedFDeriv ℝ i U (x - z) - iteratedFDeriv ℝ i U x‖ ≤ δ := by
    have h3 : ∀ i ∈ Iic l, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x z : V, ‖x‖ ≤ R → ‖z‖ ≤ r → ‖iteratedFDeriv ℝ i U (x - z) - iteratedFDeriv ℝ i U x‖ ≤ δ := fun i hi => by
      have h4 := (isCompact_closedBall (0 : V) (R + 1)).uniformContinuousOn_of_continuous (cD i hi).continuousOn
      obtain ⟨ρ, hρ, h5⟩ := Metric.uniformContinuousOn_iff.1 h4 δ hδ
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hρ one_pos))] with r hr x z hx hz
      have hz' := hz.trans_lt hr
      rw [← dist_eq_norm]
      refine (h5 _ (mem_closedBall_zero_iff.2 ?_) _ (mem_closedBall_zero_iff.2 (by linarith)) ?_).le
      · exact (norm_sub_le _ _).trans (by linarith [min_le_right ρ 1])
      · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz'.trans_le (min_le_left _ _)
    have h7 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have h8 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
    obtain ⟨r, h4, h5, h6⟩ := (((eventually_all_finite (finite_Iic l)).2 h3).and (h7.and h8)).exists
    exact ⟨r, h5, h6, h4⟩
  let φ : ContDiffBump (0 : V) := ⟨r / 2, r, by positivity, by linarith⟩
  set χ : V → ℝ := φ.normed volume with hχ
  have cχ : ContDiff ℝ ∞ χ := φ.contDiff_normed
  have χ0 : ∀ z, 0 ≤ χ z := φ.nonneg_normed
  set μ : Measure V := volume.withDensity fun z => ENNReal.ofReal (χ z) with hμ
  have iχ : Integrable χ := φ.integrable_normed
  have pμ : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal iχ (ae_of_all _ χ0), φ.integral_normed, ENNReal.ofReal_one]⟩
  have hae : ∀ᵐ z ∂μ, ‖z‖ ≤ r := by
    rw [hμ, ae_withDensity_iff cχ.continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun z hz => ?_
    by_contra hcon
    refine hz (ENNReal.ofReal_eq_zero.2 (le_of_eq ?_))
    by_contra hne
    have : z ∈ Function.support χ := hne
    rw [hχ, φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
    exact hcon this.le
  have hμi (g : V → ℝ) : ∫ z, g z ∂μ = ∫ z, χ z * g z := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul cχ.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (χ0 _), smul_eq_mul]
  -- the derivatives of the mollification
  have hD (i : ℕ) (z x : V) : iteratedFDeriv ℝ i (fun x => U (x - z)) x = iteratedFDeriv ℝ i U (x - z) := by rw [iteratedFDeriv_comp_sub]
  have hbd : ∀ i ≤ l, ∀ x₀, ∃ K : ℝ, ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball x₀ 1, ‖iteratedFDeriv ℝ i U (x - z)‖ ≤ K := fun i hi x₀ => by
    obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ 2).exists_bound_of_continuousOn (cD i hi).continuousOn
    refine ⟨K, hae.mono fun z hz x hx => hK _ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_right_comm]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨-, j2⟩ := jets_integral (μ := μ) (H := fun x z => U (x - z)) (l := l) (fun z => cU.comp (contDiff_id.sub contDiff_const))
    (fun i hi x => by simp only [hD]; exact ((cD i hi).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun i hi x₀ => by
      obtain ⟨K, hK⟩ := hbd i hi x₀
      exact ⟨fun _ => K, integrable_const _, by simpa only [hD] using hK⟩)
  simp only [hD] at j2
  have hint : ∀ i ≤ l, ∀ x, Integrable (fun z => iteratedFDeriv ℝ i U (x - z)) μ := fun i hi x => by
    obtain ⟨K, hK⟩ := hbd i hi x
    exact Integrable.of_bound ((cD i hi).comp (continuous_const.sub continuous_id)).aestronglyMeasurable K (hK.mono fun z hz => hz x (Metric.mem_ball_self one_pos))
  have hsm : ContDiff ℝ ∞ fun x => ∫ z, U (x - z) ∂μ := by
    have h3 : (fun x => ∫ z, U (x - z) ∂μ) = χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U := funext fun x => by
      rw [hμi, convolution_def]; rfl
    rw [h3]
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _ cχ cU.continuous.locallyIntegrable
  have hq (x v : V) : iteratedFDeriv ℝ 2 (fun x => ∫ z, U (x - z) ∂μ) x ![v, v] = ∫ z, iteratedFDeriv ℝ 2 U (x - z) ![v, v] ∂μ := by
    rw [j2 2 hl x, ContinuousMultilinearMap.integral_apply (hint 2 hl x)]
  have hqi (x v : V) : Integrable (fun z => iteratedFDeriv ℝ 2 U (x - z) ![v, v]) μ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) ℝ ![v, v]).integrable_comp (hint 2 hl x)
  refine ⟨fun x => ∫ z, U (x - z) ∂μ, ⟨hsm, fun x v => ?_, fun x v => ?_⟩, fun i hi x hx => ?_⟩
  · rw [hq]
    have := integral_mono (integrable_const (m * ‖v‖ ^ 2)) (hqi x v) fun z => h1 (x - z) v
    simpa using this
  · rw [hq]
    have := integral_mono (hqi x v) (integrable_const (L * ‖v‖ ^ 2)) fun z => h2 (x - z) v
    simpa using this
  · rw [j2 i hi x]
    have e : ∫ z, iteratedFDeriv ℝ i U (x - z) ∂μ - iteratedFDeriv ℝ i U x = ∫ z, (iteratedFDeriv ℝ i U (x - z) - iteratedFDeriv ℝ i U x) ∂μ := by
      rw [integral_sub (hint i hi x) (integrable_const _)]; simp
    rw [e]
    refine (norm_integral_le_of_norm_le_const (C := δ) (hae.mono fun z hz => hr i hi x z hx hz)).trans (by simp)

end SGF
