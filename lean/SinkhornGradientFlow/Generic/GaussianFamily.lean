module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Flow.Isometry
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Generic.StrictPush
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Flow.GaussianDiagonal
import SinkhornGradientFlow.Flow.GaussianConcave
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Ranges.Choice
import SinkhornGradientFlow.Background.BackgroundMain

/-! # Targets with strict finite equilibria near a Gaussian law

L. 7374–7395: Proposition 5.5 with `u = 1`, for a general precision matrix after a rotation. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
section push
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {p b : PTwo V} {v : V → ℝ} (T : V ≃ᵃⁱ[ℝ] W)

theorem map_withDensity_isometry (μ : Measure V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    (μ.withDensity F).map T = (μ.map T).withDensity fun y => F (T.symm y) := by
  have hT : Measurable T := T.continuous.measurable
  ext S hS
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS,
    setLIntegral_map hS (f := fun y => F (T.symm y)) (hF.comp T.symm.continuous.measurable) hT]
  simp only [T.symm_apply_apply]

theorem HasAnalyticDensity.mapIso (h : HasAnalyticDensity p.meas) : HasAnalyticDensity (PTwo.mapIso T p).meas := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  refine ⟨fun y => ρ (T.symm y), fun y _ => (h1 _ (mem_univ _)).comp ?_, fun y => h2 _, ?_⟩
  · have e : (T.symm : W → V) = fun y => T.symm.linearIsometryEquiv y + T.symm 0 := funext (isometry_apply T.symm)
    rw [e]
    exact ((T.symm.linearIsometryEquiv.toContinuousLinearEquiv : W →L[ℝ] V).analyticAt y).add analyticAt_const
  · have hρ : Continuous ρ := continuous_iff_continuousAt.2 fun x => (h1 x (mem_univ _)).continuousAt
    rw [PTwo.mapIso_meas, h3, map_withDensity_isometry T _ (by fun_prop), T.measurePreserving.map_eq]

theorem HasLogRatio.mapIso (h : HasLogRatio p b v) : HasLogRatio (PTwo.mapIso T p) (PTwo.mapIso T b) fun y => v (T.symm y) := by
  have hv := h.1.continuous
  refine ⟨h.1.comp (contDiff_isometry T.symm), ?_⟩
  rw [PTwo.mapIso_meas, PTwo.mapIso_meas, h.2, map_withDensity_isometry T _ (by fun_prop)]

theorem isGaussian_mapIso (h : IsGaussian p.meas) : IsGaussian (PTwo.mapIso T p).meas := by
  have e : (T : V → W) = (fun y => y + T 0) ∘ (T.linearIsometryEquiv.toContinuousLinearEquiv : V →L[ℝ] W) := funext (isometry_apply T)
  rw [PTwo.mapIso_meas, e, ← Measure.map_map (by fun_prop) (by fun_prop)]
  infer_instance

theorem norm_iteratedFDeriv_comp_isometry_symm (k : ℕ) (y : W) :
    ‖iteratedFDeriv ℝ k (fun y => v (T.symm y)) y‖ = ‖iteratedFDeriv ℝ k v (T.symm y)‖ := by
  have e : (fun y => v (T.symm y)) = (fun x => v (x + T.symm 0)) ∘ T.symm.linearIsometryEquiv := funext fun y => congrArg v (isometry_apply T.symm y)
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_right, ← isometry_apply]
end push

/-- the solution `α` of `(1-α²)/α = c` -/
theorem exists_alpha {c : ℝ} (hc : 0 < c) : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ c = (1 - α ^ 2) / α := by
  set r := √(c ^ 2 + 4)
  have hr : r ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h1 : c < r := by nlinarith
  have h2 : r < c + 2 := by nlinarith
  refine ⟨(r - c) / 2, by linarith, by linarith, ?_⟩
  rw [eq_div_iff (by linarith)]
  nlinarith

theorem isFactor_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    IsFactor fun _ : V => (1 : ℝ) := by
  refine ⟨⟨1, one_pos, fun _ => le_rfl⟩, Measure.dirac 0, fun _ => 1, 0, inferInstance, measurable_const, fun _ => by simp, ?_, fun w => ?_⟩
  · rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]; simp
  · rw [integral_dirac]; simp

/-- **the targets of Theorem 2.6**: at `γ_Λ`, for a cubature that is admissible at `ε λ_max` -/
theorem exists_gaussian_family {d : ℕ} [NeZero d] (ε : Coeff) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) {a : ℝ}
    (ha : ∀ μ ∈ spectrum ℝ Λ, ε.1 * μ ≤ a) {γ : PTwo (E d)} (hγ : γ.meas = multivariateGaussian 0 Λ⁻¹)
    (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False)
    (hrange : ∀ β : ℝ, 0 < β → (1 - β ^ 2) / β ≤ a → n₀ / β ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v : ℝ → E d → ℝ), (∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧
        HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) γ (v a)) ∧
      (∀ j : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ j (v a) x‖ ≤ δ) ∧
      Tendsto s (𝓝[>] 0) (𝓝 γ) := by
  obtain ⟨T, β, hβ, hsp, hT⟩ := exists_mapIso_gaussian_eq_diagonal hΛ.inv hγ
  have hlam : ∀ i, 0 < (β i)⁻¹ ∧ (β i)⁻¹ ∈ spectrum ℝ Λ := fun i => by
    refine ⟨inv_pos.2 (hβ i), ?_⟩
    have h1 : β i ∈ spectrum ℝ Λ⁻¹ := hsp ▸ mem_range_self i
    have hu : IsUnit Λ := hΛ.isUnit
    have h2 : Λ⁻¹ = ((hu.unit⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.coe_units_inv]; rfl
    rw [h2] at h1
    have h3 := (spectrum.inv_mem_iff (r := Units.mk0 (β i)⁻¹ (inv_ne_zero (hβ i).ne')) (a := hu.unit)).2 (by simpa using h1)
    simpa using h3
  choose α hα0 hα1 hαe using fun i => exists_alpha (mul_pos ε.2 (hlam i).1)
  have hb : IsBackground ε (fun i => (β i)⁻¹) α (fun _ => 1) (PTwo.mapIso T γ) := by
    have h1 : (Matrix.diagonal fun i => (β i)⁻¹)⁻¹ = Matrix.diagonal β := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; exact inv_mul_cancel₀ (hβ i).ne'
    rw [IsBackground, hT, h1]
    simp [heat]
  obtain ⟨p, s, v, h1, h2, h3⟩ := background ε (fun i => ⟨hα0 i, hα1 i⟩) hαe isFactor_one hb 𝓛 hcub
    fun i => hrange _ (hα0 i) (by rw [← hαe i]; exact ha _ (hlam i).2)
  have hγ' : PTwo.mapIso T.symm (PTwo.mapIso T γ) = γ := by rw [← PTwo.mapIso_symm]; exact (PTwo.mapIso T).symm_apply_apply γ
  have hγg : HasGaussianMoment γ.meas := by
    obtain ⟨m, hm, h⟩ := exists_isStronglyLogConcave_gaussian hΛ.inv hγ
    exact h.hasGaussianMoment hm
  refine ⟨fun a => PTwo.mapIso T.symm (p a), fun a => PTwo.mapIso T.symm (s a), fun a y => v a (T y), ?_, fun j δ hδ => ?_, ?_⟩
  · filter_upwards [h1, h2 0 1 one_pos] with a ⟨g1, g2, g3, g4⟩ g5
    refine ⟨fun hG => g1 ?_, g2.mapIso T.symm, g3.mapIso ?_ T.symm, ?_⟩
    · have := isGaussian_mapIso T hG
      rw [← PTwo.mapIso_symm, IsometryEquiv.apply_symm_apply] at this
      exact this
    · exact g4.hasGaussianMoment (hasGaussianMoment_mapIso T hγg) g5
    · have := g4.mapIso T.symm
      rw [hγ'] at this
      exact this
  · filter_upwards [h2 j δ hδ, h1] with a g1 g2 x
    have := norm_iteratedFDeriv_comp_isometry_symm T.symm (v := v a) j x
    exact this.trans_le (g1 _)
  · have := ((PTwo.mapIso T.symm).continuous.tendsto _).comp h3
    rwa [hγ'] at this

end SGF
