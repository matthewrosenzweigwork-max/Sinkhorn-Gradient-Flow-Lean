module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Flow.Isometry
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Plans.ConditionalMeanSpec
import SinkhornGradientFlow.Strict.Labels

/-! # Strict equilibria under isometries, and their weights

Used to reduce Theorem 2.6 (l. 7374) to a diagonal precision matrix. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {ε : Coeff} {p s : PTwo V}

/-- a strict finite equilibrium is a discrete law with probability weights -/
theorem HasStrictEquilibrium.exists_discrete (h : HasStrictEquilibrium ε p s) :
    ∃ (n : ℕ) (z : Fin n → V) (a : Weights n) (κ : ℝ), s = discrete a z ∧ IsStrictEquilibrium ε p z a.1 (discrete a z) κ := by
  obtain ⟨n, z, a, κ, hs⟩ := h
  have h1 : ∑ i, a i = 1 := by
    have h2 : s.meas univ = 1 := measure_univ
    rw [hs.law, sum_apply] at h2
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one] at h2
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hs.weight_pos i).le] at h2
    exact ENNReal.ofReal_eq_one.1 h2
  let a' : Weights n := ⟨a, fun i => (hs.weight_pos i).le, h1⟩
  have e : s = discrete a' z := by
    refine WassersteinSpace.ext ?_
    refine Subtype.ext ?_
    refine hs.law.trans ?_
    change _ = (discrete a' z).meas
    rw [discrete_meas, weightedPoints]
  exact ⟨n, z, a', κ, e, e ▸ hs⟩

theorem HasStrictEquilibrium.mapIso (hp : HasGaussianMoment p.meas) (h : HasStrictEquilibrium ε p s) (T : V ≃ᵃⁱ[ℝ] W) :
    HasStrictEquilibrium ε (PTwo.mapIso T p) (PTwo.mapIso T s) := by
  obtain ⟨n, z, a, κ, hs⟩ := h
  have hv : velocity ε (PTwo.mapIso T s) (PTwo.mapIso T p) = fun y => T.linearIsometryEquiv (velocity ε s p (T.symm y)) := funext fun y => by
    have := velocity_mapIso T ε s hp (T.symm y)
    rwa [T.apply_symm_apply] at this
  have hsy : ∀ y, HasFDerivAt (T.symm : W → V) (T.linearIsometryEquiv.symm.toContinuousLinearEquiv : W →L[ℝ] V) y := fun y => by
    have e : (T.symm : W → V) = fun y => T.symm.linearIsometryEquiv y + T.symm 0 := funext (isometry_apply T.symm)
    rw [e]
    exact (T.symm.linearIsometryEquiv.toContinuousLinearEquiv : W →L[ℝ] V).hasFDerivAt.add_const _
  refine ⟨n, fun i => T (z i), a, κ, T.injective.comp hs.injective, hs.weight_pos, ?_, fun i => ?_, hs.rate_pos, fun i w => ?_⟩
  · rw [PTwo.mapIso_meas, hs.law]
    have hT : Measurable T := T.continuous.measurable
    ext S hS
    rw [Measure.map_apply hT hS]
    simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (hT hS)]
    rfl
  · rw [hv]; simp only [T.symm_apply_apply, hs.zero, map_zero]
  · have hd := ((analyticOnNhd_velocity ε s hp) (z i) (mem_univ _)).differentiableAt.hasFDerivAt
    have hd' : HasFDerivAt (velocity ε s p) (fderiv ℝ (velocity ε s p) (z i)) (T.symm (T (z i))) := by rwa [T.symm_apply_apply]
    have h1 := (T.linearIsometryEquiv.toContinuousLinearEquiv : V →L[ℝ] W).hasFDerivAt.comp (T (z i)) (hd'.comp (T (z i)) (hsy _))
    rw [hv]
    have h2 : fderiv ℝ (fun y => T.linearIsometryEquiv (velocity ε s p (T.symm y))) (T (z i)) = _ := h1.fderiv
    rw [h2]
    have h3 := hs.strict i (T.linearIsometryEquiv.symm w)
    rw [LinearIsometryEquiv.norm_map] at h3
    refine le_of_eq_of_le ?_ h3
    change ⟪T.linearIsometryEquiv (fderiv ℝ (velocity ε s p) (z i) (T.linearIsometryEquiv.symm w)), w⟫ = _
    rw [← T.linearIsometryEquiv.inner_map_map _ (T.linearIsometryEquiv.symm w), LinearIsometryEquiv.apply_symm_apply]

end SGF
