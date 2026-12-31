module
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Flow.GaussianConcave

/-! # Nondegenerate Gaussian laws lie in the curvature classes

Used in the proof of Theorem 2.6 (l. 7381). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} {γ : PTwo (E d)}

theorem exists_targetClass_gaussian (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian b S) :
    ∃ m L : ℝ, 0 < m ∧ m < L ∧ γ ∈ targetClass ⊤ m L := by
  set A : E d →L[ℝ] E d := S⁻¹.toEuclideanLin.toContinuousLinearMap with hA
  have hAe (v : E d) : S⁻¹.toEuclideanLin v = A v := rfl
  have hc : Continuous fun v : E d => ⟪v, A v⟫ := by fun_prop
  obtain ⟨m, hm, hmv⟩ : ∃ m > 0, ∀ v : E d, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫ := by
    rcases (Metric.sphere (0 : E d) 1).eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, one_pos, fun v => ?_⟩
      have : v = 0 := by
        by_contra hv
        have : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E d) 1 := by simp [norm_smul, norm_ne_zero_iff.2 hv]
        rw [h0] at this; exact this
      simp [this]
    · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E d) 1).exists_isMinOn hne hc.continuousOn
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      refine ⟨⟪u, A u⟫, inner_inv_pos hS hu0, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      have hn := norm_pos_iff.2 hv
      have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E d) 1 := by simp [norm_smul, hn.ne']
      have h2 : ⟪u, A u⟫ ≤ ⟪‖v‖⁻¹ • v, A (‖v‖⁻¹ • v)⟫ := hmin h1
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h2
      calc _ ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, A v⟫) * ‖v‖ ^ 2 := by gcongr
        _ = _ := by field_simp
  refine ⟨m, max (m + 1) ‖A‖, hm, by linarith [le_max_left (m + 1) ‖A‖], fun x => -gaussLog b S x, contDiff_gaussLog.neg, fun x v => ?_, fun x v => ?_,
    hasPotential_gaussLog hS hγ⟩
  · rw [hessian_gaussLog]; exact hmv v
  · rw [hessian_gaussLog, hAe]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖v‖ * ‖A v‖ ≤ ‖v‖ * (‖A‖ * ‖v‖) := by gcongr; exact A.le_opNorm v
      _ = ‖A‖ * ‖v‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end SGF
