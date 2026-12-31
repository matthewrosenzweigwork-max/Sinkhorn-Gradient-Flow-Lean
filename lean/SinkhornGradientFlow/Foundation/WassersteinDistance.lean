module
public import SinkhornGradientFlow.Defs.Basic

/-! # F1: the metric on `PTwo V` is the attained quadratic transport distance -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem dist_sq_isLeast (q p : PTwo V) :
    (∃ π, IsCoupling π q.meas p.meas ∧ ENNReal.ofReal (dist q p ^ 2) = ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π) ∧
    ∀ π, IsCoupling π q.meas p.meas → ENNReal.ofReal (dist q p ^ 2) ≤ ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π := by
  have key : ∀ π : Measure (V × V), eLpNorm (fun z : V × V => edist z.1 z.2) 2 π ^ 2 = ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π := by
    intro π
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    · simp [eDist_eq_eNorm_sub]
    · exact measurable_edist.aestronglyMeasurable
  have hd : ENNReal.ofReal (dist q p ^ 2) = wassersteinEDist 2 q.meas p.meas ^ 2 := by
    rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, WassersteinSpace.edist_def]
  constructor
  · obtain ⟨π, hπ, h⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist two_ne_zero ENNReal.ofNat_ne_top
      q.meas p.meas ⟨_, isCoupling_prod _ _⟩
    exact ⟨π, hπ, by rw [hd, ← h, key]⟩
  · intro π hπ
    rw [hd, ← key]
    gcongr
    exact wassersteinEDist_le hπ 2

end SGF
