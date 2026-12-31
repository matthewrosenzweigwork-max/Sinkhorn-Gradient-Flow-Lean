module
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.Interval.ExpandingAtom

/-! # The rescaled target of Appendix B

Manuscript, lines 13221–13230: the law of `y / τ` is strongly log-concave. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- `P` has a potential with second derivative at least `τ² / 2` and at most `2 τ²` -/
theorem IsRankTarget.rescaled {U : ℝ → ℝ} {p P : PTwo ℝ} (h : IsRankTarget U p) {τ : ℝ} (hτ : 0 < τ) (hP : IsRescaled τ p P) :
    ContDiff ℝ 2 (fun y => U (τ * y)) ∧ HessianGE (τ ^ 2 / 2) (fun y => U (τ * y)) ∧ HessianLE (2 * τ ^ 2) (fun y => U (τ * y)) ∧
      HasPotential P fun y => U (τ * y) := by
  have e (v : ℝ) : ‖τ * v‖ ^ 2 = τ ^ 2 * ‖v‖ ^ 2 := by rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨h.contDiff.comp (by fun_prop), fun x v => ?_, fun x v => ?_, ?_⟩
  · rw [hessian_dilate h.contDiff]
    refine le_trans (le_of_eq ?_) (h.ge (τ * x) (τ * v)); rw [e]; ring
  · rw [hessian_dilate h.contDiff]
    refine (h.le (τ * x) (τ * v)).trans (le_of_eq ?_); rw [e]; ring
  · have := h.potential.dilate (p' := P) h.contDiff.continuous.measurable (inv_pos.2 hτ) (by
      rw [show P.meas = _ from hP]; congr 1; funext x; rw [smul_eq_mul]; ring)
    simpa only [inv_inv] using this

theorem IsRankTarget.isStronglyLogConcave {U : ℝ → ℝ} {p P : PTwo ℝ} (h : IsRankTarget U p) {τ : ℝ} (hτ : 0 < τ) (hP : IsRescaled τ p P) :
    IsStronglyLogConcave (τ ^ 2 / 2) P :=
  let k := h.rescaled hτ hP
  ⟨_, k.1, k.2.1, k.2.2.2⟩

end SGF
