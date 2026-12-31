module
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A field that points inward on a product of balls has a zero

Support for Proposition 5.5 (manuscript, Section 5.4, "Critical points", from line 6600): the consequence of Brouwer's
theorem that places all sites at critical points at the same time. -/

public section
open Set
noncomputable section
namespace SGF
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : Type*} [Fintype S]

/-- a continuous field on a product of balls that points strictly inward on every face vanishes somewhere -/
theorem exists_zero_of_inward {r : ℝ} (hr : 0 < r) {v : (S → V) → S → V}
    (hv : ContinuousOn v {X | ∀ j, ‖X j‖ ≤ r}) (h : ∀ X, (∀ j, ‖X j‖ ≤ r) → ∀ j, ‖X j‖ = r → inner ℝ (v X j) (X j) < 0) :
    ∃ X, (∀ j, ‖X j‖ ≤ r) ∧ v X = 0 := by
  set C : Set (S → V) := {X | ∀ j, ‖X j‖ ≤ r}
  have hCe : C = Metric.closedBall 0 r := by
    ext X; simp [C, pi_norm_le_iff_of_nonneg hr.le]
  let f : (S → V) → S → V := fun X j => (r / max r ‖X j + v X j‖) • (X j + v X j)
  have hm : ∀ x : V, 0 < max r ‖x‖ := fun x => lt_max_of_lt_left hr
  have hf : ContinuousOn f C := by
    refine continuousOn_pi.2 fun j => ?_
    have h1 : ContinuousOn (fun X : S → V => X j + v X j) C :=
      (continuous_apply j).continuousOn.add ((continuous_apply j).comp_continuousOn hv)
    exact (continuousOn_const.div ((continuous_const.max continuous_id).comp_continuousOn h1.norm) fun X _ => (hm _).ne').smul h1
  have hfC : MapsTo f C C := fun X _ j => by
    simp only [f]
    rw [norm_smul, Real.norm_of_nonneg (by have := hm (X j + v X j); positivity), div_mul_eq_mul_div,
      div_le_iff₀ (hm _)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  obtain ⟨X, hX, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn (C := C)
    (by rw [hCe]; exact isCompact_closedBall _ _) (by rw [hCe]; exact convex_closedBall _ _)
    ⟨0, fun j => by simp [hr.le]⟩ hf hfC
  refine ⟨X, hX, funext fun j => ?_⟩
  have h1 : (r / max r ‖X j + v X j‖) • (X j + v X j) = X j := congrFun hfix j
  rcases le_or_gt ‖X j + v X j‖ r with h2 | h2
  · rw [max_eq_left h2, div_self hr.ne', one_smul] at h1
    simpa using h1
  · exfalso
    rw [max_eq_right h2.le] at h1
    have hy : 0 < ‖X j + v X j‖ := hr.trans h2
    have h3 : ‖X j‖ = r := by
      rw [← h1, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy.ne']
    have h4 : X j + v X j = (‖X j + v X j‖ / r) • X j := by
      nth_rewrite 3 [← h1]
      rw [smul_smul, div_mul_div_cancel₀ hr.ne', div_self hy.ne', one_smul]
    have h5 : v X j = (‖X j + v X j‖ / r - 1) • X j := by
      rw [sub_smul, one_smul, ← h4, add_sub_cancel_left]
    have h6 := h X hX j h3
    rw [h5, real_inner_smul_left, real_inner_self_eq_norm_sq, h3] at h6
    have h7 : 0 < ‖X j + v X j‖ / r - 1 := sub_pos.2 ((one_lt_div hr).2 h2)
    nlinarith [sq_nonneg r, mul_nonneg h7.le (sq_nonneg r)]
end SGF
