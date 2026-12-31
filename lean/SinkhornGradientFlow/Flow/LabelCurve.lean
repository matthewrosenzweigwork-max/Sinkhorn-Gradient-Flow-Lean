module
public import SinkhornGradientFlow.Flow.LabelProduct
import SinkhornGradientFlow.Flow.EndClip

/-! # The comparison trajectory as a differentiable curve in `L²`, l. 18370 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {n n' : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem memLp_joint_labels {lab : Ω → (Fin n × Fin n') × ℝ} (hlab : AEMeasurable lab P) (z : Fin n → EuclideanSpace ℝ ι₁) (z' : Fin n' → EuclideanSpace ℝ ι₂)
    {L : ℝ} (hL : 0 ≤ L) (q : ℝ≥0∞) : MemLp (fun w => joint (z (lab w).1.1) (z' (lab w).1.2) (clip L (lab w).2)) q P := by
  refine (memLp_const (∑ i, ‖z i‖ + ∑ j, ‖z' j‖ + L)).mono' ((measurable_joint_labels z z' L).comp_aemeasurable hlab).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  refine (norm_joint_le _ _ _).trans (add_le_add (add_le_add ?_ ?_) (abs_clip_le hL _))
  · exact Finset.single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  · exact Finset.single_le_sum (f := fun i => ‖z' i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

theorem clip_zero (g : ℝ) : clip 0 g = 0 := by
  rw [clip, neg_zero]; exact max_eq_left (min_le_right _ _)

/-- the positions `(z_i, z'_j, G_L)` as a differentiable curve in `L²` -/
theorem exists_label_curve {lab : Ω → (Fin n × Fin n') × ℝ} (hlab : AEMeasurable lab P) {L : ℝ} (hL : 0 ≤ L)
    {Z dZ : ℝ → Fin n → EuclideanSpace ℝ ι₁} {Z' dZ' : ℝ → Fin n' → EuclideanSpace ℝ ι₂} (h : ∀ τ i, HasDerivAt (fun s => Z s i) (dZ τ i) τ)
    (h' : ∀ τ j, HasDerivAt (fun s => Z' s j) (dZ' τ j) τ) :
    ∃ R R' : ℝ → Lp (Joint ι₁ ι₂) 2 P, (∀ τ, R τ =ᵐ[P] fun w => joint (Z τ (lab w).1.1) (Z' τ (lab w).1.2) (clip L (lab w).2)) ∧
      (∀ τ, R' τ =ᵐ[P] fun w => joint (dZ τ (lab w).1.1) (dZ' τ (lab w).1.2) 0) ∧ ∀ τ, HasDerivAt R (R' τ) τ := by
  have m0 : ∀ u : (Fin n → EuclideanSpace ℝ ι₁) × (Fin n' → EuclideanSpace ℝ ι₂),
      MemLp (fun w => joint (u.1 (lab w).1.1) (u.2 (lab w).1.2) 0) 2 P := fun u => by
    have := memLp_joint_labels hlab u.1 u.2 le_rfl 2
    simpa only [clip_zero] using this
  set F : (Fin n → EuclideanSpace ℝ ι₁) × (Fin n' → EuclideanSpace ℝ ι₂) →ₗ[ℝ] Lp (Joint ι₁ ι₂) 2 P :=
    { toFun := fun u => (m0 u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun w => ?_)
        change _ = joint _ _ _ + joint _ _ _
        ext s; rcases s with (s | s) | s
        · rfl
        · rfl
        · exact (add_zero (0 : ℝ)).symm
      map_smul' := fun c u => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun w => ?_)
        change _ = c • joint _ _ _
        rw [smul_joint, mul_zero]; rfl }
  have hF : ∀ u, F.toContinuousLinearMap u = (m0 u).toLp _ := fun _ => rfl
  have mc := memLp_joint_labels hlab (fun _ => (0 : EuclideanSpace ℝ ι₁)) (fun _ => (0 : EuclideanSpace ℝ ι₂)) hL 2
  refine ⟨fun τ => F.toContinuousLinearMap (Z τ, Z' τ) + mc.toLp _, fun τ => F.toContinuousLinearMap (dZ τ, dZ' τ), fun τ => ?_, fun τ => ?_, fun τ => ?_⟩
  · filter_upwards [Lp.coeFn_add (F.toContinuousLinearMap (Z τ, Z' τ)) (mc.toLp _), (m0 (Z τ, Z' τ)).coeFn_toLp, mc.coeFn_toLp] with w e1 e2 e3
    rw [e1, Pi.add_apply, hF, e2, e3]
    ext s; rcases s with (s | s) | s
    · exact add_zero _
    · exact add_zero _
    · exact zero_add _
  · exact (m0 (dZ τ, dZ' τ)).coeFn_toLp
  · exact (F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_pi.2 (h τ)).prodMk (hasDerivAt_pi.2 (h' τ)))).add_const _

end SGF.EndText
