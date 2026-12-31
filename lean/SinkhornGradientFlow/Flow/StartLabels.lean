module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Flow.LabelProduct
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.EndNodes
import SinkhornGradientFlow.Flow.PathResidual
import SinkhornGradientFlow.Flow.Realize
import SinkhornGradientFlow.Independent.StartRows

/-! # The vector `W = (Z_i(-A), Z_j(-A))/α` and the law `Law(αW) ⊗ γ_{1,B}`, l. 18446–18451 and 18490 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem norm_joinE_le {ι κ : Type} [Fintype ι] [Fintype κ] (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : ‖joinE x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have : ‖joinE x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl
  rw [this]; nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

variable {J e e' : ℕ} [NeZero J]

/-- the finite law of the two sites -/
theorem Setup.isProbabilityMeasure_sites (D : Setup J e e') :
    IsProbabilityMeasure (∑ i, ∑ j, ENNReal.ofReal (D.S.a i * D.S'.a j) • Measure.dirac (i, j) : Measure (Fin D.S.n × Fin D.S'.n)) := by
  have := isProbabilityMeasure_labelMeasure D
  have : IsProbabilityMeasure (lineGaussian D.B) := isGaussian_gaussianReal 0 _ |>.toIsProbabilityMeasure
  have h := measure_univ (μ := labelMeasure D.B D.S D.S')
  rw [labelMeasure, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := lineGaussian D.B), mul_one] at h
  exact ⟨h⟩

theorem Setup.integral_sites (D : Setup J e e') {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : Fin D.S.n × Fin D.S'.n → V) :
    ∫ w, f w ∂(∑ i, ∑ j, ENNReal.ofReal (D.S.a i * D.S'.a j) • Measure.dirac (i, j) : Measure (Fin D.S.n × Fin D.S'.n)) = ∑ i, ∑ j, (D.S.a i * D.S'.a j) • f (i, j) := by
  have hi : ∀ i j, Integrable f (ENNReal.ofReal (D.S.a i * D.S'.a j) • Measure.dirac (i, j)) := fun i j =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.2 fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_pos (D.pair.code.pos i) (D.pair.code'.pos j)).le]

theorem Setup.exists_start_vector (D : Setup J e e') {α K : ℝ} (hα : 0 < α) (z : Fin D.S.n → Blk J e) (z' : Fin D.S'.n → Blk J e')
    (h0 : ∑ i, D.S.a i • z i = 0) (h0' : ∑ j, D.S'.a j • z' j = 0) (hz : ∀ i, ‖z i‖ ≤ K * α) (hz' : ∀ j, ‖z' j‖ ≤ K * α) :
    ∃ W : PTwo (EuclideanSpace ℝ ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e'))), W.meas.support.Finite ∧ ∫ w, w ∂W.meas = 0 ∧
      (∀ w ∈ W.meas.support, ‖w‖ ≤ 2 * K) ∧
      (W.meas.prod (lineGaussian D.B)).map (fun w => withLast (α • w.1) w.2) =
        (labelMeasure D.B D.S D.S').map fun w => joint (z w.1.1) (z' w.1.2) w.2 := by
  have := D.isProbabilityMeasure_sites
  have : IsProbabilityMeasure (lineGaussian D.B) := isGaussian_gaussianReal 0 _ |>.toIsProbabilityMeasure
  set π : Measure (Fin D.S.n × Fin D.S'.n) := ∑ i, ∑ j, ENNReal.ofReal (D.S.a i * D.S'.a j) • Measure.dirac (i, j) with hπ
  set f : Fin D.S.n × Fin D.S'.n → EuclideanSpace ℝ ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) := fun w => α⁻¹ • joinE (z w.1) (z' w.2) with hf
  have mf : Measurable f := measurable_of_finite f
  have bf : ∀ w, ‖f w‖ ≤ 2 * K := fun w => by
    rw [hf, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα.le), inv_mul_le_iff₀ hα]
    linarith [norm_joinE_le (z w.1) (z' w.2), hz w.1, hz' w.2]
  have hm : MemLp f 2 π := MemLp.of_bound mf.aestronglyMeasurable (2 * K) (ae_of_all _ bf)
  have : IsProbabilityMeasure (π.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  obtain ⟨W, hW⟩ := exists_law_of_memLp (μ := π.map f) ((memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id mf.aemeasurable).2 hm)
  have supp : W.meas.support ⊆ range f := by
    rw [hW]
    exact fun w hw => forall_mem_support mf (finite_range f).isClosed (fun w => mem_range_self w) w hw
  refine ⟨W, (finite_range f).subset supp, ?_, fun w hw => ?_, ?_⟩
  · rw [hW, integral_map (f := fun w => w) mf.aemeasurable aestronglyMeasurable_id, D.integral_sites]
    have e1 : ∀ i j, (D.S.a i * D.S'.a j) • f (i, j) = α⁻¹ • joinE (D.S'.a j • (D.S.a i • z i)) (D.S.a i • (D.S'.a j • z' j)) := fun i j => by
      rw [hf]; ext s; rcases s with s | s
      · change D.S.a i * D.S'.a j * (α⁻¹ * z i s) = α⁻¹ * (D.S'.a j * (D.S.a i * z i s)); ring
      · change D.S.a i * D.S'.a j * (α⁻¹ * z' j s) = α⁻¹ * (D.S.a i * (D.S'.a j * z' j s)); ring
    simp only [e1]
    ext s
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
    rcases s with s | s
    · have : ∑ i, D.S.a i * z i s = 0 := by simpa using congrArg (fun v : Blk J e => v s) h0
      change ∑ i, ∑ j, α⁻¹ * (D.S'.a j * (D.S.a i * z i s)) = 0
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, this, mul_zero, mul_zero]
    · have : ∑ i, D.S'.a i * z' i s = 0 := by simpa using congrArg (fun v : Blk J e' => v s) h0'
      change ∑ i, ∑ j, α⁻¹ * (D.S.a i * (D.S'.a j * z' j s)) = 0
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, this, mul_zero, mul_zero]
  · obtain ⟨u, rfl⟩ := supp hw; exact bf u
  · have mw : Measurable fun w : EuclideanSpace ℝ ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) × ℝ => withLast (α • w.1) w.2 :=
      StartText.continuous_withLast.measurable.comp ((measurable_const_smul α).prodMap measurable_id)
    have h1 := Measure.map_prod_map π (lineGaussian D.B) mf measurable_id
    rw [Measure.map_id] at h1
    rw [hW, h1, Measure.map_map mw (mf.prodMap measurable_id), labelMeasure, ← hπ]
    congr 1; funext w
    change withLast (α • (α⁻¹ • joinE (z w.1.1) (z' w.1.2))) w.2 = _
    rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; rfl

/-- the truncation of the last coordinate costs `t^50000` -/
theorem Setup.eventually_dist_clip_le (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (z : Fin D.S.n → Blk J e) (z' : Fin D.S'.n → Blk J e')
    (goal start : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))),
      goal.meas = (labelMeasure D.B D.S D.S').map (fun w => joint (z w.1.1) (z' w.1.2) w.2) →
      start.meas = (labelMeasure D.B D.S D.S').map (fun w => joint (z w.1.1) (z' w.1.2) (clip (cutL Λ t) w.2)) → dist goal start ≤ t ^ 50000 := by
  filter_upwards [clip_norm_le D.pair.pos D.pair.lt hΛ, self_mem_nhdsWithin] with t ht h0 z z' goal start hg hs
  have h0 : 0 < t := h0
  have := isProbabilityMeasure_labelMeasure D
  have := D.isProbabilityMeasure_sites
  have : IsProbabilityMeasure (lineGaussian D.B) := isGaussian_gaussianReal 0 _ |>.toIsProbabilityMeasure
  have m1 : Measurable fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (z w.1.1) (z' w.1.2) w.2 :=
    measurable_joint.comp (((measurable_of_finite z).prodMap (measurable_of_finite z')).prodMap measurable_id)
  have m2 : Measurable fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (z w.1.1) (z' w.1.2) (clip (cutL Λ t) w.2) := measurable_joint_labels z z' _
  have l1 : MemLp (fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (z w.1.1) (z' w.1.2) w.2) 2 (labelMeasure D.B D.S D.S') := by
    have := goal.memLp_id; rw [hg] at this
    exact (memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id m1.aemeasurable).1 this
  have l2 : MemLp (fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (z w.1.1) (z' w.1.2) (clip (cutL Λ t) w.2)) 2 (labelMeasure D.B D.S D.S') := by
    have := start.memLp_id; rw [hs] at this
    exact (memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id m2.aemeasurable).1 this
  have g1 : goal = lawOf (l1.toLp _) := PTwo.ext_meas (by rw [lawOf_meas, Measure.map_congr l1.coeFn_toLp, hg])
  have s1 : start = lawOf (l2.toLp _) := PTwo.ext_meas (by rw [lawOf_meas, Measure.map_congr l2.coeFn_toLp, hs])
  rw [g1, s1]
  refine (dist_lawOf_le _ _).trans ?_
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have e : eLpNorm ((fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (z w.1.1) (z' w.1.2) w.2) - fun w => joint (z w.1.1) (z' w.1.2) (clip (cutL Λ t) w.2)) 2 (labelMeasure D.B D.S D.S') =
      eLpNorm ((fun g => g - clip (cutL Λ t) g) ∘ Prod.snd) 2 (labelMeasure D.B D.S D.S') := by
    refine eLpNorm_congr_norm_ae (m1.sub m2).aestronglyMeasurable ((measurable_id.sub (measurable_clip _)).comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Pi.sub_apply, joint_sub, sub_self, sub_self, Function.comp_apply, Real.norm_eq_abs]
    refine le_antisymm ((norm_joint_le _ _ _).trans (by simp)) ?_
    exact PiLp.norm_apply_le (joint (0 : Blk J e) (0 : Blk J e') (w.2 - clip (cutL Λ t) w.2)) (Sum.inr ())
  have e2 : (labelMeasure D.B D.S D.S').map Prod.snd = lineGaussian D.B := by rw [labelMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  rw [e, ← eLpNorm_map_measure (by rw [e2]; exact (measurable_id.sub (measurable_clip _)).aestronglyMeasurable) measurable_snd.aemeasurable, e2]
  exact ht

end SGF.EndText
