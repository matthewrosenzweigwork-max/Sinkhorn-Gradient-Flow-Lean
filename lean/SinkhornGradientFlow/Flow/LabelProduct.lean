module
public import SinkhornGradientFlow.Flow.JointReference
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.EndNodes
import SinkhornGradientFlow.Independent.FastTarget

/-! # The label measure and the comparison trajectory as product laws, l. 18370–18380 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]

instance isFiniteMeasure_sum_labels {n : ℕ} {V : Type} [MeasurableSpace V] (a : Fin n → ℝ) (z : Fin n → V) :
    IsFiniteMeasure (∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i) : Measure V) := ⟨by
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.ofReal_lt_top⟩

theorem labelMeasure_eq (B : ℝ) (S : SiteArray J e) (S' : SiteArray J e') (h : ∀ i, 0 ≤ S.a i) :
    labelMeasure B S S' = ((∑ i, ENNReal.ofReal (S.a i) • Measure.dirac i : Measure (Fin S.n)).prod (∑ j, ENNReal.ofReal (S'.a j) • Measure.dirac j : Measure (Fin S'.n))).prod (lineGaussian B) := by
  rw [labelMeasure]
  congr 1
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul_sum, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ ht,
    Measure.dirac_apply' _ (hs.prod ht), ENNReal.ofReal_mul (h _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i ∈ s <;> by_cases h2 : j ∈ t <;> simp [h1, h2]

theorem isProbabilityMeasure_sum_labels {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ} (h : S.IsCode v η) :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (S.a i) • Measure.dirac i : Measure (Fin S.n)) := Fast.prob_lab h

theorem isProbabilityMeasure_labelMeasure (D : Setup J e e') : IsProbabilityMeasure (labelMeasure D.B D.S D.S') := by
  have := isProbabilityMeasure_sum_labels D.pair.code
  have := isProbabilityMeasure_sum_labels D.pair.code'
  have : IsProbabilityMeasure (lineGaussian D.B) := by rw [lineGaussian_eq_map]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [labelMeasure_eq _ _ _ fun i => (D.pair.code.pos i).le]; infer_instance

theorem map_sum_labels {n : ℕ} {V : Type} [MeasurableSpace V] (a : Fin n → ℝ) (z : Fin n → V) :
    (∑ i, ENNReal.ofReal (a i) • Measure.dirac i : Measure (Fin n)).map z = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i) := by
  have m : Measurable z := measurable_of_finite z
  rw [Measure.map_finset_sum m.aemeasurable]
  exact Finset.sum_congr rfl fun i _ => by rw [Measure.map_smul _ m.aemeasurable, Measure.map_dirac' m]

theorem measurable_clip (L : ℝ) : Measurable (clip L) := by unfold clip; fun_prop

theorem measurable_joint_labels {n n' : ℕ} {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (z : Fin n → EuclideanSpace ℝ ι₁) (z' : Fin n' → EuclideanSpace ℝ ι₂) (L : ℝ) :
    Measurable fun w : (Fin n × Fin n') × ℝ => joint (z w.1.1) (z' w.1.2) (clip L w.2) :=
  measurable_joint.comp (((measurable_of_finite z).prodMap (measurable_of_finite z')).prodMap (measurable_clip L))

/-- the law of `(z_i, z'_j, G_L)` is a product -/
theorem map_joint_labels (D : Setup J e e') (z : Fin D.S.n → Blk J e) (z' : Fin D.S'.n → Blk J e') (L : ℝ) :
    (labelMeasure D.B D.S D.S').map (fun w => joint (z w.1.1) (z' w.1.2) (clip L w.2)) =
      tripleLaw (∑ i, ENNReal.ofReal (D.S.a i) • Measure.dirac (z i)) (∑ j, ENNReal.ofReal (D.S'.a j) • Measure.dirac (z' j)) ((lineGaussian D.B).map (clip L)) := by
  have := isProbabilityMeasure_sum_labels D.pair.code
  have := isProbabilityMeasure_sum_labels D.pair.code'
  have : IsProbabilityMeasure (lineGaussian D.B) := by rw [lineGaussian_eq_map]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have m1 : Measurable z := measurable_of_finite z
  have m2 : Measurable z' := measurable_of_finite z'
  rw [labelMeasure_eq _ _ _ fun i => (D.pair.code.pos i).le, ← map_sum_labels D.S.a z, ← map_sum_labels D.S'.a z', tripleLaw, Measure.map_prod_map _ _ m1 m2,
    Measure.map_prod_map _ _ (m1.prodMap m2) (measurable_clip L), Measure.map_map measurable_joint ((m1.prodMap m2).prodMap (measurable_clip L))]
  rfl

/-- the law of the clipped Gaussian coordinate -/
theorem exists_clip_law (B L : ℝ) (hL : 0 ≤ L) : ∃ q g : PTwo ℝ, g.meas = lineGaussian B ∧ q.meas = (lineGaussian B).map (clip L) := by
  have : IsGaussian (lineGaussian B) := isGaussian_gaussianReal 0 _
  have : IsProbabilityMeasure ((lineGaussian B).map (clip L)) := (Measure.isProbabilityMeasure_map_iff (measurable_clip L).aemeasurable).2 inferInstance
  obtain ⟨g, hg⟩ := exists_law_of_memLp (IsGaussian.memLp_two_id (μ := lineGaussian B))
  obtain ⟨q, hq⟩ := exists_law_of_memLp (μ := (lineGaussian B).map (clip L)) ((memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id (measurable_clip L).aemeasurable).2
    ((memLp_const L).mono' (measurable_clip L).aestronglyMeasurable (ae_of_all _ fun x => abs_clip_le hL x)))
  exact ⟨q, g, hg, hq⟩

theorem norm_joint_le {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) (h : ℝ) :
    ‖joint x y h‖ ≤ ‖x‖ + ‖y‖ + |h| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Target.normSq_split, Target.blockOne_joint, Target.blockTwo_joint, Target.lastCoord_joint, ← sq_abs h]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y), mul_nonneg (norm_nonneg x) (abs_nonneg h), mul_nonneg (norm_nonneg y) (abs_nonneg h)]

theorem joint_sub {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (x x' : EuclideanSpace ℝ ι₁) (y y' : EuclideanSpace ℝ ι₂) (h h' : ℝ) :
    joint x y h - joint x' y' h' = joint (x - x') (y - y') (h - h') := by
  ext s; rcases s with (s | s) | s <;> rfl

theorem smul_joint {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (c : ℝ) (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) (h : ℝ) :
    c • joint x y h = joint (c • x) (c • y) (c * h) := by
  ext s; rcases s with (s | s) | s <;> rfl

theorem continuous_blockOne {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] : Continuous (blockOne : Joint ι₁ ι₂ → _) := Target.L1.continuous
theorem continuous_blockTwo {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] : Continuous (blockTwo : Joint ι₁ ι₂ → _) := Target.L2.continuous
theorem continuous_lastCoord {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] : Continuous (lastCoord : Joint ι₁ ι₂ → ℝ) := Target.L3.continuous

/-- the points of the support of a law of the form `(z_i, z'_j, G_L)` satisfy every closed condition that holds for the points themselves -/
theorem forall_mem_support {α V : Type} [MeasurableSpace α] [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure α} {F : α → V} (hF : Measurable F)
    {C : Set V} (hC : IsClosed C) (h : ∀ w, F w ∈ C) : ∀ z ∈ (μ.map F).support, z ∈ C := by
  refine Measure.support_subset_of_isClosed hC ?_
  exact (ae_map_iff hF.aemeasurable hC.measurableSet).2 (ae_of_all _ h)

end SGF.EndText
