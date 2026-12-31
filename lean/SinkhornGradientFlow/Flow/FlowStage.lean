module
public import SinkhornGradientFlow.Flow.PerturbedDefs
public import SinkhornGradientFlow.Flow.EndHypotheses
public import SinkhornGradientFlow.Flow.Characteristic
import SinkhornGradientFlow.Flow.StartStage
import SinkhornGradientFlow.Flow.EndComparison
import SinkhornGradientFlow.Flow.TinyDistance
import SinkhornGradientFlow.Flow.GlueLabels
import SinkhornGradientFlow.Flow.IterateBefore
import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Flow.LabelCurve
import SinkhornGradientFlow.Flow.PathResidual
import SinkhornGradientFlow.Flow.LabelProduct
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.LipschitzNorm
import SinkhornGradientFlow.Flow.StartLabels
import SinkhornGradientFlow.Flow.JointReference

/-! # The flow from the isotropic Gaussian up to the time `T₂`, l. 18514–18541 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.EndText

theorem ae_norm_le_of_eLpNorm_top_le {V Ω : Type*} [NormedAddCommGroup V] [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → V} {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm F ⊤ P ≤ ENNReal.ofReal c) : ∀ᵐ w ∂P, ‖F w‖ ≤ c := by
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := P)] with w hw
  have := hw.trans (eLpNormEssSup_le_eLpNorm_top.trans h)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hc] at this

theorem sqrt_integral_sq_le_of_ae {V : Type} {Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {φ : V → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) {X : Lp V 2 P} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ w ∂P, φ (X w) ≤ c) : √(∫ x, φ x ^ 2 ∂(lawOf X).meas) ≤ c := by
  refine Real.sqrt_le_left hc |>.2 ?_
  rw [lawOf_meas, integral_map (Lp.aestronglyMeasurable X).aemeasurable (by fun_prop)]
  calc ∫ w, φ (X w) ^ 2 ∂P ≤ ∫ _, c ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (integrable_const _) ?_
        filter_upwards [h] with w hw
        exact pow_le_pow_left₀ (h0 _) hw 2
    _ = c ^ 2 := by simp

theorem _root_.SGF.mem_targetClass_isStronglyLogConcave {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {m m' L : ℝ} (h : m' ≤ m) {p : PTwo V} (hp : p ∈ targetClass ⊤ m L) : IsStronglyLogConcave m' p := by
  obtain ⟨U, h1, h2, -, h4⟩ := hp
  exact ⟨U, h1.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) from WithTop.coe_le_coe.2 le_top), fun x v => (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (h2 x v), h4⟩

variable {J e e' : ℕ} [NeZero J]

theorem norm_blockOne_le {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (z : Joint ι₁ ι₂) : ‖blockOne z‖ ≤ ‖blocks z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have : ‖blocks z‖ ^ 2 = ‖blockOne z‖ ^ 2 + ‖blockTwo z‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl
  rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_blocks_le {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (z : Joint ι₁ ι₂) : ‖blocks z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have : ‖z‖ ^ 2 = ‖blocks z‖ ^ 2 + lastCoord z ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem blockOne_sub {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (z z' : Joint ι₁ ι₂) : blockOne (z - z') = blockOne z - blockOne z' := rfl

/-- the distance of the first block to the tube is 1-Lipschitz -/
theorem Setup.lipschitz_infDist (D : Setup J e e') (Z : ℝ → Fin D.S.n → Blk J e) :
    LipschitzWith 1 fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => Metric.infDist (blockOne z) (D.tube Z) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (((Metric.lipschitz_infDist_pt (D.tube Z)).dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])).trans ?_
  rw [dist_eq_norm, dist_eq_norm, ← blockOne_sub]
  exact (norm_blockOne_le _).trans (norm_blocks_le _)

/-- **l. 18514–18541**, from the statement of Lemma C.10 -/
theorem flow_stage_of (HS : StartupText) (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∃ p', D.IsPerturbed ξ t p' ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ T₂ : ℝ, 0 ≤ T₁ ∧ T₂ = T₁ + (timeA t + timeD t) / t ∧
          (∀ u ∈ Icc 0 T₁, √(∫ z, Metric.infDist (blockOne z) (D.tube Z) ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655) ∧
          (∀ u ∈ Icc T₁ T₂, √(∫ z, Metric.infDist (blockOne z) (D.tube Z) ^ 2 ∂(q u).meas) ≤ t ^ 28 + t ^ 1000) ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
            (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ)
            (X Xb : Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P),
            HasLaw lab (labelMeasure D.B D.S D.S') P ∧ lawOf X = q T₂ ∧ ‖X - Xb‖ ≤ t ^ 1000 ∧
            eLpNorm (fun w => Xb w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) := by
  obtain ⟨Ks, H1⟩ := start_stage_of HS D hΛ hξ hξ1 hD K
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨Ks, ?_⟩
  filter_upwards [H1, comparison D hΛ K, tiny_distance (V := Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) (|Ks| + 1 + 3 * Λ),
    eventually_le_cutL hΛ0 (2 * D.size K), self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos),
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds D.time_pos)] with t H1 H2 H3 hcut h0 ht1 htt ε hε Z Z' hO
  have h0 : 0 < t := h0
  have ht1 : t ≤ 1 := ht1
  have ht : t ∈ Ioo 0 D.t₁ := ⟨h0, htt⟩
  have hsz := D.size_pos K
  have hx : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div h0).2 ht1)
  have hL : 0 ≤ cutL Λ t := cutL_nonneg hΛ0.le
  have := isProbabilityMeasure_labelMeasure D
  have hm : (0 : ℝ) < 0.91 := by norm_num
  -- the law of `R(-A)`
  have mp : ∀ τ, Measurable (D.path Z Z' (cutL Λ t) τ) := fun τ => measurable_joint_labels (Z τ) (Z' τ) _
  have hl : MemLp (D.path Z Z' (cutL Λ t) (-timeA t)) 2 (labelMeasure D.B D.S D.S') := memLp_joint_labels aemeasurable_id (Z (-timeA t)) (Z' (-timeA t)) hL 2
  have : IsProbabilityMeasure ((labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t))) := (Measure.isProbabilityMeasure_map_iff (mp _).aemeasurable).2 inferInstance
  obtain ⟨start, hstart⟩ := exists_law_of_memLp (μ := (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t)))
    ((memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id (mp _).aemeasurable).2 hl)
  obtain ⟨p', hp', H1⟩ := H1 ε hε Z Z' hO start hstart
  refine ⟨p', hp', ?_⟩
  filter_upwards [H1] with σ H1 q hq hq0
  obtain ⟨T₁, hT₁, hdist, hearly⟩ := H1 q hq hq0
  have cp' : IsStronglyLogConcave 0.91 p' := mem_targetClass_isStronglyLogConcave (by linarith) hp'.curvature
  have cp : IsStronglyLogConcave 0.91 (D.p t) := D.isStronglyLogConcave ht
  -- positions with labels
  obtain ⟨Ω, _, P, _, lab, X₀, Y₀, hlab, hX₀, hY₀, hXY⟩ := exists_label_coupling (mp (-timeA t)) (q T₁) hstart
  obtain ⟨X, hX0, hX, hXq⟩ := (hq.shift continuous_const hT₁).exists_curve continuous_const hm cp' X₀ (by simpa using hX₀)
  obtain ⟨Xb, hXb0, hXb⟩ := exists_isCharacteristicCurve (ε := fun _ => ε) continuous_const hm cp Y₀
  obtain ⟨c1, c2⟩ := H2 ε hε Z Z' hO Ω P lab hlab Xb hXb (by rw [hXb0]; exact hY₀)
  have near : ∀ u ∈ Icc 0 ((timeA t + timeD t) / t), ∃ τ, ∀ᵐ w ∂P, ‖Xb u w - D.path Z Z' (cutL Λ t) τ (lab w)‖ ≤ t ^ 28 := fun u hu => by
    have hu2 := (le_div_iff₀ h0).1 hu.2
    have h1 := c1 (u * t - timeA t) ⟨by linarith [mul_nonneg hu.1 h0.le], by linarith⟩
    rw [sub_add_cancel, mul_div_cancel_right₀ _ h0.ne'] at h1
    exact ⟨_, ae_norm_le_of_eLpNorm_top_le (by positivity) h1⟩
  have hrb : ∀ τ w, ‖D.path Z Z' (cutL Λ t) τ w‖ ≤ 2 * cutL Λ t := fun τ w => by
    refine (norm_joint_le _ _ _).trans ?_
    linarith [((hO.bounds τ).1 w.1.1).1, ((hO.bounds τ).2 w.1.2).1, abs_clip_le hL w.2]
  have hXbn : ∀ u ∈ Icc 0 ((timeA t + timeD t) / t), ‖Xb u‖ ≤ (|Ks| + 1 + 3 * Λ) * √(Real.log (1 / t)) := fun u hu => by
    obtain ⟨τ, h1⟩ := near u hu
    have h2 : ‖Xb u‖ ≤ 3 * cutL Λ t := by
      refine norm_Lp_le_of_ae (by positivity) ?_
      filter_upwards [h1] with w hw
      have h28 : t ^ 28 ≤ 1 := pow_le_one₀ h0.le ht1
      calc ‖Xb u w‖ = ‖D.path Z Z' (cutL Λ t) τ (lab w) + (Xb u w - D.path Z Z' (cutL Λ t) τ (lab w))‖ := by rw [add_sub_cancel]
        _ ≤ 2 * cutL Λ t + t ^ 28 := (norm_add_le _ _).trans (add_le_add (hrb _ _) hw)
        _ ≤ _ := by linarith
    refine h2.trans ?_
    rw [cutL, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Ks]) (Real.sqrt_nonneg _)
  have tiny := H3 ε hε (D.p t) p' cp cp' hp'.close Ω P X Xb hX hXb (by
    rw [hX0, hXb0, hXY]
    refine hdist.trans ?_
    have := le_abs_self Ks
    have a1 : 0 ≤ t ^ 6860 := by positivity
    have a2 : 0 ≤ t ^ 50000 := by positivity
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) a1) (le_mul_of_one_le_left a2 (by linarith [abs_nonneg Ks]))) hXbn
  have hAD : 0 ≤ (timeA t + timeD t) / t := div_nonneg (by simp only [timeA, timeD]; positivity) h0.le
  have hlip := D.lipschitz_infDist Z
  have nn : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'), 0 ≤ Metric.infDist (blockOne z) (D.tube Z) := fun z => Metric.infDist_nonneg
  refine ⟨T₁, T₁ + (timeA t + timeD t) / t, hT₁, rfl, fun u hu => ?_, fun u hu => ?_, Ω, inferInstance, P, inferInstance, lab, X ((timeA t + timeD t) / t), Xb ((timeA t + timeD t) / t),
    hlab, (hXq _ hAD).symm, (tiny _ ⟨hAD, le_rfl⟩).2, ?_⟩
  · refine (Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) ?_ (ae_of_all _ fun z => ?_))).trans (hearly u hu)
    · have h1 : LipschitzWith 1 fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => ‖blocks z‖ := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact (abs_norm_sub_norm_le (blocks x) (blocks y)).trans (norm_blocks_le (x - y))
      exact (memLp_of_lipschitz h1 (q u)).integrable_sq
    · refine pow_le_pow_left₀ (nn z) ?_ 2
      have h2 : (0 : Blk J e) ∈ D.tube Z := by
        have := D.isProbabilityMeasure_sites
        obtain ⟨i⟩ := nonempty_of_isProbabilityMeasure (∑ i, ∑ j, ENNReal.ofReal (D.S.a i * D.S'.a j) • Measure.dirac (i, j) : Measure (Fin D.S.n × Fin D.S'.n))
        exact mem_iUnion.2 ⟨i.1, .inl (.inl rfl)⟩
      refine (Metric.infDist_le_dist_of_mem h2).trans ?_
      rw [dist_zero_right]; exact norm_blockOne_le z
  · have hv : u - T₁ ∈ Icc 0 ((timeA t + timeD t) / t) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have e1 : q u = lawOf (X (u - T₁)) := by rw [← hXq _ hv.1, add_sub_cancel]
    rw [e1]
    refine (sqrt_integral_lipschitz_sq_le hlip _ (lawOf (Xb (u - T₁)))).trans (add_le_add ?_ ((dist_lawOf_le _ _).trans (tiny _ hv).2))
    obtain ⟨τ, h1⟩ := near _ hv
    refine sqrt_integral_sq_le_of_ae hlip.continuous nn (by positivity) ?_
    filter_upwards [h1] with w hw
    have h2 : Z τ (lab w).1.1 ∈ D.tube Z := mem_iUnion.2 ⟨(lab w).1.1, .inr ⟨τ, rfl⟩⟩
    refine (Metric.infDist_le_dist_of_mem h2).trans (le_trans ?_ hw)
    rw [dist_eq_norm]
    exact (norm_blockOne_le (Xb (u - T₁) w - D.path Z Z' (cutL Λ t) τ (lab w))).trans (norm_blocks_le _)
  · rw [add_comm (timeA t)]; exact c2

end SGF.EndText
