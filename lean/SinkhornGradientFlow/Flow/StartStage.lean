module
public import SinkhornGradientFlow.Flow.PerturbedDefs
public import SinkhornGradientFlow.Flow.EndHypotheses
import SinkhornGradientFlow.Flow.StartPerturbed
import SinkhornGradientFlow.Flow.StartLabels
import SinkhornGradientFlow.Flow.StartTargetSetup
import SinkhornGradientFlow.Flow.PathResidual
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Flow.LabelProduct

/-! # The start from the isotropic Gaussian, l. 18446–18495 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable {J e e' : ℕ} [NeZero J]

theorem pow_rpow_eq {t : ℝ} (h : 0 < t) {n k : ℕ} {x : ℝ} (e : n * x = k) : (t ^ n) ^ x = t ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, e, Real.rpow_natCast]

/-- **l. 18446–18495**, from the statement of Lemma C.10, with the bound of l. 18456 for the Hessian of the log ratio -/
theorem start_stage_ratio_of (HS : StartupText) (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∀ start : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
        start.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t)) →
      ∃ p', D.IsPerturbed ξ t p' ∧ (∃ ρ, HasDensity p'.meas ρ ∧ AnalyticOnNhd ℝ ρ univ ∧ (∀ z, 0 < ρ z) ∧
        ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (ρ z / D.r t z)) z‖ ≤ ξ / 4) ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ ≥ 0, dist (q T₁) start ≤ Ks * t ^ 6860 + t ^ 50000 ∧
          ∀ u ∈ Icc 0 T₁, √(∫ z, ‖blocks z‖ ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655 := by
  have _ := hξ1
  obtain ⟨c₀, K₀, hc₀, hS⟩ := D.exists_isStartTarget
  have : Nonempty ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) := ⟨.inl (.inl ⟨0, by have := D.pair.prime.two_le; omega⟩)⟩
  set M := max K 1 with hM
  have M0 : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨C, t₀, α₀, C0, t00, α00, H⟩ := HS ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) (K := 2 * M) D.pair.pos D.pair.gt D.pair.lt D.theta_pos.le hc₀ D.time_pos hS
  refine ⟨C, ?_⟩
  have hα := eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) (((continuous_pow 4900).tendsto (0 : ℝ)).eventually (Iio_mem_nhds (show (0 : ℝ) ^ 4900 < α₀ by rwa [zero_pow (by norm_num)])))
  filter_upwards [D.eventually_dist_clip_le hΛ, hα, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos),
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds D.time_pos), eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds t00)] with t hclip hα h0 ht1 htt htt0 ε hε Z Z' hO start hstart
  have h0 : 0 < t := h0
  have hα : t ^ 4900 < α₀ := hα
  have ht : t ∈ Ioo 0 D.t₁ := ⟨h0, htt⟩
  have hA : 0 ≤ timeA t := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div h0).2 ht1))
  have hexp : Real.exp (-0.98 * timeA t) = t ^ 4900 := by
    rw [← exp_neg_mul_log h0]; congr 1; simp only [timeA]; push_cast; ring
  have α0 : 0 < t ^ 4900 := pow_pos h0 _
  obtain ⟨W, W1, W2, W3, W4⟩ := D.exists_start_vector (K := M) α0 (Z (-timeA t)) (Z' (-timeA t)) (hO.centered₁ _) (hO.centered₂ _)
    (fun i => ((hO.ends₁ _ hA i).1.trans_eq (by rw [hexp])).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) α0.le))
    (fun j => ((hO.ends₂ _ hA j).1.trans_eq (by rw [hexp])).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) α0.le))
  obtain ⟨δ, δ0, hδ⟩ := D.exists_tolerance hξ ht (hD t ht)
  have δm : 0 < min δ (ξ / 4) := lt_min δ0 (by positivity)
  obtain ⟨p', A, m, q1, q2, q3, -, -, -, q4, q5, q6, q7, -, q8⟩ := H t h0 htt0 htt (t ^ 4900) α0 hα W W1 W2 W3 (min δ (ξ / 4)) δm
  refine ⟨p', hδ p' _ q1 q2 q3 q4 q5 q6 fun k hk z => (q7 k hk z).trans_le (min_le_left _ _), ⟨_, q1, fun z hz => (q2 z hz).mul (analytic_splitDensity z hz), fun z => mul_pos (q3 z) (splitDensity_pos D.pair.pos z), fun z => ?_⟩, ?_⟩
  · refine le_trans (le_of_eq ?_) ((q7 2 le_rfl z).le.trans (min_le_right _ _))
    congr 2
    funext y
    rw [div_div_eq_mul_div]
  -- the goal is a law with second moments
  have := isProbabilityMeasure_labelMeasure D
  have : IsProbabilityMeasure (lineGaussian D.B) := isGaussian_gaussianReal 0 _ |>.toIsProbabilityMeasure
  have m1 : Measurable fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (Z (-timeA t) w.1.1) (Z' (-timeA t) w.1.2) w.2 :=
    measurable_joint.comp (((measurable_of_finite _).prodMap (measurable_of_finite _)).prodMap measurable_id)
  have hG : MemLp (fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => w.2) 2 (labelMeasure D.B D.S D.S') := by
    have e2 : (labelMeasure D.B D.S D.S').map Prod.snd = lineGaussian D.B := by
      have := D.isProbabilityMeasure_sites
      rw [labelMeasure, Measure.map_snd_prod, measure_univ, one_smul]
    have h1 : MemLp (fun g : ℝ => g) 2 (lineGaussian D.B) := memLp_id_gaussianReal 2
    rw [← e2] at h1
    exact (memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id measurable_snd.aemeasurable).1 h1
  have l1 : MemLp (fun w : (Fin D.S.n × Fin D.S'.n) × ℝ => joint (Z (-timeA t) w.1.1) (Z' (-timeA t) w.1.2) w.2) 2 (labelMeasure D.B D.S D.S') := by
    refine ((memLp_const (D.size K + D.size K)).add hG.norm).mono' m1.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    exact (norm_joint_le _ _ _).trans (add_le_add (add_le_add ((hO.bounds _).1 _).1 ((hO.bounds _).2 _).1) le_rfl)
  have : IsProbabilityMeasure ((labelMeasure D.B D.S D.S').map fun w => joint (Z (-timeA t) w.1.1) (Z' (-timeA t) w.1.2) w.2) :=
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  obtain ⟨goal, hgoal⟩ := exists_law_of_memLp (μ := (labelMeasure D.B D.S D.S').map fun w => joint (Z (-timeA t) w.1.1) (Z' (-timeA t) w.1.2) w.2)
    ((memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id m1.aemeasurable).2 l1)
  have hd := hclip (Z (-timeA t)) (Z' (-timeA t)) goal start hgoal hstart
  filter_upwards [q8 ε hε goal (hgoal.trans W4.symm)] with σ hσ q hq hq0
  obtain ⟨T, hT, h1, h2⟩ := hσ q hq hq0
  refine ⟨T, hT, (dist_triangle _ goal _).trans (add_le_add (h1.trans_eq ?_) hd), fun u hu => (h2 u hu).trans_eq ?_⟩
  · rw [pow_rpow_eq h0 (k := 6860) (by norm_num)]
  · rw [pow_rpow_eq h0 (k := 4655) (by norm_num)]

/-- **l. 18446–18495**, from the statement of Lemma C.10 -/
theorem start_stage_of (HS : StartupText) (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) (K : ℝ) :
    ∃ Ks : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' →
      ∀ start : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
        start.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) (-timeA t)) →
      ∃ p', D.IsPerturbed ξ t p' ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
        (q 0).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) →
        ∃ T₁ ≥ 0, dist (q T₁) start ≤ Ks * t ^ 6860 + t ^ 50000 ∧
          ∀ u ∈ Icc 0 T₁, √(∫ z, ‖blocks z‖ ^ 2 ∂(q u).meas) ≤ Ks * t ^ 4655 := by
  obtain ⟨Ks, H⟩ := start_stage_ratio_of HS D hΛ hξ hξ1 hD K
  refine ⟨Ks, H.mono fun t h ε hε Z Z' hO start hs => ?_⟩
  obtain ⟨p', h1, -, h2⟩ := h ε hε Z Z' hO start hs
  exact ⟨p', h1, h2⟩

end SGF.EndText
