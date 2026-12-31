module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Flow.PerturbedDefs
public import SinkhornGradientFlow.Flow.EndHypotheses
import SinkhornGradientFlow.Flow.ConfinePolygon
import SinkhornGradientFlow.Flow.LateLabels
import SinkhornGradientFlow.Flow.FlowStage
import SinkhornGradientFlow.Flow.IterateBefore
import SinkhornGradientFlow.Flow.IterateTail
import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Flow.LabelProduct

/-! # The mass near the curves at every step, from the statements of Lemma C.10 and Proposition C.11, l. 18574–18719 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

/-- the first mesh point after `T`, l. 18612 -/
theorem exists_first_mesh {h : ℕ → ℝ} {h₀ T : ℝ} (hT : 0 ≤ T) (h0 : 0 ≤ h₀) (hh : ∀ j, 0 < h j ∧ h j ≤ h₀) {k : ℕ} (hk : T ≤ time h k) :
    ∃ n ≤ k, T ≤ time h n ∧ time h n ≤ T + h₀ := by
  classical
  have he : ∃ n, T ≤ time h n := ⟨k, hk⟩
  refine ⟨Nat.find he, Nat.find_min' he hk, Nat.find_spec he, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find he) with hn | hn
  · rw [hn]; simp only [time, Finset.range_zero, Finset.sum_empty]; linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h1 : time h m < T := not_le.1 (Nat.find_min he (by omega))
    rw [hm, Nat.succ_eq_add_one, time_succ]
    linarith [(hh m).2]

variable {J e e' : ℕ} [NeZero J]

theorem near_tube_of (HS : StartupText) (HC : SlowConfinementText) (D : Setup J e e') {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hD : ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧ HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z))
    (K : ℝ) {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ Z Z', D.OrbitPair K t ε Z Z' → ∃ pt, D.IsPerturbed ξ t pt ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ∃ h₀ δ₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ ∀ g q₀ p' : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
        g.meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) → dist q₀ g + dist p' pt < δ₀ →
        GaussianMomentLE a₀ C₀ p'.meas → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
          (iterate ε p' h q₀ k).meas.real {z | r < Metric.infDist (blockOne z) (D.tube Z)} ≤ 1 / 100 := by
  obtain ⟨Ct, HT⟩ := iterate_tail (V := Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) ha C₀
  obtain ⟨Λ₀, HP⟩ := confine_polygon_of HC D ha C₀ Ct
  obtain ⟨Ks, HF⟩ := flow_stage_of HS D (le_max_left 1000 Λ₀) hξ hξ1 hD K
  have lim : ∀ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ≤ r / 40 := fun c => by
    have : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds (by positivity))
  filter_upwards [HF, HP _ (le_max_right 1000 Λ₀), lim |Ks|, lim 1, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))]
    with t HF HP hK hrt h0 ht9 ε hε Z Z' hO
  have h0 : 0 < t := h0
  have ht9 : t ≤ 1 / 100 := ht9
  have ht1 : t ≤ 1 := by linarith
  have pw : ∀ {n : ℕ}, n ≠ 0 → t ^ n ≤ t := fun h => pow_le_of_le_one h0.le ht1 h
  rw [one_mul] at hrt
  obtain ⟨pt, hpt, HF⟩ := HF ε hε Z Z' hO
  refine ⟨pt, hpt, ?_⟩
  obtain ⟨δ₂, hδ₂, h₂, hh₂, hh₂1, HP⟩ := HP ε hε pt hpt.close
  filter_upwards [HF, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (one_pos : (0 : ℝ) < 1))] with σ HF hσ hσ1
  have hσ : 0 < σ := hσ
  have hm : (0 : ℝ) < 0.91 := by norm_num
  have cp : IsStronglyLogConcave 0.91 pt := mem_targetClass_isStronglyLogConcave (by linarith) hpt.curvature
  have ms : Measurable fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => σ • z := measurable_id.const_smul σ
  have : IsProbabilityMeasure ((stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map fun z => σ • z) :=
    (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  obtain ⟨g₀, hg₀⟩ := exists_law_of_memLp (μ := (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map fun z => σ • z)
    ((memLp_map_measure_iff (g := fun x => x) aestronglyMeasurable_id ms.aemeasurable).2 ((IsGaussian.memLp_two_id).const_smul σ))
  obtain ⟨q, hq, hq0⟩ := exists_isFlow (ε := fun _ => ε) continuous_const hm cp g₀
  obtain ⟨T₁, T₂, hT₁, hT₂, near1, near2, Ω₂, _, P₂, _, lab, XT, Xb, hlab, hXT, hXTb, hXb⟩ := HF q hq (by rw [hq0, hg₀])
  have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div h0).2 ht1)
  have hAD : 0 ≤ (timeA t + timeD t) / t := div_nonneg (by simp only [timeA, timeD]; positivity) h0.le
  have hT : 0 ≤ T₂ := by linarith
  have n1 : 0 ≤ t ^ 28 := by positivity
  have small1 : Ks * t ^ 4655 ≤ r / 20 := by
    have h1 : Ks * t ^ 4655 ≤ |Ks| * t := mul_le_mul (le_abs_self Ks) (pw (by norm_num)) (by positivity) (abs_nonneg Ks)
    linarith
  have small2 : t ^ 28 + t ^ 1000 ≤ r / 20 := by linarith [pw (show 28 ≠ 0 by norm_num), pw (show 1000 ≠ 0 by norm_num)]
  have small3 : t ^ (17 / 4 : ℝ) ≤ r := by
    have := Real.rpow_le_rpow_of_exponent_ge h0 ht1 (show (1 : ℝ) ≤ 17 / 4 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hη : 0 < min (r / 20) (t ^ 900) := lt_min (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁, h₁, hh₁, hh₁1, HB⟩ := iterate_before ε hm cp hq T₂ hT hη (min_le_left _ _)
  refine ⟨min h₁ h₂, min δ₁ δ₂, lt_min hh₁ hh₂, (min_le_left _ _).trans hh₁1, lt_min hδ₁ hδ₂, fun g q₀ p' hg hd hmom h hh k => ?_⟩
  have hgg : g = q 0 := by rw [hq0]; exact PTwo.ext_meas (hg.trans hg₀.symm)
  have hd1 : dist q₀ (q 0) + dist p' pt < δ₁ := by rw [← hgg]; exact hd.trans_le (min_le_left _ _)
  have hh1 : ∀ j, 0 < h j ∧ h j ≤ h₁ := fun j => ⟨(hh j).1, (hh j).2.trans (min_le_left _ _)⟩
  have hh2 : ∀ j, 0 < h j ∧ h j ≤ h₂ := fun j => ⟨(hh j).1, (hh j).2.trans (min_le_right _ _)⟩
  have hd2 : dist q₀ g + dist p' pt < δ₂ := hd.trans_le (min_le_right _ _)
  have hlip := D.lipschitz_infDist Z
  rcases lt_or_ge (time h k) T₂ with hk | hk
  · -- before `T₂`
    refine (HB q₀ p' hd1 h hh1 k).2.2 _ hlip (fun _ => Metric.infDist_nonneg) (fun u hu => ?_) hk
    rcases le_total u T₁ with h3 | h3
    · exact (near1 u ⟨hu.1, h3⟩).trans small1
    · exact (near2 u ⟨h3, hu.2⟩).trans small2
  · -- after `T₂`
    obtain ⟨n, hnk, hn1, hn2⟩ := exists_first_mesh hT hh₁.le hh1 hk
    have hdn := (HB q₀ p' hd1 h hh1 n).2.1 hn1 hn2
    obtain ⟨Ω, _, P, _, b, hb, X, X₀, eX₀, dX₀, eX, rX, dXn⟩ := exists_late_labels ε p' h q₀ g n XT
    have tail := HT t h0 ht1 ε hε p' hmom h (fun j => ⟨(hh j).1.le, (hh2 j).2.trans hh₂1⟩) Ω P X X₀ σ δ₂ hσ.le hσ1 (by rw [eX₀, hg])
      (by rw [dX₀]; linarith [dist_nonneg (x := p') (y := pt)]) rX
    have eXb := Lp.coeFn_compMeasurePreserving Xb hb
    have mgoal : Measurable (D.goal (cutL (max 1000 Λ₀) t)) := measurable_joint_labels D.S.x D.S'.x _
    have fin := (HP p' (by linarith [dist_nonneg (x := q₀) (y := g)]) hmom (fun j => h (n + j)) (fun j => hh2 _) Ω P (fun w => lab (b w)) (fun j => X (n + j)) (Lp.compMeasurePreserving b hb Xb)
      (hlab.comp ⟨hb.measurable.aemeasurable, hb.map_eq⟩) (fun j => rX (n + j)) (fun j F hF => (tail (n + j)).2 F hF) ?_ ?_).2 (k - n)
    · have hnk' : n + (k - n) = k := by omega

      rw [hnk'] at fin
      have mS : MeasurableSet {z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') | r < Metric.infDist (blockOne z) (D.tube Z)} :=
        measurableSet_lt measurable_const hlip.continuous.measurable
      rw [← eX k, lawOf_meas, measureReal_def, Measure.map_apply (Lp.stronglyMeasurable (X k)).measurable mS]
      refine le_trans (measureReal_mono fun w hw => ?_) (fin.trans ((pw (by norm_num)).trans ht9))
      have h3 : D.S.x (lab (b w)).1.1 ∈ D.tube Z := mem_iUnion.2 ⟨(lab (b w)).1.1, .inl (.inr rfl)⟩
      have h4 : r < Metric.infDist (blockOne (X k w)) (D.tube Z) := hw
      have h5 := Metric.infDist_le_dist_of_mem h3 (x := blockOne (X k w))
      rw [dist_eq_norm] at h5
      exact small3.trans (h4.le.trans h5)
    · change ‖X n - _‖ ≤ _
      have h3 : ‖Lp.compMeasurePreserving b hb XT - Lp.compMeasurePreserving b hb Xb‖ ≤ t ^ 1000 := by rw [← map_sub, Lp.norm_compMeasurePreserving]; exact hXTb
      have h4 : t ^ 1000 ≤ t ^ 900 := pow_le_pow_of_le_one h0.le ht1 (by norm_num)
      rw [hXT] at dXn
      calc ‖X n - Lp.compMeasurePreserving b hb Xb‖ = ‖(X n - Lp.compMeasurePreserving b hb XT) + (Lp.compMeasurePreserving b hb XT - Lp.compMeasurePreserving b hb Xb)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ 2 * t ^ 900 + t ^ 900 := (norm_add_le _ _).trans (add_le_add (dXn.trans_le (hdn.trans (by linarith [min_le_right (r / 20) (t ^ 900)]))) (h3.trans h4))
        _ = 3 * t ^ 900 := by ring
    · have mF : AEStronglyMeasurable (fun w => Xb w - D.goal (cutL (max 1000 Λ₀) t) (lab w)) P₂ :=
        (Lp.aestronglyMeasurable Xb).sub (mgoal.comp_aemeasurable hlab.aemeasurable).aestronglyMeasurable
      rw [← eLpNorm_comp_measurePreserving mF hb] at hXb
      refine le_trans (eLpNorm_congr_ae ?_).le hXb
      filter_upwards [eXb] with w hw
      rw [hw]; rfl

end SGF.EndText
