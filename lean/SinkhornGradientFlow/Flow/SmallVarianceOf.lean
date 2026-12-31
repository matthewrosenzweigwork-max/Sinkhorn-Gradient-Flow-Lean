module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Flow.EndHypotheses
import SinkhornGradientFlow.Flow.EndTransport
import SinkhornGradientFlow.Flow.EndMass
import SinkhornGradientFlow.Flow.OrbitTube
import SinkhornGradientFlow.Flow.EndSetupExists
import SinkhornGradientFlow.Flow.StartLabels
import SinkhornGradientFlow.Flow.Isometry
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Flow.LabelProduct
import SinkhornGradientFlow.Independent.TargetJoint
import SinkhornGradientFlow.Generic.GaussianFamily
import SinkhornGradientFlow.Generic.LogRatio
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Proposition 7.1 from the statements of Lemma C.10 and Proposition C.11, l. 18338–18719

The choices are made in the order `d`, `δ`, `ξ`, the arrays, `r`, `t`, `(ε, p, Γ)`, `σ`, `(h₀, δ₀)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
open EndText

theorem small_initial_variance_of (HS : StartupText) (HC : SlowConfinementText) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (C : ℕ) (I : Finset (Fin d)),
    0 < m₀ ∧ 2 ≤ I.card ∧ ∀ r : ℝ, 0 < r → r < 1 →
    ∃ (ε : Coeff) (p : PTwo (E d)) (Γ : Fin C → ℝ → E d),
      p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ i, ContinuousOn (Γ i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∉ I, Γ i s j = 0) ∧
      ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ C ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ h₀ δ₀ a₀ C₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < a₀ ∧ a₀ < m₀ / 8 ∧
        ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ ∧
        ∀ (g : PTwo (E d)), g.meas = scaledGaussian d σ → ∀ (N M : ℕ) [NeZero N] [NeZero M]
          (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) g + dist (empirical y) p < δ₀ →
          ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ →
          ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
          0.98 ≤ (iterate ε (empirical y) h (empirical x) k).meas.real
            {x | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
              dist (WithLp.toLp 2 fun j => if j ∈ I then x j else 0) (Γ i s) ≤ r} := by
  filter_upwards [exists_setup] with d hd δ hδ
  set ξ : ℝ := min (1 / 200) (δ / (2 + δ)) with hξdef
  have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
  have hξ2 : ξ ≤ 1 / 200 := min_le_left _ _
  have hξ1 : ξ < 0.01 := lt_of_le_of_lt hξ2 (by norm_num)
  have hξδ : 1 + ξ ≤ (1 + δ) * (1 - ξ) := by
    have h1 := (le_div_iff₀ (by linarith : 0 < 2 + δ)).1 (min_le_right (1 / 200) (δ / (2 + δ)))
    rw [← hξdef] at h1; linarith
  obtain ⟨J, e, e', _, D, hdim, h2, -, hD⟩ := hd ξ hξ hξ1
  obtain ⟨K, HO⟩ := D.exists_orbitPair
  obtain ⟨Kl, HK⟩ := D.exists_curves K
  obtain ⟨T, I, hI, hT0, hTb⟩ := exists_coordinates (ι₁ := Fin (J - 1) ⊕ Fin e) (ι₂ := Fin (J - 1) ⊕ Fin e') (d := d) (by simpa using hdim)
  obtain ⟨C₀, hC₀⟩ := exists_moment_class (E d) (m := 1 - 3 * ξ / 4) (L := 1 + 3 * ξ / 4) (by linarith) (by linarith)
  set S : ℕ := max D.S.n ⌈Kl⌉₊ with hS
  have hn : 0 < D.S.n := by
    have := D.isProbabilityMeasure_sites
    obtain ⟨i⟩ := nonempty_of_isProbabilityMeasure (∑ i, ∑ j, ENNReal.ofReal (D.S.a i * D.S'.a j) • Measure.dirac (i, j) : Measure (Fin D.S.n × Fin D.S'.n))
    exact i.1.pos
  refine ⟨1 - ξ, S, I, by linarith, by rw [hI]; simpa using h2, fun r hr hr1 => ?_⟩
  have ha₀ : 0 < (1 - ξ) / 16 := by linarith
  have cov : ∀ᶠ t in 𝓝[>] (0 : ℝ), D.θ₀ * t ≤ 1 / 2 := by
    have : Tendsto (fun t : ℝ => D.θ₀ * t) (𝓝 0) (𝓝 (D.θ₀ * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds (by norm_num))
  have e0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 := eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos)
  obtain ⟨t, HO, HK, HN, cov, h0, ht1⟩ := (HO.and (HK.and ((near_tube_of HS HC D hξ hξ1 hD K ha₀ C₀ hr hr1).and (cov.and (e0.and e1))))).exists
  have h0 : 0 < t := h0
  set ε : Coeff := ⟨t⁻¹, inv_pos.2 h0⟩ with hε
  obtain ⟨Z, Z', hO⟩ := HO ε rfl
  obtain ⟨Γ, cΓ, eΓ, lΓ⟩ := HK ε rfl Z Z' hO
  obtain ⟨pt, hpt, HN⟩ := HN ε rfl Z Z' hO
  set A := T.toAffineIsometryEquiv with hA
  have hAT : ∀ z, A z = T z := fun _ => rfl
  -- the curves in the coordinates of `ℝ^d`
  have iso : Isometry fun x : Blk J e => T (joint x (0 : Blk J e') 0) := T.isometry.comp (Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, joint_sub, sub_self, sub_self]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Target.normSq_split, Target.blockOne_joint, Target.blockTwo_joint, Target.lastCoord_joint]; simp)
  let Γ' : Fin S → ℝ → E d := fun i s => if hi : i.1 < D.S.n then T (joint (Γ ⟨i.1, hi⟩ s) 0 0) else 0
  have Γpos : ∀ (i : Fin S) (hi : i.1 < D.S.n), Γ' i = fun s => T (joint (Γ ⟨i.1, hi⟩ s) 0 0) := fun i hi => funext fun s => dif_pos hi
  have Γneg : ∀ (i : Fin S), ¬ i.1 < D.S.n → Γ' i = fun _ => 0 := fun i hi => funext fun s => dif_neg hi
  refine ⟨ε, PTwo.mapIso A pt, Γ', targetClass_mono (mapIso_mem_targetClass A (by exact le_top) hpt.curvature) (by linarith) (by linarith), hpt.analytic.mapIso A, ?_, fun v => ?_, fun i => ?_, ?_, ?_⟩
  · rw [integral_id_mapIso, hpt.centered]; exact T.map_zero
  · have h1 : covarianceBilin (PTwo.mapIso A pt).meas v v = (1 - D.θ₀ * t ^ 30) * ‖blocks (T.symm v)‖ ^ 2 + D.B ^ 2 * lastCoord (T.symm v) ^ 2 := by
      rw [covarianceBilin_mapIso, hpt.covariance, real_inner_self_eq_norm_sq, sq (lastCoord _)]
    have h3 : ‖v‖ ^ 2 = ‖blocks (T.symm v)‖ ^ 2 + lastCoord (T.symm v) ^ 2 := by
      rw [← T.symm.norm_map v]
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [blocks, lastCoord]
    have h4 : 0 ≤ D.θ₀ * t ^ 30 := mul_nonneg D.theta_pos.le (by positivity)
    have h5 : D.θ₀ * t ^ 30 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (pow_le_of_le_one h0.le ht1 (by norm_num)) D.theta_pos.le).trans cov
    have h6 := D.pair.gt
    have h7 := D.pair.lt
    rw [h1, h3]
    constructor <;> nlinarith [sq_nonneg ‖blocks (T.symm v)‖, sq_nonneg (lastCoord (T.symm v))]
  · by_cases hi : i.1 < D.S.n
    · rw [Γpos i hi]
      exact ⟨iso.continuous.comp_continuousOn (cΓ _), fun s _ j hj => hT0 _ j hj⟩
    · rw [Γneg i hi]
      exact ⟨continuousOn_const, fun s _ j _ => rfl⟩
  · -- total length
    have h1 : ∀ i : Fin S, eVariationOn (Γ' i) (Icc 0 1) ≤ if hi : i.1 < D.S.n then eVariationOn (Γ ⟨i.1, hi⟩) (Icc 0 1) else 0 := fun i => by
      by_cases hi : i.1 < D.S.n
      · rw [dif_pos hi, Γpos i hi]
        have h3 := (iso.lipschitz.lipschitzOnWith (s := univ)).comp_eVariationOn_le (mapsTo_univ (Γ ⟨i.1, hi⟩) (Icc (0 : ℝ) 1))
        rw [ENNReal.coe_one, one_mul] at h3
        exact h3
      · rw [dif_neg hi, Γneg i hi]
        exact (eVariationOn.constant_on (subsingleton_singleton.anti (image_subset_iff.2 fun _ _ => rfl))).le
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    have h2 : ∑ i : Fin S, (if hi : i.1 < D.S.n then eVariationOn (Γ ⟨i.1, hi⟩) (Icc 0 1) else 0) = ∑ i, eVariationOn (Γ i) (Icc 0 1) := by
      have h3 := sum_extend_zero (le_max_left D.S.n ⌈Kl⌉₊) fun i => eVariationOn (Γ i) (Icc 0 1)
      exact h3
    rw [h2]
    refine lΓ.trans ((ENNReal.ofReal_le_ofReal (Nat.le_ceil Kl)).trans ?_)
    rw [ENNReal.ofReal_natCast]
    exact Nat.cast_le.2 (le_max_right _ _)
  · filter_upwards [HN] with σ HN
    obtain ⟨h₀, δ₀, hh₀, hh₁, hδ₀, HN⟩ := HN
    refine ⟨h₀, δ₀, (1 - ξ) / 16, C₀, hh₀, hh₁, hδ₀, ha₀, by linarith, ?_, fun g hg N M _ _ x y hxy hy h hh k => ?_⟩
    · exact hC₀ _ (mapIso_mem_targetClass A (by exact le_top) hpt.curvature) (by rw [integral_id_mapIso, hpt.centered]; exact T.map_zero) _ (by linarith)
    · -- back to the blocks
      set q₀ := PTwo.mapIso A.symm (empirical x) with hq₀
      set p' := PTwo.mapIso A.symm (empirical y) with hp'
      have e1 : empirical x = PTwo.mapIso A q₀ := (PTwo.mapIso_mapIso_symm A _).symm
      have e2 : empirical y = PTwo.mapIso A p' := (PTwo.mapIso_mapIso_symm A _).symm
      have d1 : dist q₀ (PTwo.mapIso A.symm g) = dist (empirical x) g := dist_mapIso _ _ _
      have d2 : dist p' pt = dist (empirical y) (PTwo.mapIso A pt) := by rw [e2, dist_mapIso]
      have hg' : (PTwo.mapIso A.symm g).meas = (stdGaussian (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))).map (fun z => σ • z) := by
        rw [PTwo.mapIso_meas, hg, scaledGaussian, Measure.map_map A.symm.continuous.measurable (by fun_prop), ← stdGaussian_map T.symm,
          Measure.map_map (by fun_prop) T.symm.continuous.measurable]
        congr 1
        funext z
        exact T.symm.map_smul σ z
      have hm : GaussianMomentLE ((1 - ξ) / 16) C₀ p'.meas := by
        rw [hp', PTwo.mapIso_meas]
        exact (gaussianMomentLE_empirical hy).map_isometry T.symm
      have fin := HN (PTwo.mapIso A.symm g) q₀ p' hg' (by rw [d1, d2]; exact hxy) hm h hh k
      rw [e1, e2, iterate_mapIso, PTwo.mapIso_meas]
      set μ := (iterate ε p' h q₀ k).meas with hμ
      have mφ : Measurable fun z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') => Metric.infDist (blockOne z) (D.tube Z) := by
        have : Measurable (blockOne : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → _) := by unfold blockOne; fun_prop
        exact measurable_infDist.comp this
      have h3 : (0.98 : ℝ) ≤ μ.real {z | Metric.infDist (blockOne z) (D.tube Z) ≤ r} := by
        have h4 := measureReal_compl (μ := μ) (measurableSet_lt measurable_const mφ : MeasurableSet {z | r < Metric.infDist (blockOne z) (D.tube Z)})
        rw [probReal_univ] at h4
        have h5 : {z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') | r < Metric.infDist (blockOne z) (D.tube Z)}ᶜ = {z | Metric.infDist (blockOne z) (D.tube Z) ≤ r} := by
          ext z; simp
        rw [← h5, h4]; norm_num at fin ⊢; linarith
      refine h3.trans (le_trans (measureReal_mono fun z hz => ?_) (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply A.continuous.measurable.aemeasurable _)))
      have h4 : Metric.infDist (blockOne z) (⋃ i, Γ i '' Icc 0 1) ≤ r := by rw [← eΓ]; exact hz
      obtain ⟨i, s, hs, hi⟩ := exists_near_curve cΓ hn h4
      refine ⟨⟨i.1, i.2.trans_le (le_max_left _ _)⟩, s, hs, ?_⟩
      rw [Γpos _ i.2]
      change dist (WithLp.toLp 2 fun j => if j ∈ I then T z j else 0) _ ≤ r
      rw [hTb]
      exact (iso.dist_eq _ _).trans_le hi

end SGF
