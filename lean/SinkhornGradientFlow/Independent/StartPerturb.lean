module

public import SinkhornGradientFlow.Independent.StartPerturbB

/-! # Proof of Lemma C.10: the perturbed target and its curvature (lines 17006 to 17023, 17257 to 17267) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- **l. 17006–17023**: the perturbed target: marginals, the three conditional moments, the log ratio, and the
conditional exponential moment; the constants do not depend on `t`, on the target or on `m` -/
theorem perturbed_target {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) :
    (∀ u w : EuclideanSpace ℝ ι, ∫ y, ⟪y, u⟫ * ⟪pertA y, w⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪u, w⟫) ∧
    ∃ C κ₀ : ℝ, 0 < κ₀ ∧ ∀ (t : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ),
      IsStartTarget B θ₀ c₀ K₀ t p r → ∀ κ ≤ κ₀, ∀ m, IsProfile m κ → (∀ z, 0 < pertRatio B r m z) ∧
      ∃ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) ∧
        p'.meas.map firstPart = p.meas.map firstPart ∧ p'.meas.map lastPart = p.meas.map lastPart ∧
        (∀ u, p'.meas[fun z => ⟪firstPart z, u⟫ | MeasurableSpace.comap lastPart inferInstance] =ᵐ[p'.meas]
          fun z => ⟪m (lastPart z / B), u⟫) ∧
        (∀ u w, p'.meas[fun z => ⟪firstPart z, u⟫ * ⟪firstPart z, w⟫ | MeasurableSpace.comap lastPart inferInstance]
          =ᵐ[p'.meas] fun _ => (1 - θ₀ * t ^ 30) * ⟪u, w⟫) ∧
        (∀ u, ∫ z, ⟪firstPart z, u⟫ * lastPart z ∂p'.meas = 0) ∧
        (∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (pertRatio B r m z / r z)) z‖ ≤ C * κ) ∧
        Integrable (fun z => Real.exp (‖firstPart z‖ ^ 2 / 4)) p'.meas ∧
        p'.meas[fun z => Real.exp (‖firstPart z‖ ^ 2 / 4) | MeasurableSpace.comap lastPart inferInstance] ≤ᵐ[p'.meas]
          fun _ => C := by
  refine ⟨integral_inner_pertA, ?_⟩
  obtain ⟨Cl, κ₀, Cl0, κ00, hl⟩ := log_ratio_bound ι (K₀ := K₀) hB hc₀
  set Me : ℝ := ∫ y, Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) with hMe
  set C' : ℝ := 3 / 2 * max 1 K₀ with hC'
  have C'0 : 0 < C' := mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))
  have Me0 : 0 ≤ Me := integral_nonneg fun _ => (Real.exp_pos _).le
  have iMe : Integrable (fun y : EuclideanSpace ℝ ι => Real.exp (‖y‖ ^ 2 / 4)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [stdGaussian_eq_gaussDensity, integrable_withDensity_iff
      (contDiff_gaussDensity (ι := ι)).continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι) (b := (1 / 4 : ℂ))
      (by norm_num) 0 0).norm
    refine (h.const_mul ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι)).congr (.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussDensity_pos y).le, zero_mul, add_zero, Complex.norm_exp]
    have e : (-(1 / 4 : ℂ) * (‖y‖ : ℂ) ^ 2).re = -(1 / 4) * ‖y‖ ^ 2 := by
      rw [show -(1 / 4 : ℂ) * (‖y‖ : ℂ) ^ 2 = ((-(1 / 4) * ‖y‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [e]
    unfold gaussDensity
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  refine ⟨max Cl (C' * Me), κ₀, κ00, fun t p r hp κ hκ m hm => ?_⟩
  have κ0 : 0 ≤ κ := (norm_nonneg _).trans (hm.bound 0 (Nat.zero_le _) 0)
  have cr : ContDiff ℝ 2 r := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hp.analytic x (mem_univ _)).contDiffAt
  have rp : ∀ z, 0 < r z := fun z => hc₀.trans_le (hp.lower z)
  have rK : ∀ z, r z ≤ max 1 K₀ := fun z => by
    have := hp.upper 0 (Nat.zero_le _) z
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (rp z).le] at this
    exact this.trans (le_max_right _ _)
  obtain ⟨qs, clog, prod, bnd⟩ := hl r cr hp.lower hp.upper κ κ0 hκ m hm
  have qb : ∀ z, 0 < 1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹ ∧
      1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹ ≤ 3 / 2 := fun z => by
    have := abs_le.1 (qs z)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have pos : ∀ z, 0 < pertRatio B r m z := fun z => by
    rw [prod]
    exact mul_pos (rp z) (qb z).1
  have pK : ∀ z, pertRatio B r m z ≤ C' := fun z => by
    rw [prod, hC', mul_comm (3 / 2 : ℝ)]
    exact mul_le_mul (rK z) (qb z).2 (qb z).1.le (zero_le_one.trans (le_max_left _ _))
  refine ⟨pos, ?_⟩
  have cm : Continuous m := continuous_iff_continuousAt.2 fun x => (hm.analytic x (mem_univ _)).continuousAt
  have mm : ∀ x, ‖m x‖ ≤ κ := fun x => by
    have := hm.bound 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero] at this
  have mpert : Measurable (pertRatio B r m) := by
    unfold pertRatio
    exact cr.continuous.measurable.add ((continuous_pertA.measurable.comp measurable_firstPart).inner
      (cm.measurable.comp (measurable_lastPart.div_const B)))
  set ρ : EuclideanSpace ℝ ι × ℝ → ℝ := fun w => r (Lm w) with hρ
  set ρ' : EuclideanSpace ℝ ι × ℝ → ℝ := fun w => pertRatio B r m (Lm w) with hρ'
  have mρ : Measurable ρ := cr.continuous.measurable.comp measurable_Lm
  have mρ' : Measurable ρ' := mpert.comp measurable_Lm
  have ρ0 : ∀ w, 0 ≤ ρ w := fun w => (rp _).le
  have ρ'0 : ∀ w, 0 ≤ ρ' w := fun w => (pos _).le
  have ρC : ∀ w, ρ w ≤ max 1 K₀ := fun w => rK _
  have ρ'C : ∀ w, ρ' w ≤ C' := fun w => pK _
  have split : ∀ y h, ρ' (y, h) = ρ (y, h) + ⟪pertA y, m (h / B)⟫ := fun y h => rfl
  have pm : p.meas = (dens B ρ).map Lm :=
    hp.density.trans (withDensity_split hB cr.continuous.measurable fun z => (rp z).le)
  -- mass one on the fibres
  have mass : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by
    have a := hp.last_marginal
    rw [pm, map_lastPart_image mρ] at a
    have m1 : Measurable fun h => ∫⁻ y, ENNReal.ofReal (ρ (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) :=
      mρ.ennreal_ofReal.lintegral_prod_left'
    have b := (withDensity_eq_iff_of_sigmaFinite (μ := lineGaussian B) m1.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))).1 (a.trans withDensity_one.symm)
    filter_upwards [b] with h hh
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => ρ0 _)
      (show Measurable fun y => ρ (y, h) from mρ.comp measurable_prodMk_right).aestronglyMeasurable, hh,
      ENNReal.toReal_one]
  have iρ : ∀ (h : ℝ) (F : EuclideanSpace ℝ ι → ℝ), Integrable F (stdGaussian (EuclideanSpace ℝ ι)) →
      Integrable (fun y => ρ (y, h) * F y) (stdGaussian (EuclideanSpace ℝ ι)) := fun h F iF =>
    iF.bdd_mul (c := max 1 K₀) (show Measurable fun y => ρ (y, h) from
      mρ.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_of_nonneg (ρ0 _)]
      exact ρC _)
  have iA : ∀ (v : EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ), Integrable F (stdGaussian (EuclideanSpace ℝ ι)) →
      Integrable (fun y => ⟪pertA y, v⟫ * F y) (stdGaussian (EuclideanSpace ℝ ι)) := fun v F iF =>
    iF.bdd_mul (c := cA ι * ‖v‖) (continuous_pertA.inner continuous_const).aestronglyMeasurable
      (.of_forall fun y => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pertA_le y) (norm_nonneg _)))
  have split_int : ∀ (h : ℝ) (F : EuclideanSpace ℝ ι → ℝ), Integrable F (stdGaussian (EuclideanSpace ℝ ι)) →
      ∫ y, ρ' (y, h) * F y ∂stdGaussian (EuclideanSpace ℝ ι)
        = (∫ y, ρ (y, h) * F y ∂stdGaussian (EuclideanSpace ℝ ι))
          + ∫ y, ⟪pertA y, m (h / B)⟫ * F y ∂stdGaussian (EuclideanSpace ℝ ι) := fun h F iF => by
    rw [← integral_add (iρ h F iF) (iA _ F iF)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [split, add_mul]
  have mass' : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ' (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by
    filter_upwards [mass] with h hh
    have a := split_int h (fun _ => 1) (integrable_const _)
    simp only [mul_one] at a
    rw [a, hh]
    have z : ∫ y, ⟪pertA y, m (h / B)⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 :=
      integral_odd fun y => by rw [pertA_neg, inner_neg_left]
    rw [z, add_zero]
  have l2 : ∀ u : EuclideanSpace ℝ ι, MemLp (fun y => ⟪y, u⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) := fun u =>
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).inner_const u
  have i1 : ∀ u : EuclideanSpace ℝ ι, Integrable (fun y => ⟪y, u⟫) (stdGaussian (EuclideanSpace ℝ ι)) := fun u =>
    (l2 u).integrable one_le_two
  have i2 : ∀ u w : EuclideanSpace ℝ ι, Integrable (fun y => ⟪y, u⟫ * ⟪y, w⟫) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun u w => (l2 u).integrable_mul (l2 w)
  have mfp : ∀ u : EuclideanSpace ℝ ι, Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ⟪firstPart z, u⟫ :=
    fun u => measurable_firstPart.inner measurable_const
  have pp : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  have pimg : IsFiniteMeasure ((dens B ρ).map Lm) := pm ▸ inferInstance
  have mean' : ∀ u : EuclideanSpace ℝ ι, ∀ᵐ h ∂lineGaussian B,
      ∫ y, ρ' (y, h) * ⟪y, u⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m (h / B), u⟫ := by
    intro u
    have z := ae_fibre_of_condExp mρ ρ0 ρC (mfp u) (c := 0) ((i1 u).comp_fst _) mass
      (pm ▸ hp.cond_mean u)
    filter_upwards [z] with h hh
    have hh' : ∫ y, ρ (y, h) * ⟪y, u⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := hh
    rw [split_int h _ (i1 u), hh', zero_add]
    refine Eq.trans ?_ ((integral_inner_pertA u (m (h / B))).trans (real_inner_comm _ _))
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  have second' : ∀ u w : EuclideanSpace ℝ ι, ∀ᵐ h ∂lineGaussian B,
      ∫ y, ρ' (y, h) * (⟪y, u⟫ * ⟪y, w⟫) ∂stdGaussian (EuclideanSpace ℝ ι) = (1 - θ₀ * t ^ 30) * ⟪u, w⟫ := by
    intro u w
    have z := ae_fibre_of_condExp mρ ρ0 ρC ((mfp u).mul (mfp w)) (c := (1 - θ₀ * t ^ 30) * ⟪u, w⟫)
      ((i2 u w).comp_fst _) mass (pm ▸ hp.cond_cov u w)
    filter_upwards [z] with h hh
    have hh' : ∫ y, ρ (y, h) * (⟪y, u⟫ * ⟪y, w⟫) ∂stdGaussian (EuclideanSpace ℝ ι)
        = (1 - θ₀ * t ^ 30) * ⟪u, w⟫ := hh
    have o : ∫ y, ⟪pertA y, m (h / B)⟫ * (⟪y, u⟫ * ⟪y, w⟫) ∂stdGaussian (EuclideanSpace ℝ ι) = 0 :=
      integral_odd fun y => by
        rw [pertA_neg, inner_neg_left, inner_neg_left, inner_neg_left, neg_mul_neg, neg_mul]
    rw [split_int h _ (i2 u w), hh', o, add_zero]
  -- the perturbed law
  have prob : IsProbabilityMeasure ((dens B ρ').map Lm) := by
    have a := map_lastPart_image (ι := ι) (B := B) mρ'
    have b : (fun h => ∫⁻ y, ENNReal.ofReal (ρ' (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι))
        =ᵐ[lineGaussian B] 1 := by
      filter_upwards [mass'] with h hh
      have ii : Integrable (fun y => ρ' (y, h)) (stdGaussian (EuclideanSpace ℝ ι)) := by
        by_contra c
        rw [integral_undef c] at hh
        exact zero_ne_one hh
      rw [← ofReal_integral_eq_lintegral_ofReal ii (.of_forall fun y => ρ'0 _), hh, ENNReal.ofReal_one,
        Pi.one_apply]
    rw [withDensity_congr_ae b, withDensity_one] at a
    refine ⟨?_⟩
    have c := congrArg (fun μ : Measure ℝ => μ univ) a
    simp only [measure_univ] at c
    rwa [Measure.map_apply measurable_lastPart MeasurableSet.univ, preimage_univ] at c
  have dom : dens B ρ' ≤ ENNReal.ofReal C' • ref ι B := by
    unfold dens
    rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun w => ENNReal.ofReal_le_ofReal (ρ'C w))
  have mom : MemLp id 2 ((dens B ρ').map Lm) := by
    have a : MemLp (fun w : EuclideanSpace ℝ ι × ℝ => w.1) 2 (ref ι B) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).comp_fst _
    have b : MemLp (fun w : EuclideanSpace ℝ ι × ℝ => w.2) 2 (ref ι B) := by
      have : MemLp (id : ℝ → ℝ) 2 (lineGaussian B) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
      exact this.comp_snd _
    have c : MemLp (Lm : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ (ι ⊕ Unit)) 2 (ref ι B) := by
      refine (a.norm.add b.norm).of_le measurable_Lm.aestronglyMeasurable (.of_forall fun w => ?_)
      have e : ‖Lm w‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs,
          sq_abs]
        simp [Lm, withLast, joinE]
      rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      rw [e]
      nlinarith only [mul_nonneg (norm_nonneg w.1) (norm_nonneg w.2)]
    have d : MemLp id 2 ((ref ι B).map (Lm : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ (ι ⊕ Unit))) :=
      (memLp_map_measure_iff (μ := ref ι B) (f := (Lm : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ (ι ⊕ Unit)))
        (g := id) aestronglyMeasurable_id measurable_Lm.aemeasurable).2 c
    refine d.of_measure_le_smul (c := ENNReal.ofReal C') ENNReal.ofReal_ne_top ?_
    rw [← Measure.map_smul _ measurable_Lm.aemeasurable]
    exact Measure.map_mono dom measurable_Lm
  set p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)) := toPTwo ((dens B ρ').map Lm) with hp'
  have pm' : p'.meas = (dens B ρ').map Lm := meas_toPTwo prob mom
  have line' : p'.meas.map lastPart = lineGaussian B := by
    rw [pm', map_lastPart_image mρ']
    have b : (fun h => ∫⁻ y, ENNReal.ofReal (ρ' (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι))
        =ᵐ[lineGaussian B] 1 := by
      filter_upwards [mass'] with h hh
      have ii : Integrable (fun y => ρ' (y, h)) (stdGaussian (EuclideanSpace ℝ ι)) := by
        by_contra c
        rw [integral_undef c] at hh
        exact zero_ne_one hh
      rw [← ofReal_integral_eq_lintegral_ofReal ii (.of_forall fun y => ρ'0 _), hh, ENNReal.ofReal_one,
        Pi.one_apply]
    rw [withDensity_congr_ae b, withDensity_one]
  have pfin : IsFiniteMeasure ((dens B ρ').map Lm) := inferInstance
  -- the integral of `m` over the line vanishes
  have m0 : ∫ h, m (h / B) ∂lineGaussian B = 0 := by
    have e : (lineGaussian B).map (fun h => B⁻¹ * h) = gaussianReal 0 1 := by
      unfold lineGaussian
      refine (gaussianReal_map_const_mul B⁻¹).trans ?_
      rw [mul_zero]
      refine congrArg _ ?_
      apply NNReal.coe_injective
      change B⁻¹ ^ 2 * B ^ 2 = 1
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hB.ne')]
    have a := integral_map (μ := lineGaussian B) (measurable_const_mul B⁻¹).aemeasurable (f := m)
      cm.aestronglyMeasurable
    rw [e, hm.centered] at a
    rw [a]
    exact integral_congr_ae (.of_forall fun h => by
      dsimp only
      rw [div_eq_inv_mul])
  have imB : Integrable (fun h => m (h / B)) (lineGaussian B) :=
    (integrable_const κ).mono' (cm.comp (continuous_id.div_const B)).aestronglyMeasurable
      (.of_forall fun h => mm _)
  have first : p'.meas.map firstPart = p.meas.map firstPart := by
    have e : ∀ σ : EuclideanSpace ℝ ι × ℝ → ℝ, (((dens B σ).map Lm).map firstPart) = (dens B σ).map Prod.fst :=
      fun σ => by
        rw [Measure.map_map measurable_firstPart measurable_Lm]
        rfl
    rw [pm', pm, e, e]
    refine Measure.ext fun T mT => ?_
    have mT' : MeasurableSet (Prod.fst ⁻¹' T : Set (EuclideanSpace ℝ ι × ℝ)) := measurable_fst mT
    have val : ∀ σ : EuclideanSpace ℝ ι × ℝ → ℝ, Measurable σ → (dens B σ).map Prod.fst T
        = ∫⁻ y in T, (∫⁻ h, ENNReal.ofReal (σ (y, h)) ∂lineGaussian B) ∂stdGaussian (EuclideanSpace ℝ ι) := by
      intro σ mσ
      have pre : (Prod.fst ⁻¹' T : Set (EuclideanSpace ℝ ι × ℝ)) = T ×ˢ univ := by
        ext w
        simp
      rw [Measure.map_apply measurable_fst mT]
      unfold dens ref
      rw [withDensity_apply _ mT', pre, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod _ mσ.ennreal_ofReal.aemeasurable]
    rw [val ρ' mρ', val ρ mρ]
    refine lintegral_congr fun y => ?_
    have i3 : Integrable (fun h => ρ (y, h)) (lineGaussian B) :=
      (integrable_const (max 1 K₀)).mono' (show Measurable fun h => ρ (y, h) from
        mρ.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun h => by
        rw [Real.norm_of_nonneg (ρ0 _)]
        exact ρC _)
    have i4 : Integrable (fun h => ρ' (y, h)) (lineGaussian B) :=
      (integrable_const C').mono' (show Measurable fun h => ρ' (y, h) from
        mρ'.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun h => by
        rw [Real.norm_of_nonneg (ρ'0 _)]
        exact ρ'C _)
    rw [← ofReal_integral_eq_lintegral_ofReal i4 (.of_forall fun h => ρ'0 _),
      ← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun h => ρ0 _)]
    refine congrArg _ ?_
    simp only [split]
    have i5 : Integrable (fun h => ⟪pertA y, m (h / B)⟫) (lineGaussian B) := imB.const_inner _
    rw [integral_add i3 i5, integral_inner imB, m0, inner_zero_right, add_zero]
  refine ⟨p', ?_, first, line'.trans hp.last_marginal.symm, fun u => ?_, fun u w => ?_, fun u => ?_,
    fun k hk z => ?_, ?_, ?_⟩
  · change p'.meas = volume.withDensity _
    rw [pm', withDensity_split hB mpert fun z => (pos z).le]
    rfl
  · rw [pm']
    have mg : Measurable fun h => ⟪m (h / B), u⟫ := (cm.measurable.comp (measurable_id.div_const B)).inner
      measurable_const
    have ig : Integrable (fun w : EuclideanSpace ℝ ι × ℝ => ⟪m (w.2 / B), u⟫) (ref ι B) := by
      refine (integrable_const (κ * ‖u‖)).mono' (mg.comp measurable_snd).aestronglyMeasurable (.of_forall fun w => ?_)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (mm _) (norm_nonneg _))
    exact condExp_image mρ' ρ'0 ρ'C mass' (mfp u) ((i1 u).comp_fst _) mg ig (mean' u)
  · rw [pm']
    exact condExp_image mρ' ρ'0 ρ'C mass' ((mfp u).mul (mfp w)) ((i2 u w).comp_fst _) measurable_const
      (integrable_const _) (second' u w)
  · rw [pm']
    have mF : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ⟪firstPart z, u⟫ * lastPart z :=
      (mfp u).mul measurable_lastPart
    rw [integral_map measurable_Lm.aemeasurable mF.aestronglyMeasurable, integral_dens mρ' ρ'0]
    have iw : Integrable (fun w : EuclideanSpace ℝ ι × ℝ => ⟪w.1, u⟫ * w.2) (ref ι B) := by
      have b : Integrable (id : ℝ → ℝ) (lineGaussian B) :=
        (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
      exact (i1 u).mul_prod b
    have i6 : Integrable (fun w => ρ' w * (⟪w.1, u⟫ * w.2)) (ref ι B) := (integrable_dens mρ' ρ'0 ρ'C iw).1
    change ∫ w, ρ' w * (⟪w.1, u⟫ * w.2) ∂ref ι B = 0
    unfold ref at i6 ⊢
    rw [integral_prod_symm _ i6]
    have e : (fun h => ∫ y, ρ' (y, h) * (⟪y, u⟫ * h) ∂stdGaussian (EuclideanSpace ℝ ι))
        =ᵐ[lineGaussian B] fun h => ⟪m (h / B), u⟫ * h := by
      filter_upwards [mean' u] with h hh
      rw [← hh, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun y => (mul_assoc _ _ _).symm)
    rw [integral_congr_ae e]
    have neg : (lineGaussian B).map (fun h => -h) = lineGaussian B := by
      unfold lineGaussian
      refine (gaussianReal_map_neg).trans ?_
      rw [neg_zero]
    set F : ℝ → ℝ := fun h => ⟪m (h / B), u⟫ * h with hF
    have mF' : Measurable F := ((cm.measurable.comp (measurable_id.div_const B)).inner measurable_const).mul
      measurable_id
    have a := integral_map (μ := lineGaussian B) measurable_neg.aemeasurable (f := F) mF'.aestronglyMeasurable
    rw [neg] at a
    have b : (fun h => F (-h)) = fun h => -F h := funext fun h => by
      simp only [hF, neg_div, hm.even, mul_neg]
    rw [b, integral_neg] at a
    linarith
  · have e : (fun z => Real.log (pertRatio B r m z / r z))
        = fun z => Real.log (1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹) := funext fun z => by
      rw [prod, mul_div_cancel_left₀ _ (rp z).ne']
    rw [e]
    exact (bnd k hk z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) κ0)
  · rw [pm']
    have mF : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (‖firstPart z‖ ^ 2 / 4) :=
      ((measurable_firstPart.norm.pow_const 2).div_const 4).exp
    rw [integrable_map_measure mF.aestronglyMeasurable measurable_Lm.aemeasurable]
    exact (integrable_dens mρ' ρ'0 ρ'C (iMe.comp_fst _)).2
  · rw [pm']
    have mF : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (‖firstPart z‖ ^ 2 / 4) :=
      ((measurable_firstPart.norm.pow_const 2).div_const 4).exp
    set g : ℝ → ℝ := fun h => ∫ y, ρ' (y, h) * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) with hg
    have mg : Measurable g := by
      have a : Measurable fun w : EuclideanSpace ℝ ι × ℝ => ρ' w * Real.exp (‖w.1‖ ^ 2 / 4) :=
        mρ'.mul (((measurable_fst.norm.pow_const 2).div_const 4).exp)
      exact a.stronglyMeasurable.integral_prod_left'.measurable
    have gb : ∀ h, 0 ≤ g h ∧ g h ≤ C' * Me := fun h => by
      refine ⟨integral_nonneg fun y => mul_nonneg (ρ'0 _) (Real.exp_pos _).le, ?_⟩
      rw [hMe, ← integral_const_mul]
      exact integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (ρ'0 _) (Real.exp_pos _).le) (iMe.const_mul _)
        (.of_forall fun y => mul_le_mul_of_nonneg_right (ρ'C _) (Real.exp_pos _).le)
    have ig : Integrable (fun w : EuclideanSpace ℝ ι × ℝ => g w.2) (ref ι B) := by
      refine (integrable_const (C' * Me)).mono' (mg.comp measurable_snd).aestronglyMeasurable (.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (gb _).1]
      exact (gb _).2
    have c := condExp_image mρ' ρ'0 ρ'C mass' mF (iMe.comp_fst _) mg ig (.of_forall fun h => rfl)
    filter_upwards [c] with z hz
    rw [hz]
    exact (gb _).2.trans (le_max_right _ _)

/-- **l. 17257–17267**: the curvature of the perturbed target -/
theorem perturbed_curvature {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ C κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (t : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ κ ≤ κ₀, ∀ m, IsProfile m κ → AnalyticOnNhd ℝ (pertRatio B r m) univ ∧
        HessianGE (0.92 - C * κ) fun z => -Real.log (pertRatio B r m z * splitDensity B z) := by
  obtain ⟨Cl, κ₀, Cl0, κ00, hl⟩ := log_ratio_bound ι (K₀ := K₀) hB hc₀
  refine ⟨Cl, κ₀, κ00, fun t p r hp κ hκ m hm => ?_⟩
  have κ0 : 0 ≤ κ := (norm_nonneg _).trans (hm.bound 0 (Nat.zero_le _) 0)
  have cr : ContDiff ℝ 2 r := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hp.analytic x (mem_univ _)).contDiffAt
  have rp : ∀ z, 0 < r z := fun z => hc₀.trans_le (hp.lower z)
  obtain ⟨qs, clog, prod, bnd⟩ := hl r cr hp.lower hp.upper κ κ0 hκ m hm
  have crω : ContDiff ℝ ω r := contDiff_omega_iff_analyticOnNhd.2 hp.analytic
  have cmω : ContDiff ℝ ω m := contDiff_omega_iff_analyticOnNhd.2 hm.analytic
  refine ⟨?_, fun z v => ?_⟩
  · have a : ContDiff ℝ ω (pertRatio B r m) := by
      have e : pertRatio B r m = fun z => r z + ⟪pertA (fpL z), m (lpL B z)⟫ := funext (pert_eq B r m)
      rw [e]
      exact crω.add ((contDiff_pertA.comp (fpL (ι := ι)).contDiff).inner ℝ (cmω.comp (lpL (ι := ι) B).contDiff))
    exact contDiff_omega_iff_analyticOnNhd.1 a
  set U : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => -Real.log (r z * splitDensity B z) with hU
  set L : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => Real.log (1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹) with hL
  have vB : (0 : ℝ) < B ^ 2 := pow_pos hB 2
  have sdp : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit), 0 < splitDensity B z := fun z =>
    mul_pos (gaussDensity_pos _) (gaussianPDFReal_pos 0 _ _ (var_ne' hB))
  have csd : ContDiff ℝ 2 (splitDensity B : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := contDiff_splitDensity B
  have cU : ContDiff ℝ 2 U := ((cr.mul csd).log fun z => (mul_pos (rp z) (sdp z)).ne').neg
  have e : (fun z => -Real.log (pertRatio B r m z * splitDensity B z)) = U + -L := by
    funext z
    have q1 : 0 < 1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹ := by
      have := (abs_le.1 (qs z)).1
      linarith
    rw [Pi.add_apply, Pi.neg_apply, prod]
    change -Real.log (r z * (1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹) * splitDensity B z)
      = -Real.log (r z * splitDensity B z) + -Real.log (1 + ⟪pertA (fpL z), m (lpL B z)⟫ * (r z)⁻¹)
    rw [mul_right_comm, Real.log_mul (mul_pos (rp z) (sdp z)).ne' q1.ne', neg_add]
  have cn : ContDiff ℝ 2 (-L) := clog.neg
  rw [e, iteratedFDeriv_add_apply (f := U) (g := -L) cU.contDiffAt cn.contDiffAt, iteratedFDeriv_neg_apply]
  change _ ≤ iteratedFDeriv ℝ 2 U z ![v, v] + -(iteratedFDeriv ℝ 2 L z ![v, v])
  have h1 := hp.hessian z v
  have h2 : |iteratedFDeriv ℝ 2 L z ![v, v]| ≤ Cl * κ * ‖v‖ ^ 2 := by
    have a := (iteratedFDeriv ℝ 2 L z).le_opNorm ![v, v]
    rw [Fin.prod_univ_two, Real.norm_eq_abs] at a
    have b : ‖(![v, v] : Fin 2 → EuclideanSpace ℝ (ι ⊕ Unit)) 0‖ * ‖(![v, v] : Fin 2 → EuclideanSpace ℝ (ι ⊕ Unit)) 1‖
        = ‖v‖ ^ 2 := by
      rw [sq]
      rfl
    rw [b] at a
    exact a.trans (mul_le_mul_of_nonneg_right (bnd 2 le_rfl z) (sq_nonneg _))
  have h3 := (le_abs_self _).trans h2
  change 0.92 * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 U z ![v, v] at h1
  rw [sub_mul]
  linarith only [h1, h3]

end SGF.StartText
