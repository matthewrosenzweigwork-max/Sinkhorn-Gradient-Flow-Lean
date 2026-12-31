module
public import Mathlib
public import SinkhornGradientFlow.Flow.Selection
public import SinkhornGradientFlow.Flow.TrackingCompact
public import SinkhornGradientFlow.Flow.MeanDivergence
public import SinkhornGradientFlow.Flow.ConditionalMeanL2
public import SinkhornGradientFlow.Flow.MaximalVariance
public import SinkhornGradientFlow.Plans.SelfFactor
public import SinkhornGradientFlow.Functional.StronglyLogConcave
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy

/-! # N042, N050, N051, N053, N055 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V} {f g : V → ℝ} {m : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
  [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]


theorem payoff_lipschitz (ε : Coeff) {q q' ν ν' : PTwo V} {R : ℝ} (hR : 0 ≤ R) (h1 : ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ R ^ 2)
    (h2 : ∫ x, ‖x‖ ^ 2 ∂q'.meas ≤ R ^ 2) (h3 : ∫ x, ‖x‖ ^ 2 ∂ν.meas ≤ R ^ 2) (h4 : ∫ x, ‖x‖ ^ 2 ∂ν'.meas ≤ R ^ 2) :
    |payoff ε q ν - payoff ε q' ν'| ≤ R * (dist q q' + dist ν ν') ∧
      |sinkhornDiv ε q ν - sinkhornDiv ε q' ν'| ≤ 2 * R * (dist q q' + dist ν ν') := by
  have key : ∀ a a' b b' : PTwo V, ∫ x, ‖x‖ ^ 2 ∂a'.meas ≤ R ^ 2 → ∫ x, ‖x‖ ^ 2 ∂b.meas ≤ R ^ 2 →
      |payoff ε a b - payoff ε a' b'| ≤ R * (dist a a' + dist b b') := by
    intro a a' b b' ha hb
    have e1 := abs_payoff_sub_le ε b a a'
    have e2 := abs_payoff_sub_le ε a' b b'
    rw [payoff_comm ε b a', payoff_comm ε b' a'] at e2
    have s1 : √(∫ y, ‖y‖ ^ 2 ∂b.meas) ≤ R := Real.sqrt_le_iff.2 ⟨hR, hb⟩
    have s2 : √(∫ y, ‖y‖ ^ 2 ∂a'.meas) ≤ R := Real.sqrt_le_iff.2 ⟨hR, ha⟩
    have := abs_sub_le (payoff ε a b) (payoff ε a' b) (payoff ε a' b')
    have t1 := mul_le_mul_of_nonneg_right s1 (dist_nonneg (x := a) (y := a'))
    have t2 := mul_le_mul_of_nonneg_right s2 (dist_nonneg (x := b) (y := b'))
    linarith
  refine ⟨key _ _ _ _ h2 h3, ?_⟩
  have k1 := key q q' q q' h2 h1
  have k2 := key ν ν' ν ν' h4 h3
  have k3 := key q q' ν ν' h2 h3
  rw [sinkhornDiv_eq_payoff, sinkhornDiv_eq_payoff]
  rw [abs_le] at *
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

theorem payoff_label_isGreatest (ε : Coeff) (X : Lp V 2 l₁) (Y : Lp V 2 l₂) :
    IsGreatest {a : ℝ | ∃ π, IsCoupling π l₁ l₂ ∧ InformationTheory.klDiv π (l₁.prod l₂) ≠ ⊤ ∧
      a = ∫ z, ⟪X z.1, Y z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (l₁.prod l₂)).toReal} (payoff ε (lawOf X) (lawOf Y)) ∧
    ∀ f g, IsDualPair ε (lawOf X) (lawOf Y) f g →
      IsCoupling (expPlan l₁ l₂ (labelExp ε f g X Y)) l₁ l₂ ∧
      (expPlan l₁ l₂ (labelExp ε f g X Y)).map (fun z => (X z.1, Y z.2)) = optimalPlan ε (lawOf X) (lawOf Y) ∧
      InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (l₁.prod l₂) =
        InformationTheory.klDiv (optimalPlan ε (lawOf X) (lawOf Y)) ((lawOf X).meas.prod (lawOf Y).meas) := by
  have hX := measurePreserving_lawOf X
  have hY := measurePreserving_lawOf Y
  have hXY : MeasurePreserving (fun z : Ω₁ × Ω₂ => (X z.1, Y z.2)) (l₁.prod l₂) ((lawOf X).meas.prod (lawOf Y).meas) := hX.prod hY
  have key : ∀ f g, IsDualPair ε (lawOf X) (lawOf Y) f g →
      IsCoupling (expPlan l₁ l₂ (labelExp ε f g X Y)) l₁ l₂ ∧
      (expPlan l₁ l₂ (labelExp ε f g X Y)).map (fun z => (X z.1, Y z.2)) = optimalPlan ε (lawOf X) (lawOf Y) ∧
      InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (l₁.prod l₂) =
        InformationTheory.klDiv (optimalPlan ε (lawOf X) (lawOf Y)) ((lawOf X).meas.prod (lawOf Y).meas) := by
    intro f g h
    have c := h.isCoupling_label hX hY
    have hD := h.measurable_density
    have hL : Measurable fun z : V × V => (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 := by
      have := h.measurable_left; have := h.measurable_right; fun_prop
    have hm : (expPlan l₁ l₂ (labelExp ε f g X Y)).map (fun z => (X z.1, Y z.2)) = optimalPlan ε (lawOf X) (lawOf Y) := by
      rw [h.optimalPlan_eq]
      ext S hS
      rw [Measure.map_apply hXY.measurable hS, expPlan, withDensity_apply _ (hXY.measurable hS), withDensity_apply _ hS]
      exact hXY.setLIntegral_comp_preimage hS hD.ennreal_ofReal
    refine ⟨c, hm, ?_⟩
    have : IsProbabilityMeasure (expPlan l₁ l₂ (labelExp ε f g X Y)) := c.isProbabilityMeasure
    have hop := isCoupling_optimalPlan ε (lawOf X) (lawOf Y)
    have : IsProbabilityMeasure (optimalPlan ε (lawOf X) (lawOf Y)) := hop.isProbabilityMeasure
    have i2 := (h.integral_log_density hop).1
    have i1 : Integrable (labelExp ε f g X Y) (expPlan l₁ l₂ (labelExp ε f g X Y)) := by
      rw [← hm] at i2
      exact (integrable_map_measure hL.aestronglyMeasurable hXY.measurable.aemeasurable).1 i2
    have k1 := klDiv_withDensity_exp (π := expPlan l₁ l₂ (labelExp ε f g X Y)) (R := l₁.prod l₂) (S := expPlan l₁ l₂ (labelExp ε f g X Y)) (h.measurable_label hX.measurable hY.measurable) rfl i1
    have k2 := klDiv_withDensity_exp (π := optimalPlan ε (lawOf X) (lawOf Y)) (R := (lawOf X).meas.prod (lawOf Y).meas) hL h.optimalPlan_eq i2
    have t1 : InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (l₁.prod l₂) ≠ ⊤ := by rw [Ne, ← k1.1]; simp
    have t2 := klDiv_optimalPlan_ne_top ε (lawOf X) (lawOf Y)
    have u1 := k1.2 t1
    have u2 := k2.2 t2
    simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero] at u1 u2
    rw [← ENNReal.toReal_eq_toReal_iff' t1 t2]
    have e : ∫ z, (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 ∂optimalPlan ε (lawOf X) (lawOf Y) =
        ∫ z, labelExp ε f g X Y z ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) := by
      rw [← hm, integral_map hXY.measurable.aemeasurable hL.aestronglyMeasurable]; rfl
    linarith
  refine ⟨⟨?_, ?_⟩, key⟩
  · obtain ⟨f, g, h⟩ := exists_isDualPair ε (lawOf X) (lawOf Y)
    obtain ⟨c, hm, hk⟩ := key f g h
    refine ⟨_, c, hk ▸ klDiv_optimalPlan_ne_top _ _ _, ?_⟩
    have e : ∫ z, ⟪X z.1, Y z.2⟫ ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) = ∫ z, ⟪z.1, z.2⟫ ∂optimalPlan ε (lawOf X) (lawOf Y) := by
      rw [← hm, integral_map hXY.measurable.aemeasurable (by fun_prop)]
    rw [hk, e, h.toReal_klDiv, (payoff_spec ε _ _).1 f g h]
    have := ε.2.ne'
    field_simp; ring
  · rintro a ⟨π, c, hk, rfl⟩
    have : IsProbabilityMeasure π := c.isProbabilityMeasure
    have hmap := InformationTheory.klDiv_map_le π (l₁.prod l₂) hXY.measurable
    rw [hXY.map_eq] at hmap
    have hc : IsCoupling (π.map fun z => (X z.1, Y z.2)) (lawOf X).meas (lawOf Y).meas := by
      have h1 : Measure.map Prod.fst π = l₁ := c.fst_eq
      have h2 : Measure.map Prod.snd π = l₂ := c.snd_eq
      constructor
      · rw [Measure.fst, Measure.map_map measurable_fst hXY.measurable]
        calc _ = Measure.map X (Measure.map Prod.fst π) := (Measure.map_map hX.measurable measurable_fst).symm
          _ = _ := by rw [h1]; exact hX.map_eq
      · rw [Measure.snd, Measure.map_map measurable_snd hXY.measurable]
        calc _ = Measure.map Y (Measure.map Prod.snd π) := (Measure.map_map hY.measurable measurable_snd).symm
          _ = _ := by rw [h2]; exact hY.map_eq
    have ub := (payoff_spec ε (lawOf X) (lawOf Y)).2.2 ⟨_, hc, (hmap.trans_lt hk.lt_top).ne, rfl⟩
    rw [integral_map hXY.measurable.aemeasurable (by fun_prop)] at ub
    refine le_trans ?_ ub
    have := ENNReal.toReal_mono hk hmap
    have hε := ε.2
    have := mul_le_mul_of_nonneg_left this hε.le
    linarith

theorem label_transfer_klDiv {q' ν' : PTwo V} {f' g' : V → ℝ} {X X' : Ω₁ → V} {Y Y' : Ω₂ → V}
    (h : IsDualPair ε q ν f g) (h' : IsDualPair ε q' ν' f' g')
    (hX : MeasurePreserving X l₁ q.meas) (hY : MeasurePreserving Y l₂ ν.meas)
    (hX' : MeasurePreserving X' l₁ q'.meas) (hY' : MeasurePreserving Y' l₂ ν'.meas) :
    InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f' g' X' Y')) (expPlan l₁ l₂ (labelExp ε f g X Y)) ≠ ⊤ ∧
    InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (expPlan l₁ l₂ (labelExp ε f' g' X' Y')) ≠ ⊤ ∧
    ε.1 * ((InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f' g' X' Y')) (expPlan l₁ l₂ (labelExp ε f g X Y))).toReal +
        (InformationTheory.klDiv (expPlan l₁ l₂ (labelExp ε f g X Y)) (expPlan l₁ l₂ (labelExp ε f' g' X' Y'))).toReal) =
      ∫ z, (⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) ∂(expPlan l₁ l₂ (labelExp ε f' g' X' Y')) -
        ∫ z, (⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) := by
  set s := labelExp ε f g X Y
  set s' := labelExp ε f' g' X' Y'
  have hs : Measurable s := h.measurable_label hX.measurable hY.measurable
  have hs' : Measurable s' := h'.measurable_label hX'.measurable hY'.measurable
  have c := h.isCoupling_label hX hY
  have c' := h'.isCoupling_label hX' hY'
  have : IsProbabilityMeasure (expPlan l₁ l₂ s) := c.isProbabilityMeasure
  have : IsProbabilityMeasure (expPlan l₁ l₂ s') := c'.isProbabilityMeasure
  have hq (Z : Ω₁ → V) (r : PTwo V) (hZ : MeasurePreserving Z l₁ r.meas) : MemLp Z 2 l₁ := r.memLp_id.comp_measurePreserving hZ
  have hq2 (Z : Ω₂ → V) (r : PTwo V) (hZ : MeasurePreserving Z l₂ r.meas) : MemLp Z 2 l₂ := r.memLp_id.comp_measurePreserving hZ
  have i1 := (integral_inner_expPlan hs c (hq _ _ hX) hY.measurable (hq2 _ _ hY)).1
  have i2 := (integral_inner_expPlan hs c (hq _ _ hX') hY'.measurable (hq2 _ _ hY')).1
  have i1' := (integral_inner_expPlan hs' c' (hq _ _ hX) hY.measurable (hq2 _ _ hY)).1
  have i2' := (integral_inner_expPlan hs' c' (hq _ _ hX') hY'.measurable (hq2 _ _ hY')).1
  obtain ⟨j, j', e⟩ := h.label_transfer h' hX hY hX' hY' (k := fun z => ⟪X z.1, Y z.2⟫ / ε.1 - ⟪X' z.1, Y' z.2⟫ / ε.1)
    (fun _ => rfl) ((i1.div_const _).sub (i2.div_const _)) ((i1'.div_const _).sub (i2'.div_const _))
  have w (a b : Ω₁ × Ω₂ → ℝ) (ha : Measurable a) (hb : Measurable b) : expPlan l₁ l₂ a =
      (expPlan l₁ l₂ b).withDensity fun z => ENNReal.ofReal (Real.exp (a z - b z)) := by
    unfold expPlan
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 1; funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  have k1 := klDiv_withDensity_exp (π := expPlan l₁ l₂ s) (R := expPlan l₁ l₂ s') (S := expPlan l₁ l₂ s) (hs.sub hs') (w _ _ hs hs') j
  have k2 := klDiv_withDensity_exp (π := expPlan l₁ l₂ s') (R := expPlan l₁ l₂ s) (S := expPlan l₁ l₂ s') (hs'.sub hs) (w _ _ hs' hs)
    (j'.neg.congr (ae_of_all _ fun z => by simp only [Pi.neg_apply, Pi.sub_apply]; exact neg_sub _ _))
  have t1 : InformationTheory.klDiv (expPlan l₁ l₂ s) (expPlan l₁ l₂ s') ≠ ⊤ := by rw [Ne, ← k1.1]; simp
  have t2 : InformationTheory.klDiv (expPlan l₁ l₂ s') (expPlan l₁ l₂ s) ≠ ⊤ := by rw [Ne, ← k2.1]; simp
  have u1 := k1.2 t1
  have u2 := k2.2 t2
  simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, Pi.sub_apply] at u1 u2
  refine ⟨t2, t1, ?_⟩
  have n : ∫ z, (s' z - s z) ∂(expPlan l₁ l₂ s') = - ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s') := by rw [← integral_neg]; simp
  have hε := ε.2.ne'
  have v : (InformationTheory.klDiv (expPlan l₁ l₂ s') (expPlan l₁ l₂ s)).toReal +
      (InformationTheory.klDiv (expPlan l₁ l₂ s) (expPlan l₁ l₂ s')).toReal =
      ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s) - ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s') := by linarith
  rw [v, e]
  have r (m : Measure (Ω₁ × Ω₂)) : ∫ z, (⟪X z.1, Y z.2⟫ / ε.1 - ⟪X' z.1, Y' z.2⟫ / ε.1) ∂m =
      -(∫ z, (⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) ∂m) / ε.1 := by
    rw [← integral_neg, ← integral_div]; congr 1; funext z; ring
  rw [r, r]; field_simp; ring

theorem half_mul_norm_mean_sub_sq_le_klDiv {W : V → ℝ} (hW : StrongConvexOn univ m W) (hm : 0 < m) (r : Measure V)
    [IsProbabilityMeasure r] :
    ENNReal.ofReal (m / 2 * ‖∫ y, y ∂r - ∫ y, y ∂(volume.tilted fun y : V => -W y)‖ ^ 2) ≤
      InformationTheory.klDiv r (volume.tilted fun y : V => -W y) := by
  set ρ := volume.tilted fun y : V => -W y with hρ
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted_neg hW hm
  by_cases hK : InformationTheory.klDiv r ρ = ⊤
  · rw [hK]; exact le_top
  have h1 := wassersteinEDist_sq_le_tilted_neg hW hm r
  have h2 : wassersteinEDist 2 r ρ ≠ ⊤ := by
    intro h; rw [h] at h1
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK (top_le_iff.1 (by simpa using h1))
  have fρ : HasFiniteMoment 2 ρ := hasFiniteMoment_iff_memLp_id.2 (memLp_id_tilted_neg hW hm)
  have fr : HasFiniteMoment 2 r := by
    rw [hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist fρ, wassersteinEDist_comm measurable_edist]
    exact h2
  obtain ⟨A, hA⟩ : ∃ A : PTwo V, A.meas = r := ⟨.mk ⟨r, inferInstance⟩ fr, PTwo.meas_mk _ _⟩
  obtain ⟨B, hB⟩ : ∃ B : PTwo V, B.meas = ρ := ⟨.mk ⟨ρ, inferInstance⟩ fρ, PTwo.meas_mk _ _⟩
  have h3 := norm_integral_sub_le_dist A B
  have h4 : ENNReal.ofReal (dist A B ^ 2) ≤ ENNReal.ofReal (2 / m) * InformationTheory.klDiv r ρ := by
    rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, WassersteinSpace.edist_def]
    change wassersteinEDist 2 A.meas B.meas ^ 2 ≤ _
    rw [hA, hB]; exact h1
  rw [hA, hB] at h3
  calc _ ≤ ENNReal.ofReal (m / 2 * dist A B ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_; gcongr
    _ = ENNReal.ofReal (m / 2) * ENNReal.ofReal (dist A B ^ 2) := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (m / 2) * (ENNReal.ofReal (2 / m) * InformationTheory.klDiv r ρ) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have : m / 2 * (2 / m) = 1 := by field_simp
      rw [this]; simp

theorem convexOn_of_supporting {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : H → ℝ} {N : H → H}
    (h : ∀ X Z, ⟪Z - X, N X⟫ ≤ G Z - G X) : ConvexOn ℝ univ G := by
  refine ⟨convex_univ, fun X _ Z _ a b ha hb hab => ?_⟩
  have h1 := h (a • X + b • Z) X
  have h2 := h (a • X + b • Z) Z
  have e : a * ⟪X - (a • X + b • Z), N (a • X + b • Z)⟫ + b * ⟪Z - (a • X + b • Z), N (a • X + b • Z)⟫ = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    have : a • (X - (a • X + b • Z)) + b • (Z - (a • X + b • Z)) = 0 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; module
    rw [this, inner_zero_left]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]
  have h5 : a * G (a • X + b • Z) + b * G (a • X + b • Z) = G (a • X + b • Z) := by rw [← add_mul, hab, one_mul]
  rw [mul_sub] at h3 h4
  linarith

theorem label_payoff_convex (ε : Coeff) :
    (∀ ν : PTwo V, ConvexOn ℝ univ (fun X : Lp V 2 P => payoff ε (lawOf X) ν) ∧
      ContDiff ℝ 1 fun X : Lp V 2 P => payoff ε (lawOf X) ν) ∧
    ConvexOn ℝ univ (fun X : Lp V 2 P => payoff ε (lawOf X) (lawOf X) / 2) ∧
      ContDiff ℝ 1 fun X : Lp V 2 P => payoff ε (lawOf X) (lawOf X) / 2 := by
  refine ⟨fun ν => ⟨convexOn_of_supporting (inner_condMeanLp_le_payoff_sub ε ν), ?_⟩,
    convexOn_of_supporting (inner_selfMean_le_payoff_sub ε), ?_⟩
  · exact contDiff_one_iff_hasFDerivAt.2 ⟨_, (innerSL ℝ).continuous.comp (continuous_condMeanLp ε ν), hasFDerivAt_payoff ε ν⟩
  · exact contDiff_one_iff_hasFDerivAt.2 ⟨_, (innerSL ℝ).continuous.comp (continuous_selfMean ε), hasFDerivAt_payoff_self ε⟩

end SGF
