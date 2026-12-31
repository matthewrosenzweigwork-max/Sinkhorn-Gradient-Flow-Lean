module
public import SinkhornGradientFlow.Cooling.Coefficient
public import SinkhornGradientFlow.Cooling.PathVersion
public import SinkhornGradientFlow.Flow.CharacteristicFlow

/-! # Characteristics for a prescribed curve of laws (l. 10429–10433, 10469–10470, 10505–10526) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {e : ℝ → Coeff} {p : PTwo V} {q : ℝ → PTwo V}

/-- the field of a curve of laws, extended by its initial value to negative times -/
def curveVel (e : ℝ → Coeff) (q : ℝ → PTwo V) (p : PTwo V) (t : ℝ) : V → V := velocity (cut e t) (q (max t 0)) p

theorem curveVel_of_nonneg {t : ℝ} (ht : 0 ≤ t) : curveVel e q p t = velocity (e t) (q t) p := by
  rw [curveVel, cut_of_nonneg e ht, max_eq_left ht]

theorem continuous_max (hq : ContinuousOn q (Ici 0)) : Continuous fun t => q (max t 0) :=
  hq.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0

theorem stronglyMeasurable_curveVel (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0))
    (hq : ContinuousOn q (Ici 0)) : StronglyMeasurable (Function.uncurry (curveVel e q p)) :=
  (continuous_uncurry_velocity (T := Coeff × PTwo V) (ε := Prod.fst) (q := Prod.snd) continuous_fst continuous_snd hp).comp_stronglyMeasurable
    ((((measurable_cut he).stronglyMeasurable.prodMk (continuous_max hq).stronglyMeasurable).comp_measurable measurable_fst).prodMk
      (stronglyMeasurable_id.comp_measurable measurable_snd))

/-- the parameters on a bounded interval of times are in a compact set -/
theorem exists_compact_params (hq : ContinuousOn q (Ici 0)) (T : ℝ) :
    ∃ S : Set (Coeff × PTwo V), IsCompact S ∧ ∀ s ∈ Icc 0 T, ∀ c ∈ Icc (cut e T) (cut e 0), (c, q (max s 0)) ∈ S :=
  ⟨Icc (cut e T) (cut e 0) ×ˢ ((fun t => q (max t 0)) '' Icc 0 T),
    (isCompact_Icc_coeff _ _).prod (isCompact_Icc.image (continuous_max hq)), fun s hs _ hc => ⟨hc, s, hs, rfl⟩⟩

/-- bounds of the field and of its derivative, uniform for all coefficients between the extreme values -/
theorem exists_field_bounds (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff)
    (hq : ContinuousOn q (Ici 0)) (T R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ c ∈ Icc (cut e T) (cut e 0),
      (∀ x, ‖velocity c (q (max s 0)) p x‖ ≤ C * (1 + ‖x‖)) ∧
      ∀ x ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (velocity c (q (max s 0)) p) x‖ ≤ C := by
  obtain ⟨S, hS, hmem⟩ := exists_compact_params (e := e) hq T
  obtain ⟨C₁, h1⟩ := exists_norm_velocity_le (S := Coeff × PTwo V) (ε := Prod.fst) (q := Prod.snd) continuous_fst continuous_snd hp hS
  obtain ⟨C₂, h2⟩ := (hS.prod (isCompact_closedBall (0 : V) R)).exists_bound_of_continuousOn
    (continuous_fderiv_velocity (T := Coeff × PTwo V) (ε := Prod.fst) (q := Prod.snd) continuous_fst continuous_snd hp).continuousOn
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun s hs c hc => ⟨fun x => ?_, fun x hx => ?_⟩⟩
  · refine (h1 _ (hmem s hs c hc) x).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (h2 ((c, q (max s 0)), x) ⟨hmem s hs c hc, hx⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem lipschitzOnWith_of_bound (hp : HasGaussianMoment p.meas) {c : Coeff} {r : PTwo V} {R C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (velocity c r p) x‖ ≤ C) :
    LipschitzOnWith C.toNNReal (velocity c r p) (Metric.closedBall 0 R) :=
  (convex_closedBall (0 : V) R).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x _ => differentiable_velocity c r hp x) fun x hx => by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC]
    exact h x hx

/-- the hypotheses of `exists_characteristics` -/
theorem exists_field_constants (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff)
    (hq : ContinuousOn q (Ici 0)) : ∃ (C : ℝ → ℝ) (K : ℝ → ℝ → ℝ≥0),
      ∀ T, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc (cut e T) (cut e 0), (∀ x, ‖velocity c (q (max s 0)) p x‖ ≤ C T * (1 + ‖x‖)) ∧
        ∀ R, LipschitzOnWith (K T R) (velocity c (q (max s 0)) p) (Metric.closedBall 0 R) ∧
          ∀ x ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (velocity c (q (max s 0)) p) x‖ ≤ K T R := by
  choose C hC h using exists_field_bounds (q := q) hp e hq
  refine ⟨fun T => C T 0, fun T R => (C T R).toNNReal, fun T s hs c hc => ⟨(h T 0 s hs c hc).1, fun R =>
    ⟨lipschitzOnWith_of_bound hp (hC T R) (h T R s hs c hc).2, fun x hx => ?_⟩⟩⟩
  rw [Real.coe_toNNReal _ (hC T R)]
  exact (h T R s hs c hc).2 x hx

/-- **l. 10429–10433, 10469–10470 and 10505–10526**: for a continuous curve of laws the characteristics exist and are unique, and every characteristic curve with
these laws, on any label space, follows them. The coefficient may jump, so the equation is the integral equation -/
theorem prescribed_characteristics.{u} {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {q : ℝ → PTwo V}
    (hq : ContinuousOn q (Ici 0)) :
    (∀ T R : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, (∀ x, ‖velocity (e t) (q t) p x‖ ≤ C * (1 + ‖x‖)) ∧
      ∀ x ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (velocity (e t) (q t) p) x‖ ≤ C) ∧
    ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧ ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ) ∧
      (∀ x, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (e s) (q s) p (Φ s x)) volume 0 t ∧ Φ t x = x + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (Φ s x)) ∧
      (∀ T ≥ 0, ∀ y : ℝ → V, ContinuousOn y (Icc 0 T) → (∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (y s)) →
        ∀ t ∈ Icc 0 T, y t = Φ t (y 0)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Lp V 2 P), IsCharacteristicCurve e p X →
        (∀ t ≥ 0, q t = lawOf (X t)) → ∀ t ≥ 0, X t =ᵐ[P] (fun w => Φ t (X 0 w)) ∧ (q t).meas = (q 0).meas.map (Φ t) := by
  refine ⟨fun T R => ?_, ?_⟩
  · obtain ⟨C, -, h⟩ := exists_field_bounds hp e hq T R
    refine ⟨C, fun t ht => ?_⟩
    have := h t ht _ (cut_mem he ht.2)
    rwa [cut_of_nonneg e ht.1, max_eq_left ht.1] at this
  obtain ⟨C, K, hCK⟩ := exists_field_constants hp e hq
  have hm := stronglyMeasurable_curveVel hp he hq
  have hg : ∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖curveVel e q p t x‖ ≤ C T * (1 + ‖x‖) := fun T t ht => (hCK T t ht _ (cut_mem he ht.2)).1
  have hL : ∀ T R, ∀ t ∈ Icc 0 T, LipschitzOnWith (K T R) (curveVel e q p t) (Metric.closedBall 0 R) :=
    fun T R t ht => ((hCK T t ht _ (cut_mem he ht.2)).2 R).1
  have hcongr (y : ℝ → V) {t : ℝ} (ht : 0 ≤ t) :
      ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (y s) = ∫ s in (0 : ℝ)..t, curveVel e q p s (y s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [curveVel_of_nonneg hs.1]
  obtain ⟨Φ, h0, hsol, huniq, hcont, -⟩ := exists_characteristics hm hg hL
  have huniq' : ∀ T ≥ 0, ∀ y : ℝ → V, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (y s)) → ∀ t ∈ Icc 0 T, y t = Φ t (y 0) :=
    fun T hT y hy h => huniq T hT y ⟨hy, fun t ht => by rw [← hcongr y ht.1]; exact h t ht⟩
  refine ⟨Φ, h0, hcont, fun x t ht => ⟨?_, ?_⟩, huniq', fun Ω _ P _ X hX hqX t ht => ?_⟩
  · have := intervalIntegrable_field hm hg (hsol t ht x).1 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    refine this.congr fun s hs => ?_
    rw [uIoc_of_le ht] at hs
    simp only [curveVel_of_nonneg hs.1.le]
  · rw [hcongr _ ht]
    have := (hsol t ht x).2 t ⟨ht, le_rfl⟩
    simp only [h0] at this
    exact this
  have h1 : X t =ᵐ[P] fun w => Φ t (X 0 w) := by
    obtain ⟨Y, y1, y2, y3⟩ := exists_solves_version (T := t) (v := curveVel e q p) hm (X := X) (D := fun s => drift (e s) p (X s))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (intervalIntegrable_drift he p hX.continuousOn le_rfl ht))
      (fun s hs => hX.eq_add_integral hs.1) (fun s hs => by
        rw [curveVel_of_nonneg hs.1, hqX s hs.1]; exact coeFn_drift _ _ _)
    filter_upwards [y1 t ⟨ht, le_rfl⟩, y3] with w w1 w2
    rw [w1, huniq t ht (Y w) w2 t ⟨ht, le_rfl⟩, y2]
  refine ⟨h1, ?_⟩
  have hΦ : Continuous (Φ t) := hcont.comp_continuous (f := fun x => (t, x)) (by fun_prop) fun x => ⟨ht, mem_univ x⟩
  rw [hqX t ht, hqX 0 le_rfl, lawOf_meas, lawOf_meas, Measure.map_map hΦ.measurable (Lp.stronglyMeasurable (X 0)).measurable]
  exact Measure.map_congr h1

end SGF.CoolStart
