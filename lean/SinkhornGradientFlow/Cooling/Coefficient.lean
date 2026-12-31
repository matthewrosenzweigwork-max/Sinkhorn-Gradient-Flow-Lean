module
public import SinkhornGradientFlow.Flow.Wellposed
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # Characteristic curves for a nonincreasing coefficient with jumps (l. 10412–10433)

A nonincreasing coefficient is measurable, has countably many jumps and has values in a compact interval on bounded
intervals of times. This replaces continuity in time: the velocity along a curve is integrable, and a characteristic
curve is differentiable off the jumps. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {e : ℝ → Coeff} {p : PTwo V}

/-- the coefficient, extended by its initial value to negative times -/
def cut (e : ℝ → Coeff) (t : ℝ) : Coeff := e (max t 0)

theorem cut_of_nonneg (e : ℝ → Coeff) {t : ℝ} (ht : 0 ≤ t) : cut e t = e t := by rw [cut, max_eq_left ht]

theorem antitone_cut (he : AntitoneOn (fun t => (e t).1) (Ici 0)) : Antitone (cut e) := fun s t hst =>
  Subtype.coe_le_coe.1 (he (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst))

theorem measurable_cut (he : AntitoneOn (fun t => (e t).1) (Ici 0)) : Measurable (cut e) :=
  Measurable.subtype_mk (f := fun t => (cut e t).1) (Antitone.measurable fun _ _ h => Subtype.coe_le_coe.2 (antitone_cut he h))

/-- the jumps are countable -/
theorem countable_jumps (he : AntitoneOn (fun t => (e t).1) (Ici 0)) : {t | ¬ ContinuousAt (cut e) t}.Countable := by
  have h : Antitone fun t => (cut e t).1 := fun _ _ h => Subtype.coe_le_coe.2 (antitone_cut he h)
  refine Set.Countable.mono ?_ h.countable_not_continuousAt
  intro t ht h1
  exact ht ((Topology.IsInducing.subtypeVal (Y := ℝ) (t := {c : ℝ | 0 < c})).continuousAt_iff (f := cut e) |>.2 h1)

theorem isCompact_Icc_coeff (a b : Coeff) : IsCompact (Icc a b) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert isCompact_Icc (a := a.1) (b := b.1) using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.1, hy.2⟩
  · exact fun hx => ⟨⟨x, a.2.trans_le hx.1⟩, ⟨hx.1, hx.2⟩, rfl⟩

/-- the values on a bounded interval of times -/
theorem cut_mem (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {t T : ℝ} (ht : t ≤ T) : cut e t ∈ Icc (cut e T) (cut e 0) := by
  refine ⟨antitone_cut he ht, ?_⟩
  exact Subtype.coe_le_coe.1 (he (le_max_right (0 : ℝ) 0) (le_max_right t 0) (by simp))

theorem continuous_drift_pair (p : PTwo V) : Continuous fun z : Coeff × Lp V 2 P => drift z.1 p z.2 :=
  continuous_uncurry_drift (T := Coeff) (ε := fun c => c) continuous_id p

/-- the velocity along a measurable bounded curve is integrable -/
theorem integrableOn_drift (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (p : PTwo V) {X : ℝ → Lp V 2 P} {a b C : ℝ}
    (hX : AEStronglyMeasurable X (volume.restrict (Icc a b))) (hC : ∀ t ∈ Icc a b, ‖X t‖ ≤ C) :
    IntegrableOn (fun s => drift (cut e s) p (X s)) (Icc a b) := by
  have hm : AEStronglyMeasurable (fun s => drift (cut e s) p (X s)) (volume.restrict (Icc a b)) :=
    (continuous_drift_pair p).comp_aestronglyMeasurable (g := fun z : Coeff × Lp V 2 P => drift z.1 p z.2)
      (f := fun s => (cut e s, X s)) ((measurable_cut he).stronglyMeasurable.aestronglyMeasurable.prodMk hX)
  refine Integrable.of_bound hm (C + √(∫ y, ‖y‖ ^ 2 ∂p.meas)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  linarith [norm_drift_le (cut e s) p (X s), hC s hs]

theorem intervalIntegrable_drift (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (p : PTwo V) {X : ℝ → Lp V 2 P}
    (hX : ContinuousOn X (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => drift (e s) p (X s)) volume a b := by
  have hsub : uIcc a b ⊆ Ici 0 := fun s hs => (le_min ha hb).trans hs.1
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hX.mono hsub)
  have h := integrableOn_drift he p ((hX.mono hsub).aestronglyMeasurable measurableSet_uIcc) hC
  refine (intervalIntegrable_iff.2 ((h.mono_set uIoc_subset_uIcc).congr_fun (fun s hs => ?_) measurableSet_uIoc))
  simp only [cut_of_nonneg e (hsub (uIoc_subset_uIcc hs))]

/-- a continuous solution of the integral equation is a characteristic curve -/
theorem isCharacteristicCurve_of_eq (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X : ℝ → Lp V 2 P}
    (hX : ContinuousOn X (Ici 0)) (h : ∀ t ≥ 0, X t = X 0 + ∫ s in (0 : ℝ)..t, drift (e s) p (X s)) :
    IsCharacteristicCurve e p X :=
  ⟨fun s => drift (e s) p (X s), fun _ _ => coeFn_drift _ _ _, fun t ht =>
    ⟨intervalIntegrable_drift he p hX le_rfl ht, h t ht⟩⟩

/-- **a characteristic curve is differentiable off the jumps** -/
theorem hasDerivAt_curve (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve e p X)
    {t : ℝ} (ht : 0 < t) (hc : ContinuousAt (cut e) t) : HasDerivAt X (drift (e t) p (X t)) t := by
  have hXc := hX.continuousOn
  have hsub : Icc (0 : ℝ) (t + 1) ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hXc.mono hsub)
  have hm := integrableOn_drift he p ((hXc.mono hsub).aestronglyMeasurable measurableSet_Icc) hC
  have hn : Icc (0 : ℝ) (t + 1) ∈ 𝓝 t := Icc_mem_nhds ht (lt_add_one t)
  have hcont : ContinuousAt (fun s => drift (cut e s) p (X s)) t :=
    (continuous_drift_pair p).continuousAt.comp
      (f := fun s => (cut e s, X s)) (hc.prodMk (hXc.continuousAt (Ici_mem_nhds ht)))
  have h1 : IntervalIntegrable (fun s => drift (cut e s) p (X s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).2 (hm.mono_set (Icc_subset_Icc_right (by linarith)))
  have h2 := (intervalIntegral.integral_hasDerivAt_right h1 ⟨_, hn, hm.aestronglyMeasurable⟩ hcont).const_add (X 0)
  simp only [cut_of_nonneg e ht.le] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [hX.eq_add_integral (le_of_lt hs)]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (le_of_lt hs)] at hr
  simp only [cut_of_nonneg e hr.1]

/-- **the fundamental theorem of calculus along a characteristic curve** -/
theorem integral_eq_sub_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve e p X)
    {f f' : ℝ → E} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt X (drift (e t) p (X t)) t → HasDerivAt f (f' t) t) (hi : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, f' t = f b - f a :=
  integral_eq_of_hasDerivAt_off_countable_of_le f f' hab (countable_jumps he) hc (fun t ht =>
    hd t ht.1 (hasDerivAt_curve he hX (ha.trans_lt ht.1.1) (not_not.1 ht.2))) hi

end SGF.CoolStart
