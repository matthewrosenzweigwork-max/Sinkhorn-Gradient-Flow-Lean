module

public import SinkhornGradientFlow.Independent.StartCutG

/-! # The distribution function of the standard Gaussian (used for lines 17515 to 17540) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- the distribution function of the standard Gaussian -/
@[expose] def cdfG (x : ℝ) : ℝ := 1 / 2 + prim x

lemma continuous_cdfG : Continuous cdfG :=
  continuous_const.add (continuous_iff_continuousAt.2 fun x => (hasDerivAt_prim x).continuousAt)

lemma strictMono_cdfG : StrictMono cdfG := by
  refine strictMono_of_deriv_pos fun x => ?_
  have d : HasDerivAt cdfG (gaussianPDFReal 0 1 x) x := (hasDerivAt_prim x).const_add _
  rw [d.deriv]
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

lemma gauss_real_Iio_zero : (gaussianReal 0 1).real (Iio 0) = 1 / 2 := by
  have h := measurePreserving_neg_gauss.measureReal_preimage (s := Ioi (0 : ℝ)) measurableSet_Ioi.nullMeasurableSet
  have e : (fun u : ℝ => -u) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    exact neg_pos
  rw [e] at h
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have c := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iio (a := (0 : ℝ)))
  rw [compl_Iio, ← measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1) (a := (0 : ℝ))), ← h] at c
  linarith

lemma gauss_real_Iio (x : ℝ) : (gaussianReal 0 1).real (Iio x) = cdfG x := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have app : ∀ y : ℝ, (gaussianReal 0 1).real (Iic y) = ∫ z in Iic y, gaussianPDFReal 0 1 z := fun y => by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  have i : ∀ y : ℝ, IntegrableOn (gaussianPDFReal 0 1) (Iic y) := fun y =>
    (integrable_gaussianPDFReal 0 1).integrableOn
  have h := intervalIntegral.integral_Iic_sub_Iic (i 0) (i x)
  rw [← app, ← app] at h
  rw [measureReal_congr Iio_ae_eq_Iic, cdfG]
  have z : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
    rw [← measureReal_congr Iio_ae_eq_Iic, gauss_real_Iio_zero]
  have p0 : prim 0 = 0 := by
    have q := prim_neg 0
    rw [neg_zero] at q
    linarith
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun y _ => hasDerivAt_prim y)
    (continuous_pdf01.intervalIntegrable _ _)
  rw [p0, sub_zero] at f
  rw [← f, ← h, z]
  ring

lemma cdfG_zero : cdfG 0 = 1 / 2 := by rw [← gauss_real_Iio, gauss_real_Iio_zero]

lemma cdfG_lt_one (x : ℝ) : cdfG x < 1 := by
  refine (strictMono_cdfG (lt_add_one x)).trans_le ?_
  rw [← gauss_real_Iio]
  exact measureReal_le_one

lemma tendsto_cdfG : Tendsto cdfG atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (gaussianReal 0 1) (Iio x)) atTop (𝓝 ((gaussianReal 0 1) univ)) := by
    have u : (⋃ x : ℝ, Iio x) = univ := iUnion_Iio
    rw [← u]
    exact tendsto_measure_iUnion_atTop fun a b h => Iio_subset_Iio h
  rw [measure_univ] at h
  have r := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at r
  refine r.congr fun x => ?_
  rw [← gauss_real_Iio]
  rfl

/-- the law of the distribution function is uniform, above the median -/
lemma gauss_real_cdfG_lt {t : ℝ} (t0 : 1 / 2 ≤ t) (t1 : t ≤ 1) : (gaussianReal 0 1).real {x | cdfG x < t} = t := by
  rcases t1.eq_or_lt with h | h
  · have e : {x : ℝ | cdfG x < t} = univ := eq_univ_of_forall fun x => h ▸ cdfG_lt_one x
    rw [e, probReal_univ, h]
  obtain ⟨y, hy⟩ : ∃ y, t ≤ cdfG y ∧ 0 ≤ y :=
    ((tendsto_cdfG.eventually_const_le h).and (eventually_ge_atTop 0)).exists
  have mem : t ∈ Icc (cdfG 0) (cdfG y) := ⟨cdfG_zero.le.trans t0, hy.1⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hy.2 continuous_cdfG.continuousOn mem
  have e : {z : ℝ | cdfG z < t} = Iio x := by
    ext z
    rw [← hx]
    exact strictMono_cdfG.lt_iff_lt
  rw [e, gauss_real_Iio, hx]

lemma gauss_real_cdfG_Ico {s t : ℝ} (s0 : 1 / 2 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) :
    (gaussianReal 0 1).real (cdfG ⁻¹' Ico s t) = t - s := by
  have e : cdfG ⁻¹' Ico s t = {x | cdfG x < t} \ {x | cdfG x < s} := by
    ext x
    exact ⟨fun h => ⟨h.2, not_lt.2 h.1⟩, fun h => ⟨not_lt.1 h.2, h.1⟩⟩
  have sub : {x : ℝ | cdfG x < s} ⊆ {x | cdfG x < t} := fun x h => lt_of_lt_of_le h st
  rw [e, measureReal_sdiff sub (measurableSet_lt continuous_cdfG.measurable measurable_const),
    gauss_real_cdfG_lt (s0.trans st) t1,
    gauss_real_cdfG_lt s0 (st.trans t1)]

/-- the positive or negative copy of the set where `cdfG |u|` lies in `[s, t)` -/
@[expose] def sideSet (b : Bool) (s t : ℝ) : Set ℝ :=
  cond b {u | 0 ≤ u ∧ cdfG u ∈ Ico s t} {u | u < 0 ∧ cdfG (-u) ∈ Ico s t}

lemma measurableSet_sideSet (b : Bool) (s t : ℝ) : MeasurableSet (sideSet b s t) := by
  have m : Measurable fun u => cdfG (-u) := (continuous_cdfG.comp continuous_neg).measurable
  cases b
  · exact (measurableSet_lt measurable_id measurable_const).inter (m measurableSet_Ico)
  · exact (measurableSet_le measurable_const measurable_id).inter (continuous_cdfG.measurable measurableSet_Ico)

lemma mem_sideSet_abs {b : Bool} {s t u : ℝ} (h : u ∈ sideSet b s t) : cdfG |u| ∈ Ico s t := by
  cases b
  · change u < 0 ∧ _ at h
    rw [abs_of_neg h.1]
    exact h.2
  · change 0 ≤ u ∧ _ at h
    rw [abs_of_nonneg h.1]
    exact h.2

lemma gauss_real_sideSet (b : Bool) {s t : ℝ} (s0 : 1 / 2 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) :
    (gaussianReal 0 1).real (sideSet b s t) = t - s := by
  have nonneg : ∀ u, cdfG u ∈ Ico s t → 0 ≤ u := fun u h => by
    have := s0.trans h.1
    rw [← cdfG_zero] at this
    exact strictMono_cdfG.le_iff_le.1 this
  have pos : sideSet true s t = cdfG ⁻¹' Ico s t := by
    ext u
    exact ⟨fun h => h.2, fun h => ⟨nonneg u h, h⟩⟩
  cases b
  swap
  · rw [pos, gauss_real_cdfG_Ico s0 st t1]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := measurePreserving_neg_gauss.measureReal_preimage (s := sideSet true s t)
    (measurableSet_sideSet true s t).nullMeasurableSet
  rw [pos, gauss_real_cdfG_Ico s0 st t1] at h
  rw [← h]
  refine measureReal_congr ?_
  have z : ∀ᵐ u ∂gaussianReal 0 1, u ≠ 0 := by
    rw [ae_iff]
    simp
  refine (z.mono fun u hu => ?_).set_eq
  refine ⟨fun g => g.2, fun g => ⟨?_, g⟩⟩
  have := nonneg (-u) g
  exact lt_of_le_of_ne (neg_nonneg.1 this) hu

/-- the intervals of a monotone sequence cover -/
lemma exists_Ico_of_monotone {f : ℕ → ℝ} {t : ℝ} : ∀ {n : ℕ}, t ∈ Ico (f 0) (f n) →
    ∃ i < n, t ∈ Ico (f i) (f (i + 1)) := by
  intro n
  induction n with
  | zero => exact fun h => absurd (h.1.trans_lt h.2) (lt_irrefl _)
  | succ n ih =>
    intro h
    rcases lt_or_ge t (f n) with c | c
    · obtain ⟨i, hi, m⟩ := ih ⟨h.1, c⟩
      exact ⟨i, hi.trans n.lt_succ_self, m⟩
    · exact ⟨n, n.lt_succ_self, c, h.2⟩

end SGF.StartText
