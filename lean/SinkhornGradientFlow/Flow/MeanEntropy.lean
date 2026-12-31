module
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.CrossRow

/-! # The entropy controls the difference of conditional means

(meanentropy) of the manuscript (line 2921) and its integrated form on the space of labels (lines 2926–2932). The
second plan may use a different target, as in the proof of (ng:eq:transfer-rough). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- if the law `e^{-h} r` has centred exponential moments at most `e^{|v|²/(2m)}` about `b`, then the relative entropy
`∫ h dr` controls the squared distance of the mean of `r` from `b` -/
theorem half_mul_norm_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {r : Measure Ω} [IsProbabilityMeasure r]
    {h : Ω → ℝ} {Y : Ω → V} {b : V} {m : ℝ} (hm : 0 < m) (hh : Integrable h r) (hY : Integrable Y r)
    (H : ∀ v : V, Integrable (fun w => Real.exp (⟪v, Y w - b⟫ - h w)) r ∧
      ∫ w, Real.exp (⟪v, Y w - b⟫ - h w) ∂r ≤ Real.exp (‖v‖ ^ 2 / (2 * m))) :
    m / 2 * ‖∫ w, Y w ∂r - b‖ ^ 2 ≤ ∫ w, h w ∂r := by
  have hYb : Integrable (fun w => Y w - b) r := hY.sub (integrable_const b)
  have key (v : V) : ⟪v, ∫ w, Y w ∂r - b⟫ - ∫ w, h w ∂r ≤ ‖v‖ ^ 2 / (2 * m) := by
    obtain ⟨i1, i2⟩ := H v
    set c := ‖v‖ ^ 2 / (2 * m)
    have i3 : Integrable (fun w => ⟪v, Y w - b⟫ - h w) r := (hYb.const_inner v).sub hh
    have h1 : ∫ w, (⟪v, Y w - b⟫ - h w - c + 1) ∂r ≤ ∫ w, Real.exp (-c) * Real.exp (⟪v, Y w - b⟫ - h w) ∂r := by
      refine integral_mono ((i3.sub (integrable_const c)).add (integrable_const 1)) (i1.const_mul _) fun w => ?_
      have := Real.add_one_le_exp (-c + (⟪v, Y w - b⟫ - h w))
      rw [Real.exp_add] at this
      simp only
      linarith
    have h2 : ∫ w, (⟪v, Y w - b⟫ - h w - c + 1) ∂r = ⟪v, ∫ w, Y w ∂r - b⟫ - ∫ w, h w ∂r - c + 1 := by
      have i4 : Integrable (fun w => ⟪v, Y w - b⟫ - h w - c) r := i3.sub (integrable_const c)
      rw [integral_add i4 (integrable_const 1), integral_sub i3 (integrable_const c),
        integral_sub (hYb.const_inner v) hh, integral_inner hYb, integral_sub hY (integrable_const b)]
      simp
    have h3 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    rw [integral_const_mul, h2] at h1
    have h4 := mul_le_mul_of_nonneg_left i2 (Real.exp_pos (-c)).le
    linarith
  have h5 := key (m • (∫ w, Y w ∂r - b))
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h5
  have h6 : m ^ 2 * ‖∫ w, Y w ∂r - b‖ ^ 2 / (2 * m) = m / 2 * ‖∫ w, Y w ∂r - b‖ ^ 2 := by field_simp
  rw [h6] at h5
  linarith

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
  [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
  {ε : Coeff} {q p : PTwo V} {f g : V → ℝ} {X : Ω₁ → V} {Y : Ω₂ → V} {m : ℝ} {s' : Ω₁ × Ω₂ → ℝ}

/-- (meanentropy) at almost every label: `s'` is the exponent of any other coupling of the labels -/
theorem IsDualPair.ae_half_mul_norm_rowMean_sub_sq_le (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (hX : MeasurePreserving X l₁ q.meas) (hY : MeasurePreserving Y l₂ p.meas) (hs' : Measurable s')
    (h' : IsCoupling (expPlan l₁ l₂ s') l₁ l₂)
    (hi : Integrable (fun z => s' z - labelExp ε f g X Y z) (expPlan l₁ l₂ s')) :
    ∀ᵐ u ∂l₁, m / 2 * ‖rowMean l₂ s' Y u - condMean ε q p (X u)‖ ^ 2 ≤
      ∫ v, Real.exp (s' (u, v)) * (s' (u, v) - labelExp ε f g X Y (u, v)) ∂l₂ := by
  have hf := h.measurable_left
  have hg := h.measurable_right
  have hXm := hX.measurable
  have hYm := hY.measurable
  have hs := h.measurable_label hXm hYm
  have hYi : Integrable Y l₂ := hY.integrable_comp_of_integrable p.integrable_id
  filter_upwards [ae_row_expPlan hs' h', ae_isProbabilityMeasure_row hs' h',
    ae_integrable_row hs' h' hYm hYi, ((integrable_expPlan_iff hs').1 hi).prod_right_ae,
    hX.quasiMeasurePreserving.ae h.ae_rowLaw_eq] with u r1 r2 r3 r4 r5
  have hsm : Measurable fun v => s' (u, v) := by fun_prop
  have hem : Measurable fun v => Real.exp (s' (u, v)) := by fun_prop
  have hE : ∀ v : Ω₂, 0 ≤ Real.exp (s' (u, v)) := fun v => (Real.exp_pos _).le
  have hrow := h.isProbabilityMeasure_rowLaw_cross hp hm (X u)
  have hidi : Integrable (fun y => y) (rowLaw ε p g (X u)) :=
    (h.memLp_id_rowLaw_cross hp hm (X u)).integrable (by norm_num)
  have hYr : Integrable Y (l₂.withDensity fun v => ENNReal.ofReal (Real.exp (s' (u, v)))) := by
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    simpa [hE] using r3
  have hmean : ∫ v, Y v ∂(l₂.withDensity fun v => ENNReal.ofReal (Real.exp (s' (u, v)))) = rowMean l₂ s' Y u := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    simp [rowMean, hE]
  have main := half_mul_norm_sub_sq_le (r := l₂.withDensity fun v => ENNReal.ofReal (Real.exp (s' (u, v))))
    (h := fun v => s' (u, v) - labelExp ε f g X Y (u, v)) (Y := Y) (b := condMean ε q p (X u)) hm
    ((integrable_withDensity_ofReal_iff hem hE).2 r4) hYr ?_
  · rwa [hmean, integral_withDensity_ofReal hem hE] at main
  intro w
  -- the exponential moments under the second row are those of the conditional law of the first plan
  have hG : Measurable fun y : V => Real.exp ⟪w, y - condMean ε q p (X u)⟫ := by fun_prop
  have hDm : Measurable fun y : V => Real.exp ((⟪X u, y⟫ - f (X u) - g y) / ε.1) := by fun_prop
  have hbound := h.integral_exp_inner_sub_rowLaw_cross_le hp hm (X u) w
  rw [integral_inner hidi, ← h.condMean_eq] at hbound
  simp only [← inner_sub_right] at hbound
  have e1 (v : Ω₂) : Real.exp (s' (u, v)) *
      Real.exp (⟪w, Y v - condMean ε q p (X u)⟫ - (s' (u, v) - labelExp ε f g X Y (u, v))) =
      (fun y : V => Real.exp ((⟪X u, y⟫ - f (X u) - g y) / ε.1) * Real.exp ⟪w, y - condMean ε q p (X u)⟫) (Y v) := by
    simp only [labelExp]
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hint : Integrable (fun y : V => Real.exp ⟪w, y - condMean ε q p (X u)⟫) (rowLaw ε p g (X u)) :=
    h.integrable_exp_inner_rowLaw_cross hp hm (X u) w _
  constructor
  · rw [integrable_withDensity_ofReal_iff hem hE]
    simp only [e1]
    rw [r5, integrable_withDensity_ofReal_iff hDm fun y => (Real.exp_pos _).le] at hint
    exact hY.integrable_comp_of_integrable hint
  · rw [integral_withDensity_ofReal hem hE]
    simp only [e1]
    rw [r5, integral_withDensity_ofReal hDm fun y => (Real.exp_pos _).le, ← hY.map_eq,
      integral_map hYm.aemeasurable (by fun_prop)] at hbound
    exact hbound

/-- the integrated form: the relative entropy of the plans controls the conditional means in `L²` -/
theorem IsDualPair.half_mul_integral_norm_rowMean_sub_sq_le (h : IsDualPair ε q p f g)
    (hp : IsStronglyLogConcave m p) (hm : 0 < m) (hX : MeasurePreserving X l₁ q.meas)
    (hY : MeasurePreserving Y l₂ p.meas) (hs' : Measurable s') (h' : IsCoupling (expPlan l₁ l₂ s') l₁ l₂)
    (hi : Integrable (fun z => s' z - labelExp ε f g X Y z) (expPlan l₁ l₂ s')) :
    m / 2 * ∫ u, ‖rowMean l₂ s' Y u - condMean ε q p (X u)‖ ^ 2 ∂l₁ ≤
      ∫ z, (s' z - labelExp ε f g X Y z) ∂(expPlan l₁ l₂ s') := by
  have hj := (integrable_expPlan_iff hs').1 hi
  rw [integral_expPlan hs', integral_prod _ hj, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun u => by positivity) hj.integral_prod_left
    (h.ae_half_mul_norm_rowMean_sub_sq_le hp hm hX hY hs' h' hi)

end SGF
