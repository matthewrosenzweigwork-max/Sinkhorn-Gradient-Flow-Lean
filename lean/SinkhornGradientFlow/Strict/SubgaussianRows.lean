module
public import SinkhornGradientFlow.Flow.MeanEntropy
public import SinkhornGradientFlow.Flow.Support
public import SinkhornGradientFlow.Flow.Characteristic
public import SinkhornGradientFlow.Strict.OutwardField
public import Mathlib.Probability.Moments.SubGaussian

/-! # The one-sided estimate for targets of bounded support (Corollary 5.4, l. 6157–6166)

Lemma 3.3 needs only that the conditional laws of the cross plan have subgaussian exponential moments. This holds with constant `R⁻²`
if the target is carried by the ball of radius `R`. The two proofs up to `mul_norm_condMeanLp_sub_sq_le_of_rows` repeat those of
`Flow/MeanEntropy.lean` and `Flow/Lipschitz.lean` under this weaker hypothesis. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- all conditional laws with second marginal `p` have centred exponential moments at most `e^{|v|²/(2m)}` -/
@[expose] def HasSubgaussianRows (ε : Coeff) (p : PTwo V) (m : ℝ) : Prop :=
  ∀ q f g, IsDualPair ε q p f g → ∀ x, IsProbabilityMeasure (rowLaw ε p g x) ∧ Integrable (fun y => y) (rowLaw ε p g x) ∧
    ∀ v b : V, Integrable (fun y => Real.exp ⟪v, y - b⟫) (rowLaw ε p g x) ∧
      ∫ y, Real.exp (⟪v, y⟫ - ∫ z, ⟪v, z⟫ ∂(rowLaw ε p g x)) ∂(rowLaw ε p g x) ≤ Real.exp (‖v‖ ^ 2 / (2 * m))

theorem hasGaussianMoment_of_ae_norm_le {p : PTwo V} {R : ℝ} (h : ∀ᵐ y ∂p.meas, ‖y‖ ≤ R) : HasGaussianMoment p.meas :=
  ⟨1, one_pos, Integrable.of_bound (by fun_prop) (Real.exp (R ^ 2)) (h.mono fun y hy => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2))⟩

/-- Hoeffding's lemma for the conditional laws of a target of bounded support -/
theorem hasSubgaussianRows_of_ae_norm_le (ε : Coeff) {p : PTwo V} {R : ℝ} (hR : 0 < R) (h : ∀ᵐ y ∂p.meas, ‖y‖ ≤ R) :
    HasSubgaussianRows ε p (R ^ 2)⁻¹ := fun q f g hd x => by
  have hP := hd.isProbabilityMeasure_rowLaw (.inl (hasGaussianMoment_of_ae_norm_le h)) x
  have h1 : ∀ᵐ y ∂(rowLaw ε p g x), ‖y‖ ≤ R := (tilted_absolutelyContinuous p.meas _).ae_le h
  have h2 : ∀ v : V, ∀ᵐ y ∂(rowLaw ε p g x), ⟪v, y⟫ ∈ Icc (-(‖v‖ * R)) (‖v‖ * R) := fun v => h1.mono fun y hy =>
    abs_le.1 ((abs_real_inner_le_norm v y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  refine ⟨hP, Integrable.of_bound (by fun_prop) R h1, fun v b => ⟨?_, ?_⟩⟩
  · refine Integrable.of_bound (by fun_prop) (Real.exp (‖v‖ * R - ⟪v, b⟫)) ((h2 v).mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, inner_sub_right]
    exact Real.exp_le_exp.2 (by linarith [hy.2])
  · have h3 := (hasSubgaussianMGF_of_mem_Icc (X := fun y => ⟪v, y⟫) (by fun_prop) (h2 v)).mgf_le 1
    simp only [mgf, one_mul] at h3
    refine h3.trans_eq (congrArg _ ?_)
    have h4 : 0 ≤ ‖v‖ * R := by positivity
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_of_nonneg (by linarith)]
    push_cast
    field_simp
    ring

section rows
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
  [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
  {ε : Coeff} {q p : PTwo V} {f g : V → ℝ} {X : Ω₁ → V} {Y : Ω₂ → V} {m : ℝ} {s' : Ω₁ × Ω₂ → ℝ}

/-- (meanentropy) at almost every label: `s'` is the exponent of any other coupling of the labels -/
theorem IsDualPair.ae_half_mul_norm_rowMean_sub_sq_le_of_rows (h : IsDualPair ε q p f g) (hp : HasSubgaussianRows ε p m)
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
  have hrow := (hp q f g h (X u)).1
  have hidi : Integrable (fun y => y) (rowLaw ε p g (X u)) :=
    (hp q f g h (X u)).2.1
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
  have hbound := ((hp q f g h (X u)).2.2 w 0).2
  rw [integral_inner hidi, ← h.condMean_eq] at hbound
  simp only [← inner_sub_right] at hbound
  have e1 (v : Ω₂) : Real.exp (s' (u, v)) *
      Real.exp (⟪w, Y v - condMean ε q p (X u)⟫ - (s' (u, v) - labelExp ε f g X Y (u, v))) =
      (fun y : V => Real.exp ((⟪X u, y⟫ - f (X u) - g y) / ε.1) * Real.exp ⟪w, y - condMean ε q p (X u)⟫) (Y v) := by
    simp only [labelExp]
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hint : Integrable (fun y : V => Real.exp ⟪w, y - condMean ε q p (X u)⟫) (rowLaw ε p g (X u)) :=
    ((hp q f g h (X u)).2.2 w _).1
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
theorem IsDualPair.half_mul_integral_norm_rowMean_sub_sq_le_of_rows (h : IsDualPair ε q p f g)
    (hp : HasSubgaussianRows ε p m) (hm : 0 < m) (hX : MeasurePreserving X l₁ q.meas)
    (hY : MeasurePreserving Y l₂ p.meas) (hs' : Measurable s') (h' : IsCoupling (expPlan l₁ l₂ s') l₁ l₂)
    (hi : Integrable (fun z => s' z - labelExp ε f g X Y z) (expPlan l₁ l₂ s')) :
    m / 2 * ∫ u, ‖rowMean l₂ s' Y u - condMean ε q p (X u)‖ ^ 2 ∂l₁ ≤
      ∫ z, (s' z - labelExp ε f g X Y z) ∂(expPlan l₁ l₂ s') := by
  have hj := (integrable_expPlan_iff hs').1 hi
  rw [integral_expPlan hs', integral_prod _ hj, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun u => by positivity) hj.integral_prod_left
    (h.ae_half_mul_norm_rowMean_sub_sq_le_of_rows hp hm hX hY hs' h' hi)

end rows

section labels
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Coeff} {p : PTwo V} {m : ℝ}

/-- (crosslip) before applying the Cauchy–Schwarz inequality -/
theorem mul_norm_condMeanLp_sub_sq_le_of_rows (hm : 0 < m) (hp : HasSubgaussianRows ε p m) (X Z : Lp V 2 P) :
    m * ε.1 * ‖condMeanLp ε p X - condMeanLp ε p Z‖ ^ 2 ≤ ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫ := by
  have hε := ε.2
  obtain ⟨f, g, h⟩ := exists_isDualPair ε (lawOf X) p
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε (lawOf Z) p
  have hX := measurePreserving_lawOf X
  have hZ := measurePreserving_lawOf Z
  have hY : MeasurePreserving (id : V → V) p.meas p.meas := MeasurePreserving.id _
  have hs := h.measurable_label hX.measurable hY.measurable
  have hs' := h'.measurable_label hZ.measurable hY.measurable
  have hc := h.isCoupling_label hX hY
  have hc' := h'.isCoupling_label hZ hY
  obtain ⟨i1, e1⟩ := inner_condMeanLp_eq X (X - Z) h
  obtain ⟨i2, e2⟩ := inner_condMeanLp_eq Z (X - Z) h'
  have hsub : ∀ᵐ w ∂P, (X - Z : Lp V 2 P) w = X w - Z w := Lp.coeFn_sub X Z
  have hk (z : Ω × V) (hz : (X - Z : Lp V 2 P) z.1 = X z.1 - Z z.1) :
      ⟪(X - Z : Lp V 2 P) z.1, z.2⟫ / ε.1 = ⟪X z.1, id z.2⟫ / ε.1 - ⟪Z z.1, id z.2⟫ / ε.1 := by
    rw [hz, inner_sub_left, sub_div]; rfl
  -- the exponents differ by the scaled dot product with `X - Z`
  have k1 := (i1.div_const ε.1).congr ((hc.measurePreserving_fst.quasiMeasurePreserving.ae hsub).mono fun z hz => hk z hz)
  have k2 := (i2.div_const ε.1).congr ((hc'.measurePreserving_fst.quasiMeasurePreserving.ae hsub).mono fun z hz => hk z hz)
  obtain ⟨j1, j2, j3⟩ := h.label_transfer h' hX hY hZ hY (fun z => rfl) k1 k2
  have a1 : ∫ z, (⟪X z.1, id z.2⟫ / ε.1 - ⟪Z z.1, id z.2⟫ / ε.1) ∂(expPlan P p.meas (labelExp ε f g X id)) =
      ⟪X - Z, condMeanLp ε p X⟫ / ε.1 := by
    rw [← e1, ← integral_div]
    exact integral_congr_ae ((hc.measurePreserving_fst.quasiMeasurePreserving.ae hsub).mono fun z hz => (hk z hz).symm)
  have a2 : ∫ z, (⟪X z.1, id z.2⟫ / ε.1 - ⟪Z z.1, id z.2⟫ / ε.1) ∂(expPlan P p.meas (labelExp ε f' g' Z id)) =
      ⟪X - Z, condMeanLp ε p Z⟫ / ε.1 := by
    rw [← e2, ← integral_div]
    exact integral_congr_ae ((hc'.measurePreserving_fst.quasiMeasurePreserving.ae hsub).mono fun z hz => (hk z hz).symm)
  rw [a1, a2] at j3
  -- both one-sided entropy bounds
  have b1 := h'.half_mul_integral_norm_rowMean_sub_sq_le_of_rows hp hm hZ hY hs hc j1
  have b2 := h.half_mul_integral_norm_rowMean_sub_sq_le_of_rows hp hm hX hY hs' hc' (j2.neg.congr (ae_of_all _ fun z => by simp))
  have c1 : ∫ u, ‖rowMean p.meas (labelExp ε f g X id) id u - condMean ε (lawOf Z) p (Z u)‖ ^ 2 ∂P =
      ‖condMeanLp ε p X - condMeanLp ε p Z‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [h.rowMean_label hX hY, coeFn_condMeanLp ε p X, coeFn_condMeanLp ε p Z,
      Lp.coeFn_sub (condMeanLp ε p X) (condMeanLp ε p Z)] with w w1 w2 w3 w4
    rw [w1, w4, Pi.sub_apply, w2, w3]
  have c2 : ∫ u, ‖rowMean p.meas (labelExp ε f' g' Z id) id u - condMean ε (lawOf X) p (X u)‖ ^ 2 ∂P =
      ‖condMeanLp ε p X - condMeanLp ε p Z‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [h'.rowMean_label hZ hY, coeFn_condMeanLp ε p X, coeFn_condMeanLp ε p Z,
      Lp.coeFn_sub (condMeanLp ε p X) (condMeanLp ε p Z)] with w w1 w2 w3 w4
    rw [w1, w4, Pi.sub_apply, w2, w3, norm_sub_rev]
  rw [c1] at b1
  rw [c2] at b2
  have d2 : ∫ z, (labelExp ε f' g' Z id z - labelExp ε f g X id z) ∂(expPlan P p.meas (labelExp ε f' g' Z id)) =
      -∫ z, (labelExp ε f g X id z - labelExp ε f' g' Z id z) ∂(expPlan P p.meas (labelExp ε f' g' Z id)) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by simp)
  rw [d2] at b2
  have key : m * ‖condMeanLp ε p X - condMeanLp ε p Z‖ ^ 2 ≤
      ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫ / ε.1 := by
    rw [inner_sub_right, sub_div]; linarith
  rw [le_div_iff₀ hε] at key
  linarith

/-- (crosslip): the cross mean is Lipschitz on the space of labels -/
theorem norm_condMeanLp_sub_le_of_rows (hm : 0 < m) (hp : HasSubgaussianRows ε p m) (X Z : Lp V 2 P) :
    ‖condMeanLp ε p X - condMeanLp ε p Z‖ ≤ (m * ε.1)⁻¹ * ‖X - Z‖ := by
  have hmε : 0 < m * ε.1 := mul_pos hm ε.2
  have h1 := mul_norm_condMeanLp_sub_sq_le_of_rows hm hp X Z
  have h2 := real_inner_le_norm (X - Z) (condMeanLp ε p X - condMeanLp ε p Z)
  rcases (norm_nonneg (condMeanLp ε p X - condMeanLp ε p Z)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hmε]
    nlinarith

/-- (onesided) for these targets -/
theorem inner_sub_drift_sub_le_of_rows (hm : 0 < m) (hp : HasSubgaussianRows ε p m) (X Z : Lp V 2 P) :
    ⟪X - Z, drift ε p X - drift ε p Z⟫ ≤ (m * ε.1)⁻¹ * ‖X - Z‖ ^ 2 := by
  have h1 := inner_sub_selfMean_sub_nonneg ε X Z
  have h2 := (real_inner_le_norm (X - Z) (condMeanLp ε p X - condMeanLp ε p Z)).trans
    (mul_le_mul_of_nonneg_left (norm_condMeanLp_sub_le_of_rows (ε := ε) hm hp X Z) (norm_nonneg _))
  have e : ⟪X - Z, drift ε p X - drift ε p Z⟫ = ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫ -
      ⟪X - Z, condMeanLp ε (lawOf X) X - condMeanLp ε (lawOf Z) Z⟫ := by
    rw [← inner_sub_right, drift, drift]; congr 1; abel
  rw [e]
  nlinarith

end labels

end SGF
