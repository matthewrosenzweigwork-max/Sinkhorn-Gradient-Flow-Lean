module
public import SinkhornGradientFlow.Plans.RowLaw
public import SinkhornGradientFlow.Functional.StronglyLogConcave

/-! # Conditional laws of the cross plan with a strongly log-concave target

First part of the proof of Lemma 3.3 (`lip`) of the manuscript (lines 2885–2920): the cross potential agrees almost
everywhere with a finite convex function on the whole space, the logarithm of a Laplace transform. Hence every
conditional law is strongly log-concave with the constant of the target, its covariance is at most `I/m` and its
centred exponential moments are at most `e^{|v|²/(2m)}`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {f g : V → ℝ} {m : ℝ}

/-- a convex set whose complement is a null set is the whole space -/
theorem eq_univ_of_convex_of_ae_mem {D : Set V} (hD : Convex ℝ D) (h : ∀ᵐ y ∂(volume : Measure V), y ∈ D) :
    D = univ := by
  refine eq_univ_of_forall fun y => ?_
  have h2 : ∀ᵐ z ∂(volume : Measure V), (2 : ℝ) • y - z ∈ D :=
    (Measure.measurePreserving_sub_left volume ((2 : ℝ) • y)).quasiMeasurePreserving.ae h
  obtain ⟨z, hz, hz'⟩ := (h.and h2).exists
  have := hD hz hz' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert this using 1
  rw [smul_sub, smul_smul]
  norm_num

/-- integrability and log-convexity of exponential integrals along a segment -/
theorem integrable_exp_convex_comb {Ω : Type*} [MeasurableSpace Ω] {r : Measure Ω} [NeZero r] {u w : Ω → ℝ}
    (hu : Measurable u) (hw : Measurable w) (iu : Integrable (fun x => Real.exp (u x)) r)
    (iw : Integrable (fun x => Real.exp (w x)) r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Integrable (fun x => Real.exp (a * u x + b * w x)) r ∧
      Real.log (∫ x, Real.exp (a * u x + b * w x) ∂r) ≤
        a * Real.log (∫ x, Real.exp (u x) ∂r) + b * Real.log (∫ x, Real.exp (w x) ∂r) := by
  have hA := integral_exp_pos iu
  have hB := integral_exp_pos iw
  set A := ∫ x, Real.exp (u x) ∂r
  set B := ∫ x, Real.exp (w x) ∂r
  set c := a * Real.log A + b * Real.log B
  -- pointwise convexity of the exponential after normalising both integrals
  have key (x : Ω) : Real.exp (a * u x + b * w x) ≤
      Real.exp c * (a * (Real.exp (u x) / A) + b * (Real.exp (w x) / B)) := by
    have h1 := convexOn_exp.2 (mem_univ (u x - Real.log A)) (mem_univ (w x - Real.log B)) ha hb hab
    simp only [smul_eq_mul, Real.exp_sub, Real.exp_log hA, Real.exp_log hB] at h1
    calc Real.exp (a * u x + b * w x)
        = Real.exp c * Real.exp (a * (u x - Real.log A) + b * (w x - Real.log B)) := by
          rw [← Real.exp_add]; congr 1; simp only [c]; ring
      _ ≤ _ := by gcongr
  have hi : Integrable (fun x => Real.exp c * (a * (Real.exp (u x) / A) + b * (Real.exp (w x) / B))) r :=
    (((iu.div_const A).const_mul a).add ((iw.div_const B).const_mul b)).const_mul _
  have hm : Measurable fun x => Real.exp (a * u x + b * w x) := by fun_prop
  have hj : Integrable (fun x => Real.exp (a * u x + b * w x)) r :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.abs_exp]; exact key x)
  refine ⟨hj, ?_⟩
  have h2 : ∫ x, Real.exp (a * u x + b * w x) ∂r ≤ Real.exp c := by
    refine (integral_mono hj hi key).trans_eq ?_
    rw [integral_const_mul, integral_add ((iu.div_const A).const_mul a) ((iw.div_const B).const_mul b),
      integral_const_mul, integral_const_mul, integral_div, integral_div, div_self hA.ne', div_self hB.ne',
      mul_one, mul_one, hab, mul_one]
  exact (Real.log_le_log (integral_exp_pos hj) h2).trans_eq (Real.log_exp c)

/-- a strongly log-concave law has the null sets of Lebesgue measure -/
theorem IsStronglyLogConcave.volume_absolutelyContinuous (hp : IsStronglyLogConcave m p) (hm : 0 < m) :
    (volume : Measure V) ≪ p.meas := by
  obtain ⟨U, hU, hH, hpU⟩ := hp
  rw [hpU]
  exact absolutelyContinuous_tilted (target_moments hm hU hH).1

/-- the cross potential agrees almost everywhere with a convex function on the whole space -/
theorem IsDualPair.exists_convexOn (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p) (hm : 0 < m) :
    ∃ g' : V → ℝ, ConvexOn ℝ univ g' ∧ g =ᵐ[p.meas] g' := by
  have hε := ε.2
  have hf := h.measurable_left
  have : NeZero q.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  have hcomb (y z x : V) (a b : ℝ) (hab : a + b = 1) : (⟪a • y + b • z, x⟫ - f x) / ε.1 =
      a * ((⟪y, x⟫ - f x) / ε.1) + b * ((⟪z, x⟫ - f x) / ε.1) := by
    obtain rfl : a = 1 - b := by linarith
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hmeas (y : V) : Measurable fun x => (⟪y, x⟫ - f x) / ε.1 := by fun_prop
  have hall : {y | Integrable (fun x => Real.exp ((⟪y, x⟫ - f x) / ε.1)) q.meas} = univ := by
    refine eq_univ_of_convex_of_ae_mem ?_
      ((hp.volume_absolutelyContinuous hm).ae_le (h.swap.ae_exp_eq.mono fun y hy => hy.1))
    intro y hy z hz a b ha hb hab
    simp only [mem_ofPred_eq, hcomb y z _ a b hab]
    exact (integrable_exp_convex_comb (hmeas y) (hmeas z) hy hz ha hb hab).1
  have hint (y : V) : Integrable (fun x => Real.exp ((⟪y, x⟫ - f x) / ε.1)) q.meas := by
    have := mem_univ y; rwa [← hall] at this
  refine ⟨fun y => ε.1 * Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / ε.1) ∂q.meas),
    ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩, ?_⟩
  · have h1 := (integrable_exp_convex_comb (hmeas y) (hmeas z) (hint y) (hint z) ha hb hab).2
    simp only [hcomb y z _ a b hab, smul_eq_mul]
    nlinarith
  · filter_upwards [h.swap.ae_exp_eq] with y hy
    rw [hy.2, Real.log_exp]
    field_simp

/-- **every conditional law of the cross plan is strongly log-concave** with the constant of the target -/
theorem IsDualPair.exists_rowLaw_eq_tilted_neg (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (x : V) :
    ∃ W : V → ℝ, StrongConvexOn univ m W ∧ rowLaw ε p g x = volume.tilted fun y => -W y := by
  obtain ⟨g', hg', hgg'⟩ := h.exists_convexOn hp hm
  rw [rowLaw_congr ε p (g' := g') (a := 0) (by simpa using hgg') x]
  exact SGF.exists_rowLaw_eq_tilted_neg hp hm ε hg' x

theorem IsDualPair.isProbabilityMeasure_rowLaw_cross (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (x : V) : IsProbabilityMeasure (rowLaw ε p g x) := by
  obtain ⟨W, hW, e⟩ := h.exists_rowLaw_eq_tilted_neg hp hm x
  rw [e]; exact isProbabilityMeasure_tilted_neg hW hm

theorem IsDualPair.memLp_id_rowLaw_cross (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (x : V) : MemLp id 2 (rowLaw ε p g x) := by
  obtain ⟨W, hW, e⟩ := h.exists_rowLaw_eq_tilted_neg hp hm x
  rw [e]; exact memLp_id_tilted_neg hW hm

/-- the covariance of every conditional law of the cross plan is at most `I/m` -/
theorem IsDualPair.variance_inner_rowLaw_cross_le (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (x v : V) : variance (fun y => ⟪v, y⟫) (rowLaw ε p g x) ≤ ‖v‖ ^ 2 / m := by
  obtain ⟨W, hW, e⟩ := h.exists_rowLaw_eq_tilted_neg hp hm x
  rw [e]; exact variance_inner_tilted_neg_le hW hm v

/-- every conditional law of the cross plan has a Gaussian moment of any order below `m/2` -/
theorem IsDualPair.integrable_exp_mul_sq_rowLaw_cross (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (x : V) {c : ℝ} (hc : c < m / 2) :
    Integrable (fun y => Real.exp (c * ‖y‖ ^ 2)) (rowLaw ε p g x) := by
  obtain ⟨W, hW, e⟩ := h.exists_rowLaw_eq_tilted_neg hp hm x
  have := Port.StrongConvexOn.integrable_exp_mul_sq_norm_gibbsMeasure hW hc
  rwa [Port.gibbsMeasure_def, ← e] at this

theorem IsDualPair.integrable_exp_inner_rowLaw_cross (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p)
    (hm : 0 < m) (x v b : V) : Integrable (fun y => Real.exp ⟪v, y - b⟫) (rowLaw ε p g x) := by
  have h1 := (h.integrable_exp_mul_sq_rowLaw_cross hp hm x (c := m / 4) (by linarith)).const_mul
    (Real.exp (‖v‖ ^ 2 / m - ⟪v, b⟫))
  have hG : Measurable fun y : V => Real.exp ⟪v, y - b⟫ := by fun_prop
  refine h1.mono' hG.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp, inner_sub_right]
  have h2 := real_inner_le_norm v y
  have h3 : ‖v‖ * ‖y‖ ≤ ‖v‖ ^ 2 / m + m / 4 * ‖y‖ ^ 2 := by
    have : ‖v‖ ^ 2 / m + m / 4 * ‖y‖ ^ 2 - ‖v‖ * ‖y‖ = (‖v‖ - m / 2 * ‖y‖) ^ 2 / m := by field_simp; ring
    have h4 : 0 ≤ (‖v‖ - m / 2 * ‖y‖) ^ 2 / m := by positivity
    linarith
  linarith

/-- the centred exponential moments of every conditional law of the cross plan -/
theorem IsDualPair.integral_exp_inner_sub_rowLaw_cross_le (h : IsDualPair ε q p f g)
    (hp : IsStronglyLogConcave m p) (hm : 0 < m) (x v : V) :
    ∫ y, Real.exp (⟪v, y⟫ - ∫ z, ⟪v, z⟫ ∂(rowLaw ε p g x)) ∂(rowLaw ε p g x) ≤ Real.exp (‖v‖ ^ 2 / (2 * m)) := by
  obtain ⟨W, hW, e⟩ := h.exists_rowLaw_eq_tilted_neg hp hm x
  rw [e]; exact integral_exp_inner_sub_tilted_neg_le hW hm v

end SGF
