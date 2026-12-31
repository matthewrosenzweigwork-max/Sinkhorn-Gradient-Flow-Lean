module

public import SinkhornGradientFlow.Slow.Poly
import SinkhornGradientFlow.Independent.TargetJoint
import SinkhornGradientFlow.Independent.FastTarget

/-! # Proposition C.11: the target, the comparison target and the initial law; uniform moments (l. 17626, 17701, 17727) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

section general

variable {ι : Type} [Fintype ι]

/-- a monomial lies below a multiple of `e^{a|x|²}` -/
theorem abs_monomialAt_le_exp (α : ι →₀ ℕ) {a : ℝ} (ha : 0 < a) : ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ ι, |monomialAt α x| ≤ C * Real.exp (a * ‖x‖ ^ 2) := by
  set n := Finsupp.degree α
  refine ⟨1 + n ! / a ^ n, by positivity, fun x => ?_⟩
  have h1 : |monomialAt α x| ≤ ‖x‖ ^ n := abs_monomialAt_le α (abs_apply_le x)
  have h2 : ‖x‖ ^ n ≤ 1 + (‖x‖ ^ 2) ^ n := by
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    nlinarith [sq_nonneg (‖x‖ ^ n - 1), sq_nonneg (‖x‖ ^ n)]
  have h3 := Real.pow_div_factorial_le_exp (a * ‖x‖ ^ 2) (by positivity) n
  have h4 : (‖x‖ ^ 2) ^ n ≤ n ! / a ^ n * Real.exp (a * ‖x‖ ^ 2) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h5 : (1 : ℝ) ≤ Real.exp (a * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
  linarith

/-- a bound for an exponential moment -/
def ExpBound {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] (a C : ℝ) (μ : Measure V) : Prop :=
  Integrable (fun x => Real.exp (a * ‖x‖ ^ 2)) μ ∧ ∫ x, Real.exp (a * ‖x‖ ^ 2) ∂μ ≤ C

theorem ExpBound.anti {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {a a' C : ℝ} {μ : Measure V} (h : ExpBound a C μ) (ha : a' ≤ a) :
    ExpBound a' C μ := by
  have le : ∀ x : V, Real.exp (a' * ‖x‖ ^ 2) ≤ Real.exp (a * ‖x‖ ^ 2) := fun x => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have i : Integrable (fun x : V => Real.exp (a' * ‖x‖ ^ 2)) μ := h.1.mono' (by fun_prop) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact le x)
  exact ⟨i, (integral_mono i h.1 le).trans h.2⟩

theorem ExpBound.mono {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] {a C C' : ℝ} {μ : Measure V} (h : ExpBound a C μ) (hC : C ≤ C') : ExpBound a C' μ :=
  ⟨h.1, h.2.trans hC⟩

theorem ExpBound.of_le {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] {a C c : ℝ} {μ ν : Measure V} (h : ExpBound a C μ) (c0 : 0 ≤ c)
    (le : ν ≤ ENNReal.ofReal c • μ) : ExpBound a (c * C) ν := by
  have i := h.1.smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  refine ⟨i.mono_measure le, (integral_mono_measure le (.of_forall fun _ => (Real.exp_pos _).le) i).trans ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal c0, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h.2 c0

theorem ExpBound.gaussianMomentLE {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] {a C : ℝ} {μ : Measure V} (h : ExpBound a C μ) : GaussianMomentLE a C μ := by
  unfold GaussianMomentLE
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h.2

theorem ExpBound.moment {a C : ℝ} (ha : 0 < a) (α : ι →₀ ℕ) : ∃ M, ∀ μ : Measure (EuclideanSpace ℝ ι), ExpBound a C μ →
    Integrable (monomialAt α) μ ∧ |rawMoment μ α| ≤ M := by
  obtain ⟨K, K0, hK⟩ := abs_monomialAt_le_exp α ha
  refine ⟨K * C, fun μ h => ?_⟩
  have i := h.1.const_mul K
  refine ⟨i.mono' (contDiff_monomialAt α (n := 0)).continuous.aestronglyMeasurable (.of_forall hK), ?_⟩
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) i (.of_forall hK)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 K0

end general

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable (D : Data J e e')

theorem continuous_r (D : Data J e e') {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) : Continuous (D.r₁ t) ∧ Continuous (D.r₂ t) ∧ Continuous (D.r t) :=
  ⟨(D.block₁.analytic t ht).continuous, (D.block₂.analytic t ht).continuous, (D.target t ht).analytic.continuous⟩

/-- `p_t⁰` is the law of independent factors -/
theorem p0_eq {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) :
    D.p0 t = (((D.p₁ t).meas.prod (D.p₂ t).meas).prod (lineGaussian D.B)).map fun w => joint w.1.1 w.1.2 w.2 := by
  have h := Target.density_map (B := D.B) D.pair.pos (D.continuous_r ht).1.measurable (D.continuous_r ht).2.1.measurable (D.block₁.pos t ht) (D.block₂.pos t ht)
    (D.block₁.density t ht) (D.block₂.density t ht) (fun _ => 1) measurable_const fun _ => zero_le_one
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul, one_mul] at h
  exact h.symm

theorem star_eq : D.star = ((D.S.law.prod D.S'.law).prod (lineGaussian D.B)).map fun w => joint w.1.1 w.1.2 w.2 := CodePair.mixLaw_zero D.pair

omit [NeZero J] in
theorem measurable_joint : Measurable fun w : (Blk J e × Blk J e') × ℝ => joint w.1.1 w.1.2 w.2 :=
  (Target.preserving_Jm (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).measurable

instance prob_label : IsProbabilityMeasure (labelMeasure D.B D.S D.S') := by
  refine ⟨?_⟩
  have h := CodePair.integral_label D.pair (F := fun _ => 1) measurable_const fun _ => integrable_const _
  have fin : IsFiniteMeasure (labelMeasure D.B D.S D.S') := (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h.1
  have h2 := h.2
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h2
  have h3 := D.sum_wt
  rw [Fintype.sum_prod_type] at h3
  rw [show ∑ i, ∑ j, D.S.a i * D.S'.a j = 1 from h3] at h2
  exact (ENNReal.toReal_eq_one_iff _).1 h2

instance prob_star : IsProbabilityMeasure D.star := by
  unfold star mixLaw
  exact (Measure.isProbabilityMeasure_map_iff (CodePair.measurable_joint_mix D.pair 0).aemeasurable).2 inferInstance

theorem prob_law₁ : IsProbabilityMeasure D.S.law := D.source₁ ▸ (D.q₁ : ProbabilityMeasure (Blk J e)).2
theorem prob_law₂ : IsProbabilityMeasure D.S'.law := D.source₂ ▸ (D.q₂ : ProbabilityMeasure (Blk J e')).2

theorem prob_p0 {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) : IsProbabilityMeasure (D.p0 t) := by
  rw [D.p0_eq ht]
  have : IsProbabilityMeasure (D.p₁ t).meas := (D.p₁ t : ProbabilityMeasure (Blk J e)).2
  have : IsProbabilityMeasure (D.p₂ t).meas := (D.p₂ t : ProbabilityMeasure (Blk J e')).2
  exact (Measure.isProbabilityMeasure_map_iff measurable_joint.aemeasurable).2 inferInstance

/-- the target lies below a multiple of the comparison target -/
theorem target_le {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) : (D.p t).meas ≤ ENNReal.ofReal (D.Ck' 0) • D.p0 t := by
  have T := D.target t ht
  have c := D.continuous_r ht
  have C0 : 0 ≤ D.Ck' 0 := (norm_nonneg _).trans (T.ratio_deriv 0 0)
  have m : Measurable fun z : Jt J e e' => ENNReal.ofReal (D.r₁ t (blockOne z) * D.r₂ t (blockTwo z) * gaussianPDFReal 0 ⟨D.B ^ 2, sq_nonneg D.B⟩ (lastCoord z)) := by
    refine ((c.1.measurable.comp ?_).mul (c.2.1.measurable.comp ?_)).mul ((measurable_gaussianPDFReal _ _).comp continuous_lastCoord.measurable) |>.ennreal_ofReal
    · exact (Target.L1 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable
    · exact (Target.L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous.measurable
  rw [show (D.p t).meas = _ from T.density, p0, ← withDensity_smul _ m]
  refine withDensity_mono (.of_forall fun z => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul C0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := T.ratio_deriv 0 z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have pos : 0 < D.r₁ t (blockOne z) * D.r₂ t (blockTwo z) * gaussianPDFReal 0 ⟨D.B ^ 2, sq_nonneg D.B⟩ (lastCoord z) :=
    mul_pos (mul_pos (D.block₁.pos t ht _) (D.block₂.pos t ht _)) (gaussianPDFReal_pos _ _ _ (Target.var_ne D.pair.pos))
  exact (div_le_iff₀ pos).1 ((le_abs_self _).trans h)

/-- **uniform Gaussian moments** of the targets and of the two arrays -/
theorem exp_moments : ∃ a C : ℝ, 0 < a ∧ ExpBound a C D.star ∧ ∀ t ∈ Ioo 0 D.t₁,
    ExpBound a C (D.p₁ t).meas ∧ ExpBound a C (D.p₂ t).meas ∧ ExpBound a C (D.p0 t) ∧ ExpBound a C (D.p t).meas := by
  obtain ⟨a₁, C₁, a₁0, h₁⟩ := Fast.target_moments D.block₁
  obtain ⟨a₂, C₂, a₂0, h₂⟩ := Fast.target_moments D.block₂
  have gl : IsGaussian (lineGaussian D.B) := by rw [CodePair.line_eq]; infer_instance
  obtain ⟨a₃, a₃0, h₃⟩ := IsGaussian.exists_integrable_exp_sq (lineGaussian D.B)
  set a := min a₁ (min a₂ a₃) with ha
  have a0 : 0 < a := lt_min a₁0 (lt_min a₂0 a₃0)
  have b₁ : ∀ t ∈ Ioo 0 D.t₁, ExpBound a C₁ (D.p₁ t).meas := fun t ht => ExpBound.anti ⟨(h₁ t ht).1, (h₁ t ht).2.1⟩ (min_le_left _ _)
  have b₂ : ∀ t ∈ Ioo 0 D.t₁, ExpBound a C₂ (D.p₂ t).meas := fun t ht => ExpBound.anti ⟨(h₂ t ht).1, (h₂ t ht).2.1⟩ ((min_le_right _ _).trans (min_le_left _ _))
  have b₃ : ExpBound a (∫ x, Real.exp (a₃ * ‖x‖ ^ 2) ∂lineGaussian D.B) (lineGaussian D.B) := ExpBound.anti ⟨h₃, le_rfl⟩ ((min_le_right _ _).trans (min_le_right _ _))
  set C₃ := ∫ x, Real.exp (a₃ * ‖x‖ ^ 2) ∂lineGaussian D.B
  have split : ∀ w : (Blk J e × Blk J e') × ℝ, Real.exp (a * ‖(joint w.1.1 w.1.2 w.2 : Jt J e e')‖ ^ 2) =
      Real.exp (a * ‖w.1.1‖ ^ 2) * Real.exp (a * ‖w.1.2‖ ^ 2) * Real.exp (a * ‖w.2‖ ^ 2) := fun w => by
    rw [Target.normSq_split, ← Real.exp_add, ← Real.exp_add, Real.norm_eq_abs, sq_abs, mul_add, mul_add]
    rfl
  have prod : ∀ (μ : Measure (Blk J e)) (ν : Measure (Blk J e')) (A B : ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν → ExpBound a A μ → ExpBound a B ν →
      ExpBound a (A * B * C₃) (((μ.prod ν).prod (lineGaussian D.B)).map fun w => joint w.1.1 w.1.2 w.2) := fun μ ν A B _ _ hA hB => by
    have nn : ∀ {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] (ρ : Measure V), 0 ≤ ∫ x, Real.exp (a * ‖x‖ ^ 2) ∂ρ := fun ρ => integral_nonneg fun _ => (Real.exp_pos _).le
    have m : AEStronglyMeasurable (fun x : Jt J e e' => Real.exp (a * ‖x‖ ^ 2)) (((μ.prod ν).prod (lineGaussian D.B)).map fun w => joint w.1.1 w.1.2 w.2) := by fun_prop
    refine ⟨(integrable_map_measure m measurable_joint.aemeasurable).2 ?_, ?_⟩
    · refine (Target.integrable_three (B := D.B) hA.1 hB.1 b₃.1).congr (.of_forall fun w => (split w).symm)
    · rw [integral_map measurable_joint.aemeasurable m]
      simp only [split]
      refine (Target.integral_three (B := D.B) (μ₁ := μ) (μ₂ := ν) (fun x => Real.exp (a * ‖x‖ ^ 2)) (fun x => Real.exp (a * ‖x‖ ^ 2)) fun x => Real.exp (a * ‖x‖ ^ 2)).trans_le ?_
      exact mul_le_mul (mul_le_mul hA.2 hB.2 (nn _) ((nn _).trans hA.2)) b₃.2 (nn _) (mul_nonneg ((nn _).trans hA.2) ((nn _).trans hB.2))
  have fin : ∀ (n : ℕ) (x : Fin n → Blk J e) (w : Fin n → ℝ), ExpBound a (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i))) (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
    fun n x w => ⟨integrable_finsetSum_measure.2 fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, le_rfl⟩
  have fin' : ∀ (n : ℕ) (x : Fin n → Blk J e') (w : Fin n → ℝ), ExpBound a (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i))) (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
    fun n x w => ⟨integrable_finsetSum_measure.2 fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, le_rfl⟩
  have s := prod D.S.law D.S'.law _ _ D.prob_law₁ D.prob_law₂ (fin _ D.S.x D.S.a) (fin' _ D.S'.x D.S'.a)
  rw [← D.star_eq] at s
  set Cs := (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂(∑ i, ENNReal.ofReal (D.S.a i) • Measure.dirac (D.S.x i))) * (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂(∑ i, ENNReal.ofReal (D.S'.a i) • Measure.dirac (D.S'.x i))) * C₃
  refine ⟨a, max Cs (max (max C₁ C₂) (max (C₁ * C₂ * C₃) (D.Ck' 0 * (C₁ * C₂ * C₃)))), a0, s.mono (le_max_left _ _), fun t ht => ?_⟩
  have h0 := prod _ _ _ _ (D.p₁ t : ProbabilityMeasure (Blk J e)).2 (D.p₂ t : ProbabilityMeasure (Blk J e')).2 (b₁ t ht) (b₂ t ht)
  have h0' : ExpBound a (C₁ * C₂ * C₃) (D.p0 t) := by rw [D.p0_eq ht]; exact h0
  exact ⟨(b₁ t ht).mono (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)), (b₂ t ht).mono (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
    h0'.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    (h0'.of_le ((norm_nonneg _).trans ((D.target t ht).ratio_deriv 0 0)) (D.target_le ht)).mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩

/-- the moments through a given order are bounded, uniformly in `t` -/
theorem moments_bounded (I : Finset (Ix J e e')) : ∃ M, ∀ t ∈ Ioo 0 D.t₁, ∀ α ∈ I, Integrable (monomialAt α) D.star ∧ Integrable (monomialAt α) (D.p0 t) ∧
    Integrable (monomialAt α) (D.p t).meas ∧ |rawMoment D.star α| ≤ M ∧ |rawMoment (D.p0 t) α| ≤ M ∧ |rawMoment (D.p t).meas α| ≤ M := by
  obtain ⟨a, C, a0, hs, h⟩ := D.exp_moments
  choose M hM using fun α : Ix J e e' => ExpBound.moment (C := C) a0 α
  refine ⟨∑ α ∈ I, |M α|, fun t ht α hα => ?_⟩
  have le : M α ≤ ∑ α ∈ I, |M α| := (le_abs_self _).trans (Finset.single_le_sum (f := fun α => |M α|) (fun _ _ => abs_nonneg _) hα)
  obtain ⟨-, -, h0, h1⟩ := h t ht
  exact ⟨(hM α _ hs).1, (hM α _ h0).1, (hM α _ h1).1, (hM α _ hs).2.trans le, (hM α _ h0).2.trans le, (hM α _ h1).2.trans le⟩

end Data

end SGF.SlowText
