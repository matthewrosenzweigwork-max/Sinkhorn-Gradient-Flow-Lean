module

public import SinkhornGradientFlow.Slow.PolyVars
public import SinkhornGradientFlow.Slow.Targets
import SinkhornGradientFlow.Independent.CodeMoments
import SinkhornGradientFlow.Independent.TargetJoint

/-! # Proposition C.11: the moments of the two targets, `𝓑(0) = ∇𝓑(0) = 0`, and the top order term `Q` (l. 17701–17742) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

theorem toReal_smul {w : ℝ} (h : 0 ≤ w) (m : ℝ) : (ENNReal.ofReal w).toReal • m = m * w := by
  rw [ENNReal.toReal_ofReal h, smul_eq_mul, mul_comm]

/-- a moment of the comparison target as an integral against its density -/
theorem rawMoment_p0 {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (α : Ix J e e') : rawMoment (D.p0 t) α = ∫ z, monomialAt α z *
    (D.r₁ t (blockOne z) * D.r₂ t (blockTwo z) * gaussianPDFReal 0 ⟨D.B ^ 2, sq_nonneg D.B⟩ (lastCoord z)) := by
  have m : Measurable fun z : Jt J e e' => ENNReal.ofReal (D.r₁ t (blockOne z) * D.r₂ t (blockTwo z) * gaussianPDFReal 0 ⟨D.B ^ 2, sq_nonneg D.B⟩ (lastCoord z)) := by
    have c := D.continuous_r ht
    have l₁ : Continuous (blockOne : Jt J e e' → _) := (Target.L1 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous
    have l₂ : Continuous (blockTwo : Jt J e e' → _) := (Target.L2 (σ₁ := Fin (J - 1) ⊕ Fin e) (σ₂ := Fin (J - 1) ⊕ Fin e')).continuous
    exact (((c.1.comp l₁).measurable.mul (c.2.1.comp l₂).measurable).mul ((measurable_gaussianPDFReal _ _).comp continuous_lastCoord.measurable)).ennreal_ofReal
  rw [rawMoment, p0, integral_withDensity_eq_integral_toReal_smul m (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact toReal_smul (mul_nonneg (mul_nonneg (D.block₁.pos t ht _).le (D.block₂.pos t ht _).le) (gaussianPDFReal_nonneg _ _ _)) _

theorem degree_specialIndex (a b : Fin (J - 1)) : Finsupp.degree (specialIndex e e' a b) = 49 := by
  rw [specialIndex, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single]

/-- **l. 17731–17735**: the moments of the target through order 49 -/
theorem moment_sub {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) {α : Ix J e e'} (hα : Finsupp.degree α ≤ 49) :
    rawMoment (D.p t).meas α - rawMoment (D.p0 t) α = 2 * D.dF α := by
  have T := D.target t ht
  have M := (code_moments D.pair).2.1 1 (right_mem_Icc.2 zero_le_one)
  rw [rawMoment_p0 ht]
  by_cases h : ∃ a b, α = specialIndex e e' a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [T.special a b, dF, star, M.1 a b, one_mul]
  · push Not at h
    rw [T.other α hα h, dF, star, M.2 α hα h, mul_zero]

theorem dF_low (D : Data J e e') {α : Ix J e e'} (hα : Finsupp.degree α ≤ 48) : D.dF α = 0 :=
  ((code_moments D.pair).2.1 1 (right_mem_Icc.2 zero_le_one)).2 α (hα.trans (by norm_num)) fun a b h => by
    rw [h, degree_specialIndex] at hα
    norm_num at hα

theorem moment_low {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) {α : Ix J e e'} (hα : Finsupp.degree α ≤ 48) : rawMoment (D.p t).meas α = rawMoment (D.p0 t) α := by
  have := moment_sub ht (hα.trans (by norm_num : 48 ≤ 49))
  rw [D.dF_low hα, mul_zero] at this
  exact sub_eq_zero.1 this

/-- the two points of evaluation agree on the variables of low order -/
theorem point_eq_base {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) {m : Ix J e e' → ℝ} (hm : ∀ α ∈ orders J e e' 1 48, m α = 0) {n : ℕ} (hn : n ≤ 48)
    {P : MvPolynomial (MomentVar (Bx J e e' ⊕ Unit)) ℝ} (hP : ∀ v ∈ P.vars, 1 ≤ v.order ∧ v.order ≤ n) :
    MvPolynomial.eval (D.point t m) P = MvPolynomial.eval (D.base t) P := by
  refine eval_congr_vars fun v hv => ?_
  have h := hP v hv
  rcases v with α | α
  · change rawMoment D.star α + m α = rawMoment D.star α
    rw [hm α (mem_orders.2 ⟨h.1, h.2.trans hn⟩), add_zero]
  · exact moment_low ht (h.2.trans hn)

/-- **l. 17701–17702 and 17726**: the two targets agree through degree 48; `𝓑` and its gradient vanish at zero -/
theorem breg_zero {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) :
    (∀ α : Ix J e e', Finsupp.degree α ≤ 48 → rawMoment (D.p t).meas α = rawMoment (D.p0 t) α) ∧
      D.calB t 0 = 0 ∧ ∀ α, D.calBD t α 0 = 0 := by
  have hv : ∀ n ∈ Finset.Icc 1 48, ∀ v ∈ (Mom.EnU (Bx J e e' ⊕ Unit) n).vars, 1 ≤ v.order ∧ v.order ≤ n := fun n _ => EnU_vars n
  refine ⟨fun α hα => moment_low ht hα, Finset.sum_eq_zero fun n hn => ?_, fun α => Finset.sum_eq_zero fun n hn => ?_⟩
  · rw [breg, point_eq_base (m := 0) ht (fun _ _ => rfl) (Finset.mem_Icc.1 hn).2 (hv n hn), sub_self, zero_sub]
    simp
  · rw [bregD, point_eq_base (m := 0) ht (fun _ _ => rfl) (Finset.mem_Icc.1 hn).2 fun v h => hv n hn v (mem_vars_pderiv h), sub_self, mul_zero]

/-- the points of evaluation are bounded -/
theorem point_bounded (D : Data J e e') (R : ℝ) (N : ℕ) : ∃ M ≥ 0, ∀ t ∈ Ioo 0 D.t₁, ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 N, |m α| ≤ R) →
    ∀ v : MomentVar (Bx J e e' ⊕ Unit), 1 ≤ v.order → v.order ≤ N → |D.point t m v| ≤ M ∧ |D.base t v| ≤ M := by
  obtain ⟨M, hM⟩ := D.moments_bounded (orders J e e' 1 N)
  refine ⟨|M| + |R|, by positivity, fun t ht m hm v h1 h2 => ?_⟩
  have M1 := le_abs_self M
  have R1 := le_abs_self R
  have R0 := abs_nonneg R
  rcases v with α | α
  · have mem : α ∈ orders J e e' 1 N := mem_orders.2 ⟨h1, h2⟩
    have h := hM t ht α mem
    refine ⟨(abs_add_le _ _).trans ?_, ?_⟩
    · linarith [h.2.2.2.1, hm α mem]
    · change |rawMoment D.star α| ≤ _
      linarith [h.2.2.2.1]
  · have h := hM t ht α (mem_orders.2 ⟨h1, h2⟩)
    refine ⟨?_, ?_⟩
    · change |rawMoment (D.p t).meas α| ≤ _
      linarith [h.2.2.2.2.2]
    · change |rawMoment (D.p0 t) α| ≤ _
      linarith [h.2.2.2.2.1]

/-- a polynomial in the moments is bounded on bounded sets, uniformly in `t` -/
theorem poly_bounded (D : Data J e e') (R : ℝ) (N : ℕ) {P : MvPolynomial (MomentVar (Bx J e e' ⊕ Unit)) ℝ} (hP : ∀ v ∈ P.vars, 1 ≤ v.order ∧ v.order ≤ N) :
    ∃ C ≥ 0, ∀ t ∈ Ioo 0 D.t₁, ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 N, |m α| ≤ R) →
      |MvPolynomial.eval (D.point t m) P| ≤ C ∧ |MvPolynomial.eval (D.base t) P| ≤ C := by
  obtain ⟨M, -, hM⟩ := D.point_bounded R N
  obtain ⟨C, hC⟩ := eval_bounded P M
  exact ⟨|C|, abs_nonneg _, fun t ht m hm => ⟨(hC _ fun v hv => (hM t ht m hm v (hP v hv).1 (hP v hv).2).1).trans (le_abs_self _),
    (hC _ fun v hv => (hM t ht m hm v (hP v hv).1 (hP v hv).2).2).trans (le_abs_self _)⟩⟩

/-- **l. 17727–17728**: `Q` and its derivatives are bounded on bounded sets of moments, uniformly in `t` -/
theorem top_bounded (R : ℝ) : ∃ C, ∀ t ∈ Ioo 0 D.t₁, ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 49, |m α| ≤ R) →
    |D.breg t 49 m| ≤ C ∧ ∀ α ∈ orders J e e' 1 49, |D.bregD t 49 α m| ≤ C ∧
      ∀ β ∈ orders J e e' 1 49, |D.bregH t 49 α β m| ≤ C := by
  have hv := EnU_vars (ι := Bx J e e' ⊕ Unit) 49
  obtain ⟨C₀, C₀0, h₀⟩ := D.poly_bounded R 49 hv
  choose C₁ C₁0 h₁ using fun α : Ix J e e' => D.poly_bounded R 49 (P := MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ 49)) fun v h => hv v (mem_vars_pderiv h)
  choose C₂ C₂0 h₂ using fun α β : Ix J e e' => D.poly_bounded R 49 (P := MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (Mom.EnU _ 49)))
    fun v h => hv v (mem_vars_pderiv (mem_vars_pderiv h))
  set I := orders J e e' 1 49
  have s0 : 0 ≤ ∑ α ∈ I, C₁ α * |R| := Finset.sum_nonneg fun α _ => mul_nonneg (C₁0 α) (abs_nonneg _)
  have s1 : ∀ α ∈ I, 2 * C₁ α ≤ ∑ α ∈ I, 2 * C₁ α := fun α hα => Finset.single_le_sum (f := fun α => 2 * C₁ α) (fun α _ => mul_nonneg zero_le_two (C₁0 α)) hα
  have s2 : ∀ α ∈ I, ∀ β ∈ I, C₂ α β ≤ ∑ α ∈ I, ∑ β ∈ I, C₂ α β := fun α hα β hβ =>
    (Finset.single_le_sum (f := fun β => C₂ α β) (fun β _ => C₂0 α β) hβ).trans
      (Finset.single_le_sum (f := fun α => ∑ β ∈ I, C₂ α β) (fun α _ => Finset.sum_nonneg fun β _ => C₂0 α β) hα)
  have p1 : 0 ≤ ∑ α ∈ I, 2 * C₁ α := Finset.sum_nonneg fun α _ => mul_nonneg zero_le_two (C₁0 α)
  have p2 : 0 ≤ ∑ α ∈ I, ∑ β ∈ I, C₂ α β := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => C₂0 α β
  refine ⟨2 * C₀ + ∑ α ∈ I, C₁ α * |R| + ∑ α ∈ I, 2 * C₁ α + ∑ α ∈ I, ∑ β ∈ I, C₂ α β, fun t ht m hm => ⟨?_, fun α hα => ⟨?_, fun β hβ => ?_⟩⟩⟩
  · have a := h₀ t ht m hm
    have b : |∑ α ∈ I, MvPolynomial.eval (D.base t) (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ 49)) * m α| ≤ ∑ α ∈ I, C₁ α * |R| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
      rw [abs_mul]
      exact mul_le_mul (h₁ α t ht m hm).2 ((hm α hα).trans (le_abs_self _)) (abs_nonneg _) (C₁0 α)
    have c := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a.1 a.2)) b)
    refine c.trans ?_
    linarith
  · have a := h₁ α t ht m hm
    refine ((abs_sub _ _).trans (add_le_add a.1 a.2)).trans ?_
    linarith [s1 α hα]
  · refine (h₂ α β t ht m hm).1.trans ?_
    linarith [s2 α hα β hβ]

/-- **l. 17729–17742, (ng:eq:qtop)** -/
theorem q_top {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) {m : Ix J e e' → ℝ} (hm : ∀ α ∈ orders J e e' 1 48, m α = 0) :
    ∀ α ∈ orders J e e' 49 49, D.bregD t 49 α m = (m α - 2 * D.dF α) / fact α ∧
      rawMoment (D.p t).meas α - rawMoment (D.p0 t) α = 2 * D.dF α := by
  intro α hα
  have d49 : Finsupp.degree α = 49 := le_antisymm (mem_orders.1 hα).2 (mem_orders.1 hα).1
  have hF := moment_sub ht d49.le
  refine ⟨?_, hF⟩
  obtain ⟨G, hG, e⟩ := pderiv_EnU_top (n := 49) (by norm_num) d49
  rw [bregD, e, map_add, map_add, point_eq_base ht hm le_rfl hG, map_mul, map_mul, map_sub, map_sub]
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_C]
  change (rawMoment D.star α + m α - rawMoment (D.p t).meas α) * _ + _ - ((rawMoment D.star α - rawMoment (D.p0 t) α) * _ + _) = _
  rw [fact, div_eq_mul_inv]
  linear_combination (-(α.prod fun _ k => (k ! : ℝ))⁻¹) * hF

end Data

end SGF.SlowText
