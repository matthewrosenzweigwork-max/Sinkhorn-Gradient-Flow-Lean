module
public import SinkhornGradientFlow.Flow.SelfPositive
public import SinkhornGradientFlow.Plans.Payoff

/-! # Supporting inequalities for the payoff on the space of labels

Testing the problem at new positions with the optimal plan of the old ones. This gives the supporting inequality for
`A(q_X,ν)` for every target of finite second moment (manuscript line 3000), the one for `A(q_X,q_X)/2`, called
(supportself) (line 2986), and the monotonicity (selfmono) of the self mean. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω}
  {l₁ : Measure Ω₁} {l₂ : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
  {ε : Coeff} {q ν q' ν' : PTwo V} {f g : V → ℝ}

theorem inner_eq_integral (F G : Lp V 2 P) : ⟪F, G⟫ = ∫ w, ⟪F w, G w⟫ ∂P := L2.inner_def F G

theorem norm_sq_eq_integral (F : Lp V 2 P) : ‖F‖ ^ 2 = ∫ w, ‖F w‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  simp only [real_inner_self_eq_norm_sq]

/-- `⟨H, B_{q_X,ν}(X)⟩` is an integral under the lifted plan with the position itself as second label -/
theorem inner_condMeanLp_eq (X H : Lp V 2 P) (h : IsDualPair ε (lawOf X) ν f g) :
    Integrable (fun z : Ω × V => ⟪H z.1, z.2⟫) (expPlan P ν.meas (labelExp ε f g X id)) ∧
      ∫ z, ⟪H z.1, z.2⟫ ∂(expPlan P ν.meas (labelExp ε f g X id)) = ⟪H, condMeanLp ε ν X⟫ := by
  obtain ⟨h1, h2⟩ := h.integral_inner_label (measurePreserving_lawOf X) (MeasurePreserving.id ν.meas) (Lp.memLp H)
  refine ⟨h1, h2.trans ?_⟩
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_condMeanLp ε ν X] with w hw
  rw [hw]

/-- **the supporting inequality**: the plan of the positions `X, Y` tests the problem at `X', Y'` -/
theorem IsDualPair.integral_inner_sub_le_payoff_sub (h : IsDualPair ε q ν f g) {X X' : Ω₁ → V} {Y Y' : Ω₂ → V}
    (hX : MeasurePreserving X l₁ q.meas) (hY : MeasurePreserving Y l₂ ν.meas)
    (hX' : MeasurePreserving X' l₁ q'.meas) (hY' : MeasurePreserving Y' l₂ ν'.meas) :
    ∫ z, (⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) ≤
      payoff ε q' ν' - payoff ε q ν := by
  have hε := ε.2
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε q' ν'
  have hc := h.isCoupling_label hX hY
  have hc' := h'.isCoupling_label hX' hY'
  have i1 : Integrable (fun z : Ω₁ × Ω₂ => ⟪X z.1, Y z.2⟫) (expPlan l₁ l₂ (labelExp ε f g X Y)) :=
    integrable_inner_of_memLp_two ((q.memLp_id.comp_measurePreserving hX).comp_measurePreserving hc.measurePreserving_fst)
      ((ν.memLp_id.comp_measurePreserving hY).comp_measurePreserving hc.measurePreserving_snd)
  have i2 : Integrable (fun z : Ω₁ × Ω₂ => ⟪X' z.1, Y' z.2⟫) (expPlan l₁ l₂ (labelExp ε f g X Y)) :=
    integrable_inner_of_memLp_two ((q'.memLp_id.comp_measurePreserving hX').comp_measurePreserving hc.measurePreserving_fst)
      ((ν'.memLp_id.comp_measurePreserving hY').comp_measurePreserving hc.measurePreserving_snd)
  have a1 := hX.integrable_comp_of_integrable h.integrable.1
  have a2 := hX'.integrable_comp_of_integrable h'.integrable.1
  have b1 := hY.integrable_comp_of_integrable h.integrable.2
  have b2 := hY'.integrable_comp_of_integrable h'.integrable.2
  have hsplit (z : Ω₁ × Ω₂) : labelExp ε f g X Y z - labelExp ε f' g' X' Y' z =
      (-(⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) + ((f' ∘ X') z.1 - (f ∘ X) z.1) + ((g' ∘ Y') z.2 - (g ∘ Y) z.2)) / ε.1 := by
    simp only [labelExp, Function.comp_apply]; ring
  have i3 : Integrable (fun z : Ω₁ × Ω₂ => -(⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫))
      (expPlan l₁ l₂ (labelExp ε f g X Y)) := (i2.sub i1).neg
  have i4 : Integrable (fun z : Ω₁ × Ω₂ => (f' ∘ X') z.1 - (f ∘ X) z.1) (expPlan l₁ l₂ (labelExp ε f g X Y)) :=
    hc.integrable_comp_fst (a2.sub a1)
  have i5 : Integrable (fun z : Ω₁ × Ω₂ => (g' ∘ Y') z.2 - (g ∘ Y) z.2) (expPlan l₁ l₂ (labelExp ε f g X Y)) :=
    hc.integrable_comp_snd (b2.sub b1)
  have i34 : Integrable (fun z : Ω₁ × Ω₂ => -(⟪X' z.1, Y' z.2⟫ - ⟪X z.1, Y z.2⟫) + ((f' ∘ X') z.1 - (f ∘ X) z.1))
      (expPlan l₁ l₂ (labelExp ε f g X Y)) := i3.add i4
  have key := integral_sub_nonneg_of_isCoupling (h.measurable_label hX.measurable hY.measurable) hc
    (h'.measurable_label hX'.measurable hY'.measurable) hc'
    (((i34.add i5).div_const ε.1).congr (ae_of_all _ fun z => (hsplit z).symm))
  simp only [hsplit] at key
  rw [integral_div, le_div_iff₀ hε, zero_mul, integral_add i34 i5, integral_add i3 i4, integral_neg] at key
  have e4 : ∫ z, ((f' ∘ X') z.1 - (f ∘ X) z.1) ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) =
      ∫ x, f' x ∂q'.meas - ∫ x, f x ∂q.meas := by
    rw [hc.integral_comp_fst (f := fun u => (f' ∘ X') u - (f ∘ X) u) (a2.sub a1).aestronglyMeasurable,
      integral_sub a2 a1, ← hX'.map_eq, ← hX.map_eq,
      integral_map hX'.measurable.aemeasurable h'.measurable_left.aestronglyMeasurable,
      integral_map hX.measurable.aemeasurable h.measurable_left.aestronglyMeasurable]
    rfl
  have e5 : ∫ z, ((g' ∘ Y') z.2 - (g ∘ Y) z.2) ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) =
      ∫ x, g' x ∂ν'.meas - ∫ x, g x ∂ν.meas := by
    rw [hc.integral_comp_snd (f := fun u => (g' ∘ Y') u - (g ∘ Y) u) (b2.sub b1).aestronglyMeasurable,
      integral_sub b2 b1, ← hY'.map_eq, ← hY.map_eq,
      integral_map hY'.measurable.aemeasurable h'.measurable_right.aestronglyMeasurable,
      integral_map hY.measurable.aemeasurable h.measurable_right.aestronglyMeasurable]
    rfl
  rw [e4, e5] at key
  rw [(payoff_spec ε q' ν').1 f' g' h', (payoff_spec ε q ν).1 f g h]
  linarith

/-- the supporting inequality for the cross payoff, for every target of finite second moment -/
theorem inner_condMeanLp_le_payoff_sub (ε : Coeff) (ν : PTwo V) (X Z : Lp V 2 P) :
    ⟪Z - X, condMeanLp ε ν X⟫ ≤ payoff ε (lawOf Z) ν - payoff ε (lawOf X) ν := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε (lawOf X) ν
  have hX := measurePreserving_lawOf X
  have hY : MeasurePreserving (id : V → V) ν.meas ν.meas := MeasurePreserving.id _
  refine le_trans (le_of_eq ?_)
    (h.integral_inner_sub_le_payoff_sub hX hY (measurePreserving_lawOf Z) hY)
  rw [← (inner_condMeanLp_eq X (Z - X) h).2]
  refine integral_congr_ae ?_
  filter_upwards [(h.isCoupling_label hX hY).measurePreserving_fst.quasiMeasurePreserving.ae (Lp.coeFn_sub Z X)]
    with z hz
  rw [hz, Pi.sub_apply, inner_sub_left]
  rfl

/-- the symmetric self plan is invariant under exchange of the labels -/
theorem integral_expPlan_swap {f : V → ℝ} {X : Ω → V} (hf : Measurable f) (hX : Measurable X) (F : Ω × Ω → ℝ) :
    ∫ z, F z.swap ∂(expPlan P P (labelExp ε f f X X)) = ∫ z, F z ∂(expPlan P P (labelExp ε f f X X)) := by
  have hs := measurable_labelExp ε hf hf hX hX
  rw [integral_expPlan hs, integral_expPlan hs,
    ← integral_prod_swap (μ := P) (ν := P) (f := fun z => Real.exp (labelExp ε f f X X z) * F z)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [labelExp, Prod.fst_swap, Prod.snd_swap]
  rw [real_inner_comm]
  congr 3
  ring

/-- (supportself): the supporting inequality for half the self payoff -/
theorem inner_selfMean_le_payoff_sub (ε : Coeff) (X Z : Lp V 2 P) :
    ⟪Z - X, condMeanLp ε (lawOf X) X⟫ ≤
      payoff ε (lawOf Z) (lawOf Z) / 2 - payoff ε (lawOf X) (lawOf X) / 2 := by
  obtain ⟨f, h⟩ := exists_isDualPair_self ε (lawOf X)
  have hX := measurePreserving_lawOf X
  have hZ := measurePreserving_lawOf Z
  have hc := h.isCoupling_label hX hX
  have hH := Lp.memLp (Z - X)
  have hHm : Measurable (Z - X : Lp V 2 P) := (Lp.stronglyMeasurable _).measurable
  have h1 := h.integral_inner_sub_le_payoff_sub hX hX hZ hZ
  have h2 := h.integral_inner_self_nonneg hX hHm hH
  obtain ⟨i1, e1⟩ := h.integral_inner_label hX hX hH
  have i2 : Integrable (fun z : Ω × Ω => ⟪X z.1, (Z - X : Lp V 2 P) z.2⟫) (expPlan P P (labelExp ε f f X X)) :=
    integrable_inner_of_memLp_two ((Lp.memLp X).comp_measurePreserving hc.measurePreserving_fst)
      (hH.comp_measurePreserving hc.measurePreserving_snd)
  have i3 : Integrable (fun z : Ω × Ω => ⟪(Z - X : Lp V 2 P) z.1, (Z - X : Lp V 2 P) z.2⟫)
      (expPlan P P (labelExp ε f f X X)) :=
    integrable_inner_of_memLp_two (hH.comp_measurePreserving hc.measurePreserving_fst)
      (hH.comp_measurePreserving hc.measurePreserving_snd)
  have e2 : ∫ z, ⟪X z.1, (Z - X : Lp V 2 P) z.2⟫ ∂(expPlan P P (labelExp ε f f X X)) =
      ∫ z, ⟪(Z - X : Lp V 2 P) z.1, X z.2⟫ ∂(expPlan P P (labelExp ε f f X X)) := by
    rw [← integral_expPlan_swap h.measurable_left hX.measurable]
    exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
  have e3 : ∫ u, ⟪(Z - X : Lp V 2 P) u, condMean ε (lawOf X) (lawOf X) (X u)⟫ ∂P =
      ⟪Z - X, condMeanLp ε (lawOf X) X⟫ := by
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_condMeanLp ε (lawOf X) X] with w hw
    rw [hw]
  have e4 : ∫ z, (⟪Z z.1, Z z.2⟫ - ⟪X z.1, X z.2⟫) ∂(expPlan P P (labelExp ε f f X X)) =
      2 * ⟪Z - X, condMeanLp ε (lawOf X) X⟫ +
        ∫ z, ⟪(Z - X : Lp V 2 P) z.1, (Z - X : Lp V 2 P) z.2⟫ ∂(expPlan P P (labelExp ε f f X X)) := by
    have : ∫ z, (⟪Z z.1, Z z.2⟫ - ⟪X z.1, X z.2⟫) ∂(expPlan P P (labelExp ε f f X X)) =
        ∫ z, (⟪(Z - X : Lp V 2 P) z.1, X z.2⟫ + ⟪X z.1, (Z - X : Lp V 2 P) z.2⟫ +
          ⟪(Z - X : Lp V 2 P) z.1, (Z - X : Lp V 2 P) z.2⟫) ∂(expPlan P P (labelExp ε f f X X)) := by
      refine integral_congr_ae ?_
      filter_upwards [hc.measurePreserving_fst.quasiMeasurePreserving.ae (Lp.coeFn_sub Z X),
        hc.measurePreserving_snd.quasiMeasurePreserving.ae (Lp.coeFn_sub Z X)] with z w1 w2
      rw [w1, w2, Pi.sub_apply, Pi.sub_apply]
      simp only [inner_sub_left, inner_sub_right]
      ring
    have i12 : Integrable (fun z : Ω × Ω => ⟪(Z - X : Lp V 2 P) z.1, X z.2⟫ + ⟪X z.1, (Z - X : Lp V 2 P) z.2⟫)
      (expPlan P P (labelExp ε f f X X)) := i1.add i2
    rw [this, integral_add i12 i3, integral_add i1 i2, e2, e1, e3]
    ring
  rw [e4] at h1
  linarith

/-- (selfmono): the self mean is monotone on the space of labels -/
theorem inner_sub_selfMean_sub_nonneg (ε : Coeff) (X Z : Lp V 2 P) :
    0 ≤ ⟪X - Z, condMeanLp ε (lawOf X) X - condMeanLp ε (lawOf Z) Z⟫ := by
  have h1 := inner_selfMean_le_payoff_sub ε X Z
  have h2 := inner_selfMean_le_payoff_sub ε Z X
  have h3 : ⟪Z - X, condMeanLp ε (lawOf X) X⟫ = -⟪X - Z, condMeanLp ε (lawOf X) X⟫ := by
    rw [← inner_neg_left, neg_sub]
  rw [inner_sub_right]
  linarith

end SGF
