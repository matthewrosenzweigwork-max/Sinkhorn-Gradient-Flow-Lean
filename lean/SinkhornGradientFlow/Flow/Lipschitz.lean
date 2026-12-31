module
public import SinkhornGradientFlow.Flow.MeanEntropy
public import SinkhornGradientFlow.Flow.Support

/-! # Lemma 3.3: the cross mean is Lipschitz, the self mean is monotone, change of target

Lemma `lip` of the manuscript (line 2869, proof lines 2883–3002). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Coeff} {p : PTwo V} {m : ℝ}

/-- (crosslip) before applying the Cauchy–Schwarz inequality -/
theorem mul_norm_condMeanLp_sub_sq_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (X Z : Lp V 2 P) :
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
  have b1 := h'.half_mul_integral_norm_rowMean_sub_sq_le hp hm hZ hY hs hc j1
  have b2 := h.half_mul_integral_norm_rowMean_sub_sq_le hp hm hX hY hs' hc' (j2.neg.congr (ae_of_all _ fun z => by simp))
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
theorem norm_condMeanLp_sub_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (X Z : Lp V 2 P) :
    ‖condMeanLp ε p X - condMeanLp ε p Z‖ ≤ (m * ε.1)⁻¹ * ‖X - Z‖ := by
  have hmε : 0 < m * ε.1 := mul_pos hm ε.2
  have h1 := mul_norm_condMeanLp_sub_sq_le (ε := ε) hm hp X Z
  have h2 := real_inner_le_norm (X - Z) (condMeanLp ε p X - condMeanLp ε p Z)
  rcases (norm_nonneg (condMeanLp ε p X - condMeanLp ε p Z)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hmε]
    nlinarith

end SGF
