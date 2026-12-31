module
public import SinkhornGradientFlow.Flow.Lipschitz
public import SinkhornGradientFlow.Flow.Realize

/-! # Lemma 3.3: change of target and the assembled statement

(ng:eq:transfer-rough) of the manuscript (line 2878, proof lines 2948–2970) and Lemma `lip` (lines 2869–2881). -/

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
  {ε : Coeff} {m : ℝ}

/-- Cauchy–Schwarz under a coupling of the labels -/
theorem abs_integral_inner_coupling_le {γ : Measure (Ω₁ × Ω₂)} (h : IsCoupling γ l₁ l₂) (H : Lp V 2 l₁)
    (W : Lp V 2 l₂) : |∫ z, ⟪H z.1, W z.2⟫ ∂γ| ≤ ‖H‖ * ‖W‖ := by
  have h1 := abs_real_inner_le_norm (Lp.compMeasurePreserving Prod.fst h.measurePreserving_fst H)
    (Lp.compMeasurePreserving Prod.snd h.measurePreserving_snd W)
  rw [Lp.norm_compMeasurePreserving, Lp.norm_compMeasurePreserving, L2.inner_def] at h1
  convert h1 using 2
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving H h.measurePreserving_fst,
    Lp.coeFn_compMeasurePreserving W h.measurePreserving_snd] with z w1 w2
  rw [w1, w2]
  rfl

theorem eLpNorm_eq_ofReal_norm (F : Lp V 2 P) : eLpNorm F 2 P = ENNReal.ofReal ‖F‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- (ng:eq:transfer-rough): dependence of the cross mean on the target -/
theorem eLpNorm_condMean_target_sub_le (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p) (p' : PTwo V)
    (X : Lp V 2 P) :
    eLpNorm (fun w => condMean ε (lawOf X) p' (X w) - condMean ε (lawOf X) p (X w)) 2 P ≤
      ENNReal.ofReal (dist p p' + √(4 * ‖X‖ * dist p p' / (m * ε.1))) := by
  have hε := ε.2
  obtain ⟨π, hP, Y, Y', -, -, -, hYp, hYp', hd⟩ := exists_isCoupling_norm_eq_dist p p'
  set r := dist p p'
  have hr : 0 ≤ r := dist_nonneg
  obtain ⟨f, g, h⟩ := exists_isDualPair ε (lawOf X) p
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε (lawOf X) p'
  have hX := measurePreserving_lawOf X
  have hY : MeasurePreserving Y π p.meas := hYp ▸ measurePreserving_lawOf Y
  have hY' : MeasurePreserving Y' π p'.meas := hYp' ▸ measurePreserving_lawOf Y'
  have hs := h.measurable_label hX.measurable hY.measurable
  have hs' := h'.measurable_label hX.measurable hY'.measurable
  have hc := h.isCoupling_label hX hY
  have hc' := h'.isCoupling_label hX hY'
  -- the difference of the exponents is the scaled dot product with `Y - Y'`
  have inn {γ : Measure (Ω × (V × V))} (hγ : IsCoupling γ P π) :
      Integrable (fun z : Ω × (V × V) => ⟪X z.1, Y z.2⟫ / ε.1 - ⟪X z.1, Y' z.2⟫ / ε.1) γ ∧
      ∫ z, (⟪X z.1, Y z.2⟫ / ε.1 - ⟪X z.1, Y' z.2⟫ / ε.1) ∂γ = (∫ z, ⟪X z.1, (Y - Y' : Lp V 2 π) z.2⟫ ∂γ) / ε.1 := by
    have w1 : Integrable (fun z : Ω × (V × V) => ⟪X z.1, Y z.2⟫) γ :=
      integrable_inner_of_memLp_two ((Lp.memLp X).comp_measurePreserving hγ.measurePreserving_fst)
        ((Lp.memLp Y).comp_measurePreserving hγ.measurePreserving_snd)
    have w2 : Integrable (fun z : Ω × (V × V) => ⟪X z.1, Y' z.2⟫) γ :=
      integrable_inner_of_memLp_two ((Lp.memLp X).comp_measurePreserving hγ.measurePreserving_fst)
        ((Lp.memLp Y').comp_measurePreserving hγ.measurePreserving_snd)
    refine ⟨(w1.div_const _).sub (w2.div_const _), ?_⟩
    rw [← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hγ.measurePreserving_snd.quasiMeasurePreserving.ae (Lp.coeFn_sub Y Y')] with z hz
    rw [hz, Pi.sub_apply, inner_sub_right, sub_div]
  obtain ⟨j1, j2, j3⟩ := h.label_transfer h' hX hY hX hY' (fun z => rfl) (inn hc).1 (inn hc').1
  have b := h.half_mul_integral_norm_rowMean_sub_sq_le hp hm hX hY hs' hc'
    (j2.neg.congr (ae_of_all _ fun z => by simp))
  have b0 := integral_sub_nonneg_of_isCoupling hs hc hs' hc' j1
  have d2 : ∫ z, (labelExp ε f' g' X Y' z - labelExp ε f g X Y z) ∂(expPlan P π (labelExp ε f' g' X Y')) =
      -∫ z, (labelExp ε f g X Y z - labelExp ε f' g' X Y' z) ∂(expPlan P π (labelExp ε f' g' X Y')) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by simp)
  rw [(inn hc).2, (inn hc').2] at j3
  have c1 := abs_integral_inner_coupling_le hc X (Y - Y')
  have c2 := abs_integral_inner_coupling_le hc' X (Y - Y')
  rw [hd] at c1 c2
  have key : m / 2 * ∫ u, ‖rowMean π (labelExp ε f' g' X Y') Y u - condMean ε (lawOf X) p (X u)‖ ^ 2 ∂P ≤
      2 * ‖X‖ * r / ε.1 := by
    have e : 2 * ‖X‖ * r / ε.1 = ‖X‖ * r / ε.1 + ‖X‖ * r / ε.1 := by ring
    have c3 := div_le_div_of_nonneg_right ((le_abs_self _).trans c1) hε.le
    have c4 := div_le_div_of_nonneg_right ((neg_le_abs _).trans c2) hε.le
    rw [neg_div] at c4
    linarith
  -- the two parts of the difference of the conditional means
  have hYm := hY.measurable
  have hYm' := hY'.measurable
  have mR : MemLp (rowMean π (labelExp ε f' g' X Y') Y) 2 P := memLp_rowMean hs' hc' hYm (Lp.memLp Y)
  have mB : MemLp (fun u => condMean ε (lawOf X) p (X u)) 2 P := memLp_condMean_comp ε p X
  have n1 : eLpNorm (fun u => rowMean π (labelExp ε f' g' X Y') Y u - condMean ε (lawOf X) p (X u)) 2 P ≤
      ENNReal.ofReal √(4 * ‖X‖ * r / (m * ε.1)) := by
    have hL : MemLp (fun u => rowMean π (labelExp ε f' g' X Y') Y u - condMean ε (lawOf X) p (X u)) 2 P := mR.sub mB
    have h1 : ‖hL.toLp _‖ ^ 2 ≤ 4 * ‖X‖ * r / (m * ε.1) := by
      rw [norm_sq_eq_integral]
      have : ∫ w, ‖hL.toLp _ w‖ ^ 2 ∂P =
          ∫ u, ‖rowMean π (labelExp ε f' g' X Y') Y u - condMean ε (lawOf X) p (X u)‖ ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hL.coeFn_toLp] with w hw
        rw [hw]
      rw [this, le_div_iff₀ (mul_pos hm hε)]
      rw [le_div_iff₀ hε] at key
      nlinarith
    rw [← eLpNorm_congr_ae hL.coeFn_toLp, eLpNorm_eq_ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le h1)
  have n2 : eLpNorm (rowMean π (labelExp ε f' g' X Y') (Y' - Y : Lp V 2 π)) 2 P ≤ ENNReal.ofReal r := by
    refine (eLpNorm_rowMean_le hs' hc' (Lp.stronglyMeasurable _).measurable).trans ?_
    rw [eLpNorm_eq_ofReal_norm, norm_sub_rev, hd]
  have split : (fun w => condMean ε (lawOf X) p' (X w) - condMean ε (lawOf X) p (X w)) =ᵐ[P]
      rowMean π (labelExp ε f' g' X Y') (Y' - Y : Lp V 2 π) +
        fun u => rowMean π (labelExp ε f' g' X Y') Y u - condMean ε (lawOf X) p (X u) := by
    filter_upwards [h'.rowMean_label hX hY', ae_integrable_row hs' hc' hYm ((Lp.memLp Y).integrable (by norm_num)),
      ae_integrable_row hs' hc' hYm' ((Lp.memLp Y').integrable (by norm_num))] with u w1 w2 w3
    have : rowMean π (labelExp ε f' g' X Y') (Y' - Y : Lp V 2 π) u =
        rowMean π (labelExp ε f' g' X Y') Y' u - rowMean π (labelExp ε f' g' X Y') Y u := by
      rw [rowMean, rowMean, rowMean, ← integral_sub w3 w2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Y' Y] with v hv
      rw [hv, Pi.sub_apply, smul_sub]
    rw [Pi.add_apply, this, w1]
    abel
  rw [eLpNorm_congr_ae split, ENNReal.ofReal_add hr (Real.sqrt_nonneg _)]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add n2 n1)

theorem cross_lipschitz_self_monotone (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V}
    (hp : IsStronglyLogConcave m p) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Z : Lp V 2 P) :
    eLpNorm (fun w => condMean ε (lawOf X) p (X w) - condMean ε (lawOf Z) p (Z w)) 2 P ≤
      ENNReal.ofReal ((m * ε.1)⁻¹ * ‖X - Z‖) ∧
    0 ≤ ∫ w, ⟪X w - Z w, condMean ε (lawOf X) (lawOf X) (X w) -
      condMean ε (lawOf Z) (lawOf Z) (Z w)⟫ ∂P ∧
    ∀ p' : PTwo V, eLpNorm (fun w => velocity ε (lawOf X) p' (X w) - velocity ε (lawOf X) p (X w)) 2 P ≤
      ENNReal.ofReal (dist p p' + √(4 * ‖X‖ * dist p p' / (m * ε.1))) := by
  refine ⟨?_, ?_, fun p' => ?_⟩
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (norm_condMeanLp_sub_le hm hp X Z))
    rw [← eLpNorm_eq_ofReal_norm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_condMeanLp ε p X, coeFn_condMeanLp ε p Z,
      Lp.coeFn_sub (condMeanLp ε p X) (condMeanLp ε p Z)] with w w1 w2 w3
    rw [w3, Pi.sub_apply, w1, w2]
  · refine (inner_sub_selfMean_sub_nonneg ε X Z).trans_eq ?_
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_condMeanLp ε (lawOf X) X, coeFn_condMeanLp ε (lawOf Z) Z, Lp.coeFn_sub X Z,
      Lp.coeFn_sub (condMeanLp ε (lawOf X) X) (condMeanLp ε (lawOf Z) Z)] with w w1 w2 w3 w4
    rw [w3, w4, Pi.sub_apply, Pi.sub_apply, w1, w2]
  · simp only [velocity, sub_sub_sub_cancel_right]
    exact eLpNorm_condMean_target_sub_le hm hp p' X

end SGF
