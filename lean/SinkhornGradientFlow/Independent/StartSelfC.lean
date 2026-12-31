module

public import SinkhornGradientFlow.Independent.StartSelfB
public import SinkhornGradientFlow.Independent.StartPlanC
public import SinkhornGradientFlow.Independent.StartPerturbB
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Plans.DualPair

/-! # Proof of Lemma C.10: the first row and the conditional means (lines 17141 to 17145) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- the first row of two couplings against a bounded velocity, ll. 17141–17145 -/
lemma first_row {ι : Type} [Fintype ι] {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v) {δ : ℝ}
    (bv : ∀ u, ‖v u‖ ≤ δ) {a : ℝ × ℝ → ℝ} (a0 : ∀ z, 0 < a z) (ma : Measurable a) {d : ℝ} (d1 : d ^ 2 < 1)
    (c1 : IsCoupling (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (a z))
      (gaussianReal 0 1) (gaussianReal 0 1))
    (iD : Integrable (fun z => (a z - gk d z.1 z.2) * (Real.log (a z) - Real.log (gk d z.1 z.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    ∫ u, ‖∫ z, a (u, z) • v z ∂gaussianReal 0 1 - mehler d v u‖ ^ 2 ∂gaussianReal 0 1
      ≤ δ ^ 2 * ∫ z, (a z - gk d z.1 z.2) * (Real.log (a z) - Real.log (gk d z.1 z.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have rowa : ∀ᵐ u ∂gaussianReal 0 1, ∫⁻ z, ENNReal.ofReal (a (u, z)) ∂gaussianReal 0 1 = 1 :=
    ae_lintegral_row_eq_one ma.ennreal_ofReal c1
  set D1 : ℝ → ℝ := fun u => ∫ z, (a (u, z) - gk d u z) * (Real.log (a (u, z)) - Real.log (gk d u z))
    ∂gaussianReal 0 1 with hD1
  have iD1 : Integrable D1 (gaussianReal 0 1) := iD.integral_prod_left
  have row : ∀ᵐ u ∂gaussianReal 0 1,
      ‖∫ z, a (u, z) • v z ∂gaussianReal 0 1 - mehler d v u‖ ^ 2 ≤ δ ^ 2 * D1 u := by
    filter_upwards [rowa, iD.prod_right_ae] with u hu hDu
    have m : Measurable fun z => a (u, z) := ma.comp measurable_prodMk_left
    have iau : Integrable (fun z => a (u, z)) (gaussianReal 0 1) :=
      (lintegral_ofReal_ne_top_iff_integrable m.aestronglyMeasurable (.of_forall fun _ => (a0 _).le)).1
        (by rw [hu]; exact ENNReal.one_ne_top)
    have au1 : ∫ z, a (u, z) ∂gaussianReal 0 1 = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (a0 _).le) m.aestronglyMeasurable, hu,
        ENNReal.toReal_one]
    have mbu : Measurable fun z => gk d u z := (continuous_gk d u).measurable
    have ibu : Integrable (fun z => gk d u z) (gaussianReal 0 1) := integrable_gk d1 u
    have bu1 : ∫ z, gk d u z ∂gaussianReal 0 1 = 1 := integral_gk d1 u
    have iav : Integrable (fun z => a (u, z) • v z) (gaussianReal 0 1) := by
      refine (iau.mul_const δ).mono' ((m.smul mv).aestronglyMeasurable) (.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (a0 _).le]
      exact mul_le_mul_of_nonneg_left (bv _) (a0 _).le
    have ibv : Integrable (fun z => gk d u z • v z) (gaussianReal 0 1) := by
      refine (ibu.mul_const δ).mono' ((mbu.smul mv).aestronglyMeasurable) (.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (gk_pos d1 _ _).le]
      exact mul_le_mul_of_nonneg_left (bv _) (gk_pos d1 _ _).le
    have e2 : mehler d v u = ∫ z, gk d u z • v z ∂gaussianReal 0 1 := by
      rw [mehler_eq_integral d1, ← integral_gk_smul d1]
    have jab : Integrable (fun z => |a (u, z) - gk d u z|) (gaussianReal 0 1) := (iau.sub ibu).abs
    have le : ‖∫ z, a (u, z) • v z ∂gaussianReal 0 1 - mehler d v u‖
        ≤ δ * ∫ z, |a (u, z) - gk d u z| ∂gaussianReal 0 1 := by
      rw [e2, ← integral_sub iav ibv, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (jab.const_mul δ) (.of_forall fun z => ?_)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (bv _) (abs_nonneg _)
    have sq := sq_integral_abs_sub_le (μ := gaussianReal 0 1) (a := fun z => a (u, z))
      (b := fun z => gk d u z) (fun _ => a0 _) (fun _ => gk_pos d1 _ _) iau ibu au1 bu1 hDu
    refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left sq (sq_nonneg _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (iD1.const_mul (δ ^ 2)) row).trans_eq ?_
  rw [integral_const_mul, integral_prod _ iD]

/-- the conditional means of the self plan on the space of labels -/
lemma self_cm {ι : Type} [Fintype ι] {ε : Coeff} {q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    {f g : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (h : IsDualPair ε q q f g) {v : ℝ → EuclideanSpace ℝ ι} {w : ℝ}
    (mv : Measurable v) (hq : q.meas = (gaussianReal 0 1).map (pathAt v w)) {a : ℝ × ℝ → ℝ}
    (ha : a = fun z => Real.exp (labelExp ε f g (pathAt v w) (pathAt v w) z)) :
    ∀ᵐ u ∂gaussianReal 0 1,
      firstPart (condMean ε q q (pathAt v w u)) = ∫ z, a (u, z) • v z ∂gaussianReal 0 1 ∧
      lastPart (condMean ε q q (pathAt v w u)) = w * ∫ z, a (u, z) * z ∂gaussianReal 0 1 := by
  have key : ∀ X : ℝ → EuclideanSpace ℝ (ι ⊕ Unit), Measurable X → MeasurePreserving X (gaussianReal 0 1) q.meas →
      a = (fun z => Real.exp (labelExp ε f g X X z)) → (∀ z, firstPart (X z) = v z) → (∀ z, lastPart (X z) = w * z) →
      ∀ᵐ u ∂gaussianReal 0 1, firstPart (condMean ε q q (X u)) = ∫ z, a (u, z) • v z ∂gaussianReal 0 1 ∧
        lastPart (condMean ε q q (X u)) = w * ∫ z, a (u, z) * z ∂gaussianReal 0 1 := by
    intro X mX pX ha P1 P2
    have ma : Measurable a := by
      rw [ha]
      exact (h.measurable_label mX mX).exp
    have a0 : ∀ z, 0 < a z := fun z => by rw [ha]; exact Real.exp_pos _
    have c1 : IsCoupling (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (a z))
        (gaussianReal 0 1) (gaussianReal 0 1) := by
      rw [ha]
      exact h.isCoupling_label pX pX
    have Xi : Integrable (fun z => ‖X z‖) (gaussianReal 0 1) :=
      ((q.memLp_id.comp_measurePreserving pX).integrable one_le_two).norm
    have j1 : Integrable (fun z : ℝ × ℝ => ‖X z.2‖)
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (a z)) :=
      c1.integrable_comp_snd Xi
    have rowX : ∀ᵐ u ∂gaussianReal 0 1, Integrable (fun z => a (u, z) • X z) (gaussianReal 0 1) := by
      have j : Integrable (fun z : ℝ × ℝ => a z * ‖X z.2‖) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        (integrable_withDensity_ofReal_iff (f := fun z : ℝ × ℝ => ‖X z.2‖) ma (fun z => (a0 z).le)).1 j1
      filter_upwards [Integrable.prod_right_ae j] with u hu
      refine hu.mono' (((ma.comp measurable_prodMk_left).smul mX).aestronglyMeasurable) (.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (a0 _).le]
    filter_upwards [rowX, h.rowMean_label pX pX] with u hX1 hc
    have e : condMean ε q q (X u) = ∫ z, a (u, z) • X z ∂gaussianReal 0 1 := by
      rw [← hc, ha]
      rfl
    have l1 : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit), lpL (ι := ι) 1 z = lastPart z := fun z => by
      change (1 : ℝ)⁻¹ * lastPart z = _
      rw [inv_one, one_mul]
    constructor
    · rw [e]
      change (fpL (ι := ι)) (∫ z, a (u, z) • X z ∂gaussianReal 0 1) = _
      rw [← ContinuousLinearMap.integral_comp_comm (fpL (ι := ι)) hX1]
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [map_smul, fpL_apply, P1]
    · rw [e, ← l1, ← ContinuousLinearMap.integral_comp_comm (lpL (ι := ι) 1) hX1, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [map_smul, l1, P2, smul_eq_mul]
      ring
  have mX : Measurable (pathAt v w) := measurable_pathAt mv w
  exact key (pathAt v w) mX ⟨mX, hq.symm⟩ ha (fun z => firstPart_withLast _ _) (fun z => lastPart_withLast _ _)

end SGF.StartText
