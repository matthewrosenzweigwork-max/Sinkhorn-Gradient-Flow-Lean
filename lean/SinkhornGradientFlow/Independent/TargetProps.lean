module

public import SinkhornGradientFlow.Independent.TargetTilt
public import Mathlib.Probability.Moments.CovarianceBilin

/-! # Lemma `ng:lem:code-target` (line 16571): the block laws and the Hessian of the target -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.Target

open SGF.CodePair

/-! ## the block laws of an `IsBlockFamily` -/

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
  {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}

lemma block_facts (H : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (c0 : 0 < c₀) {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    BlockOK (p t).meas c₀ ∧ IsProbabilityMeasure (p t).meas ∧ Continuous (r t) ∧ MemLp id 2 (p t).meas := by
  have dens : (p t).meas = volume.withDensity fun x => ENNReal.ofReal (r t x) := H.density t ht
  have prob : IsProbabilityMeasure (p t).meas := inferInstance
  have cont : Continuous (r t) :=
    continuousOn_univ.1 (H.analytic t ht).continuousOn
  have gm : Measurable fun x : Blk J e => ENNReal.ofReal (gaussDensity x) :=
    (CodeArr.contDiff_gaussDensity (ι := Fin (J - 1) ⊕ Fin e)).continuous.measurable.ennreal_ofReal
  have scale : ∀ k : ℝ, ENNReal.ofReal k • stdGaussian (Blk J e)
      = volume.withDensity fun x => ENNReal.ofReal k * ENNReal.ofReal (gaussDensity x) := by
    intro k
    rw [CodeArr.stdGaussian_eq_gaussDensity, ← withDensity_smul _ gm]
    rfl
  have low : ∀ x, c₀ * gaussDensity x ≤ r t x := fun x =>
    (le_div_iff₀ (CodeArr.gaussDensity_pos x)).1 (H.lower t ht x)
  have up : ∀ x, r t x ≤ Ck 0 * gaussDensity x := fun x => by
    have := H.upper t ht 0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact (div_le_iff₀ (CodeArr.gaussDensity_pos x)).1 ((le_abs_self _).trans this)
  have C0 : 0 ≤ Ck 0 := by
    have := H.upper t ht 0 0
    exact (norm_nonneg _).trans this
  have le1 : ENNReal.ofReal c₀ • stdGaussian (Blk J e) ≤ (p t).meas := by
    rw [scale, dens]
    refine withDensity_mono (.of_forall fun x => ?_)
    change ENNReal.ofReal c₀ * ENNReal.ofReal (gaussDensity x) ≤ ENNReal.ofReal (r t x)
    rw [← ENNReal.ofReal_mul c0.le]
    exact ENNReal.ofReal_le_ofReal (low x)
  have le2 : (p t).meas ≤ ENNReal.ofReal (Ck 0) • stdGaussian (Blk J e) := by
    rw [scale, dens]
    refine withDensity_mono (.of_forall fun x => ?_)
    change ENNReal.ofReal (r t x) ≤ ENNReal.ofReal (Ck 0) * ENNReal.ofReal (gaussDensity x)
    rw [← ENNReal.ofReal_mul C0]
    exact ENNReal.ofReal_le_ofReal (up x)
  refine ⟨⟨le1, fun m => ?_, ?_⟩, prob, cont,
    (IsGaussian.memLp_two_id (μ := stdGaussian (Blk J e))).of_measure_le_smul ENNReal.ofReal_ne_top le2⟩
  · exact (integrable_mon m).of_measure_le_smul ENNReal.ofReal_ne_top le2
  · have neg : MeasurePreserving (fun x : Blk J e => -x) := Measure.measurePreserving_neg volume
    rw [dens]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply neg.measurable hs, withDensity_apply _ (neg.measurable hs), withDensity_apply _ hs,
      ← neg.setLIntegral_comp_preimage hs (show Measurable fun x => ENNReal.ofReal (r t x) from
        cont.measurable.ennreal_ofReal)]
    exact lintegral_congr fun x => by rw [H.even t ht]

/-- the block covariance as a second moment -/
lemma block_cov (H : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (c0 : 0 < c₀) {t : ℝ} (ht : t ∈ Ioo 0 t₁)
    (u w : Blk J e) : ∫ x, ⟪x, u⟫ * ⟪x, w⟫ ∂(p t).meas = (1 - θ₀ * t ^ 30) * ⟪u, w⟫ := by
  obtain ⟨ok, prob, _, mem⟩ := block_facts H c0 ht
  have zero : ∀ v : Blk J e, ∫ x, ⟪v, x⟫ ∂(p t).meas = 0 := fun v =>
    ok.odd _ fun x => inner_neg_right _ _
  rw [← H.covariance t ht u w, covarianceBilin_apply_eq_cov mem, covariance]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [zero, sub_zero]
  rw [real_inner_comm x u, real_inner_comm x w]

/-! ## the Hessian of the target -/

lemma hess_line (B : ℝ) (B0 : 0 < B) (H a : ℝ) :
    ContDiff ℝ 2 (fun H => -Real.log (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H)) ∧
      iteratedFDeriv ℝ 2 (fun H => -Real.log (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H)) H ![a, a]
        = a ^ 2 / B ^ 2 := by
  set k : ℝ := (√(2 * Real.pi * B ^ 2))⁻¹ with hk
  have k0 : 0 < k := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have e : (fun H => -Real.log (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H))
      = fun H => (2 * B ^ 2)⁻¹ * H ^ 2 - Real.log k := by
    funext H
    have : gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H = k * Real.exp (-(H - 0) ^ 2 / (2 * B ^ 2)) := rfl
    rw [this, Real.log_mul k0.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [e]
  refine ⟨by fun_prop, ?_⟩
  have d1 : deriv (fun H : ℝ => (2 * B ^ 2)⁻¹ * H ^ 2 - Real.log k) = fun H => (B ^ 2)⁻¹ * H := by
    funext H
    have h := (((hasDerivAt_pow 2 H).const_mul (2 * B ^ 2)⁻¹).sub_const (Real.log k)).deriv
    rw [h]
    field_simp
    push_cast
    ring
  have d2 : iteratedDeriv 2 (fun H : ℝ => (2 * B ^ 2)⁻¹ * H ^ 2 - Real.log k) H = (B ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
    exact ((hasDerivAt_id H).const_mul ((B ^ 2)⁻¹)).deriv.trans (mul_one _)
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, d2, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- the second derivative of `-log (1 + R)` -/
lemma hess_log {R : V → ℝ} (sm : ContDiff ℝ ∞ R) (small : ∀ z, |R z| ≤ 1 / 2) {b1 b2 : ℝ}
    (d1 : ∀ z, ‖fderiv ℝ R z‖ ≤ b1) (d2 : ∀ z, ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ b2) (z u : V) :
    |iteratedFDeriv ℝ 2 (fun z => -Real.log (1 + R z)) z ![u, u]| ≤ (2 * b2 + 4 * b1 ^ 2) * ‖u‖ ^ 2 := by
  have pos : ∀ y, 1 / 2 ≤ 1 + R y := fun y => by have := (abs_le.1 (small y)).1; linarith
  have ne : ∀ y, 1 + R y ≠ 0 := fun y => by have := pos y; positivity
  have hd : ∀ y, HasFDerivAt R (fderiv ℝ R y) y := fun y => ((sm.differentiable (by simp)) y).hasFDerivAt
  have hd2 : ∀ y, HasFDerivAt (fderiv ℝ R) (fderiv ℝ (fderiv ℝ R) y) y := fun y =>
    (((sm.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) y).hasFDerivAt
  have U1 : ∀ y, fderiv ℝ (fun z => -Real.log (1 + R z)) y = -((1 + R y)⁻¹ • fderiv ℝ R y) := fun y =>
    (((hd y).const_add 1).log (ne y)).neg.fderiv
  have i : HasFDerivAt (fun y => (1 + R y)⁻¹) (-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z) z :=
    (hasDerivAt_inv (ne z)).comp_hasFDerivAt z ((hd z).const_add 1)
  have U2 : iteratedFDeriv ℝ 2 (fun z => -Real.log (1 + R z)) z ![u, u]
      = -((1 + R z)⁻¹ * fderiv ℝ (fderiv ℝ R) z u u) + ((1 + R z)⁻¹ * fderiv ℝ R z u) ^ 2 := by
    have j : HasFDerivAt (fun y => -((1 + R y)⁻¹ • fderiv ℝ R y))
        (-((1 + R z)⁻¹ • fderiv ℝ (fderiv ℝ R) z
            + (-((1 + R z) ^ 2)⁻¹ • fderiv ℝ R z).smulRight (fderiv ℝ R z))) z := (i.smul (hd2 z)).neg
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show fderiv ℝ (fun z => -Real.log (1 + R z)) = fun y => -((1 + R y)⁻¹ • fderiv ℝ R y) from funext U1,
      j.fderiv]
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [mul_pow, inv_pow]
    ring
  have b10 : 0 ≤ b1 := (ContinuousLinearMap.opNorm_nonneg _).trans (d1 z)
  have b20 : 0 ≤ b2 := (ContinuousLinearMap.opNorm_nonneg _).trans (d2 z)
  have inv : |(1 + R z)⁻¹| ≤ 2 := by
    have p := pos z
    rw [abs_of_nonneg (by positivity), inv_le_comm₀ (by positivity) two_pos]
    linarith
  have q2 : |fderiv ℝ (fderiv ℝ R) z u u| ≤ b2 * ‖u‖ * ‖u‖ := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ R) z u).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((fderiv ℝ (fderiv ℝ R) z).le_opNorm u).trans (mul_le_mul_of_nonneg_right (d2 z) (norm_nonneg _))
  have q1 : |fderiv ℝ R z u| ≤ b1 * ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ R z).le_opNorm u).trans (mul_le_mul_of_nonneg_right (d1 z) (norm_nonneg _))
  have p : |(1 + R z)⁻¹ * fderiv ℝ (fderiv ℝ R) z u u| ≤ 2 * (b2 * ‖u‖ * ‖u‖) := by
    rw [abs_mul]; exact mul_le_mul inv q2 (abs_nonneg _) zero_le_two
  have q : |(1 + R z)⁻¹ * fderiv ℝ R z u| ≤ 2 * (b1 * ‖u‖) := by
    rw [abs_mul]; exact mul_le_mul inv q1 (abs_nonneg _) zero_le_two
  have q' := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at q'
  rw [U2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (sq_nonneg ((1 + R z)⁻¹ * fderiv ℝ R z u))]
  exact (add_le_add p q').trans_eq (by ring)

end SGF.Target
