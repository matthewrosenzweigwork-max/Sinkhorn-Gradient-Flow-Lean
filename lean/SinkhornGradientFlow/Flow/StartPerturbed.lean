module
public import SinkhornGradientFlow.Flow.PerturbedDefs
import SinkhornGradientFlow.Flow.StartMoments
import SinkhornGradientFlow.Flow.StartTargetSetup
import SinkhornGradientFlow.Flow.DistLogRatio
import SinkhornGradientFlow.Flow.FourthMoment
import SinkhornGradientFlow.Flow.ReferenceTarget
import SinkhornGradientFlow.Flow.JointClass
import SinkhornGradientFlow.Independent.StartRows

/-! # A sufficiently small analytic perturbation with the same marginals and covariance is admissible, l. 18452–18472 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem lintegral_four_le {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {μ : Measure V} {a M : ℝ} (ha : 0 < a)
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) ∂μ ≤ ENNReal.ofReal M) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂μ ≤ ENNReal.ofReal (2 / a ^ 2 * M) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right h (ENNReal.ofReal (2 / a ^ 2)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.pow_div_factorial_le_exp (a * ‖x‖ ^ 2) (by positivity) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num [Nat.factorial] at this
  nlinarith

theorem mean_eq_zero_of_marginals {ι : Type} [Fintype ι] {p p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} (h1 : p'.meas.map firstPart = p.meas.map firstPart)
    (h2 : p'.meas.map lastPart = p.meas.map lastPart) (h : ∫ z, z ∂p.meas = 0) : ∫ z, z ∂p'.meas = 0 := by
  refine ext_inner_left ℝ fun u => ?_
  have hu : ∫ z, ⟪u, z⟫ ∂p.meas = 0 := by rw [integral_inner (p.memLp_id.integrable one_le_two), h, inner_zero_right]
  rw [inner_zero_right, ← integral_inner (p'.memLp_id.integrable one_le_two)]
  have mf : Measurable (firstPart : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ ι) := by unfold firstPart; fun_prop
  have ml : Measurable (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by unfold lastPart; fun_prop
  have key : ∀ q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), ∫ z, ⟪u, z⟫ ∂q.meas =
      ∫ y, ⟪firstPart u, y⟫ ∂q.meas.map firstPart + ∫ s, lastPart u * s ∂q.meas.map lastPart := fun q => by
    rw [integral_map mf.aemeasurable (by fun_prop), integral_map ml.aemeasurable (by fun_prop), ← integral_add]
    · simp only [StartText.inner_split]
    · have : (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ⟪firstPart u, firstPart z⟫) = fun z => ⟪withLast (firstPart u) 0, z⟫ := funext fun z => by
        rw [StartText.inner_split (withLast _ _)]; simp
      rw [this]; exact (q.memLp_id.const_inner _).integrable one_le_two
    · have : (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart u * lastPart z) = fun z => ⟪withLast 0 (lastPart u), z⟫ := funext fun z => by
        rw [StartText.inner_split (withLast _ _)]; simp
      rw [this]; exact (q.memLp_id.const_inner _).integrable one_le_two
  rw [key p', h1, h2, ← key p, hu]

variable {J e e' : ℕ} [NeZero J]

theorem Setup.exists_tolerance (D : Setup J e e') {ξ t : ℝ} (hξ : 0 < ξ) (ht : t ∈ Ioo 0 D.t₁) (hD : HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
      HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z)) :
    ∃ δ > 0, ∀ (p' : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))) (r' : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ),
      HasDensity p'.meas (fun z => r' z * splitDensity D.B z) → AnalyticOnNhd ℝ r' univ → (∀ z, 0 < r' z) →
      p'.meas.map firstPart = (D.p t).meas.map firstPart → p'.meas.map lastPart = (D.p t).meas.map lastPart →
      covarianceBilin p'.meas = covarianceBilin (D.p t).meas →
      (∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (r' z / (D.r t z / splitDensity D.B z))) z‖ < δ) → D.IsPerturbed ξ t p' := by
  obtain ⟨a, C₁, ha, HR⟩ := D.exists_reference
  obtain ⟨-, -, -, -, -, gt, -, -⟩ := HR t ht
  obtain ⟨c₀, K₀, -, hS⟩ := D.exists_isStartTarget
  obtain ⟨mean, cov⟩ := (hS t ht).moments
  obtain ⟨C, hC⟩ := dist_le_of_log_ratio (V := Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) (2 / a ^ 2 * C₁)
  have hT := D.target t ht
  have t0 : 0 < t := ht.1
  have hB := D.pair.pos
  have s0 : ∀ z : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'), 0 < splitDensity D.B z := fun z => splitDensity_pos hB z
  set b := t ^ 30000 / (|C| + 1) with hb
  have b0 : 0 < b := by positivity
  refine ⟨min (min 1 (ξ / 4)) (b ^ 4), by positivity, fun p' r' h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  set δ := min (min 1 (ξ / 4)) (b ^ 4)
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have δξ : δ ≤ ξ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  set w : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ := fun z => Real.log (r' z / (D.r t z / splitDensity D.B z)) with hw
  have q0 : ∀ z, 0 < D.r t z / splitDensity D.B z := fun z => div_pos (hT.pos z) (s0 z)
  have aw : AnalyticOnNhd ℝ w univ := fun z hz => by
    have a1 : AnalyticAt ℝ (fun z => r' z / (D.r t z / splitDensity D.B z)) z := (h2 z hz).div ((hT.analytic z hz).div (analytic_splitDensity z hz) (s0 z).ne') (q0 z).ne'
    exact AnalyticAt.comp (g := Real.log) (f := fun z => r' z / (D.r t z / splitDensity D.B z)) (analyticAt_log (div_pos (h3 z) (q0 z))) a1
  have ar : AnalyticOnNhd ℝ (fun z => r' z * splitDensity D.B z) univ := fun z hz => (h2 z hz).mul (analytic_splitDensity z hz)
  have pr : ∀ z, 0 < r' z * splitDensity D.B z := fun z => mul_pos (h3 z) (s0 z)
  have fac : ∀ z, r' z * splitDensity D.B z = D.r t z * Real.exp (w z) := fun z => by
    have := (s0 z).ne'; have := (hT.pos z).ne'
    rw [hw]; dsimp only
    rw [Real.exp_log (div_pos (h3 z) (q0 z))]; field_simp
  have cw : ContDiff ℝ 2 w := aw.contDiff
  have cn : ContDiff ℝ 2 (-w) := cw.neg
  have Ueq : (fun z => -Real.log (r' z * splitDensity D.B z)) = (fun z => -Real.log (D.r t z)) + -w := funext fun z => by
    rw [fac, Real.log_mul (hT.pos z).ne' (Real.exp_ne_zero _), Real.log_exp, Pi.add_apply, Pi.neg_apply]; ring
  have hess : ∀ z u, |iteratedFDeriv ℝ 2 (fun z => -Real.log (r' z * splitDensity D.B z)) z ![u, u] - iteratedFDeriv ℝ 2 (fun z => -Real.log (D.r t z)) z ![u, u]| ≤ ξ / 4 * ‖u‖ ^ 2 := fun z u => by
    rw [Ueq, iteratedFDeriv_add_apply hT.contDiff_potential.contDiffAt cn.contDiffAt, iteratedFDeriv_neg_apply]
    have h8 := (iteratedFDeriv ℝ 2 w z).le_opNorm ![u, u]
    rw [Fin.prod_univ_two] at h8
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.neg_apply] at h8 ⊢
    rw [add_sub_cancel_left, abs_neg]
    rw [Real.norm_eq_abs] at h8
    refine h8.trans ?_
    rw [← pow_two]
    exact mul_le_mul_of_nonneg_right ((h7 2 le_rfl z).le.trans δξ) (sq_nonneg _)
  refine ⟨⟨fun z => -Real.log (r' z * splitDensity D.B z), ?_, fun z u => ?_, fun z u => ?_, ?_⟩, ⟨_, ar, pr, h1⟩, mean_eq_zero_of_marginals h4 h5 mean, fun u v => ?_, ?_⟩
  · have : AnalyticOnNhd ℝ (fun z => -Real.log (r' z * splitDensity D.B z)) univ := fun z hz => 
      (AnalyticAt.comp (g := Real.log) (f := fun z => r' z * splitDensity D.B z) (analyticAt_log (pr z)) (ar z hz)).fun_neg
    exact this.contDiff
  · have h8 := (abs_le.1 (hess z u)).1; have h9 := hD.1 z u; nlinarith
  · have h8 := (abs_le.1 (hess z u)).2; have h9 := hD.2 z u; nlinarith
  · exact HasDensity.hasPotential h1 (continuousOn_univ.1 ar.continuousOn).measurable pr
  · rw [h6, cov]; rfl
  · refine (hC (D.p t) p' w δ δ0 δ1 (lintegral_four_le ha gt) cw.continuous.measurable (fun z => ?_) ?_).trans ?_
    · have := (h7 0 (by norm_num) z).le
      rwa [norm_iteratedFDeriv_zero] at this
    · rw [show p'.meas = _ from h1, show (D.p t).meas = _ from hT.density, ← withDensity_mul _ (by exact (hT.analytic.contDiff (n := 0)).continuous.measurable.ennreal_ofReal)
        (show Measurable fun y => ENNReal.ofReal (Real.exp (w y)) from (Real.measurable_exp.comp cw.continuous.measurable).ennreal_ofReal)]
      congr 1; funext z
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hT.pos z).le, ← fac]
    · have h8 : δ ^ (1 / 4 : ℝ) ≤ b := by
        calc _ ≤ (b ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow δ0.le (min_le_right _ _) (by norm_num)
          _ = b := by rw [← Real.rpow_natCast, ← Real.rpow_mul b0.le]; norm_num
      calc _ ≤ (|C| + 1) * b := mul_le_mul ((le_abs_self C).trans (by linarith)) h8 (by positivity) (by positivity)
        _ = t ^ 30000 := by rw [hb]; field_simp

end SGF.EndText
