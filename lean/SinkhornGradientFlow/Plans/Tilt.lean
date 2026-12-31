module
public import SinkhornGradientFlow.Defs.Basic
public import TauCeti.Statistics.ExponentialFamily.LogPartition

/-! # Exponential tilts of a measure with a Gaussian moment

Used for the conditional laws (s2:row) of the manuscript (line 748) and for Lemma 3.2 (line 1240). For a measure `μ`
with `∫ e^{b|y|²} dμ < ∞` the integrals `∫ e^{t·y} w(y) dμ(y)` with a bounded weight are entire real analytic functions
of `t` with explicit bounds for all derivatives, and the mean of the tilted law is the gradient of the logarithm. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {b M : ℝ} {w : V → ℝ}

theorem exp_inner_add_le (hb : 0 < b) (t y : V) (r : ℝ) :
    Real.exp (⟪t, y⟫ + r * ‖y‖) ≤ Real.exp ((‖t‖ + r) ^ 2 / (4 * b)) * Real.exp (b * ‖y‖ ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := real_inner_le_norm t y
  have h2 : (‖t‖ + r) * ‖y‖ - b * ‖y‖ ^ 2 ≤ (‖t‖ + r) ^ 2 / (4 * b) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖t‖ + r - 2 * b * ‖y‖)]
  nlinarith

theorem integrable_exp_inner_add (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) (t : V)
    (r : ℝ) : Integrable (fun y => Real.exp (⟪t, y⟫ + r * ‖y‖)) μ :=
  (hμ.const_mul _).mono' (by fun_prop) (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_inner_add_le hb t y r)

theorem integrable_exp_inner_of_gaussian (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) (t : V) :
    Integrable (fun y => Real.exp ⟪t, y⟫) μ := by
  simpa using integrable_exp_inner_add hb hμ t 0

theorem integrable_norm_mul_exp_inner (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) (t : V) :
    Integrable (fun y => ‖y‖ * Real.exp ⟪t, y⟫) μ :=
  (integrable_exp_inner_add hb hμ t 1).mono' (by fun_prop) (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (by positivity), Real.exp_add, one_mul, mul_comm]
    gcongr
    linarith [Real.add_one_le_exp ‖y‖])

theorem isFiniteMeasure_of_gaussian (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) :
    IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1
    (hμ.mono' aestronglyMeasurable_const (ae_of_all _ fun y => by simp; positivity))

/-! ### weighted Laplace transforms -/

/-- `∫ e^{t·y} w(y) dμ(y)` -/
def laplace (w : V → ℝ) (μ : Measure V) (t : V) : ℝ := ∫ y, Real.exp ⟪t, y⟫ * w y ∂μ

theorem integrable_laplace_envelope (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ)
    (hw : AEStronglyMeasurable w μ) (hM : ∀ y, ‖w y‖ ≤ M) (t : V) :
    Integrable (fun y => Real.exp (⟪t, y⟫ + ((1 : ℝ≥0) : ℝ) * ‖y‖) * ‖w y‖) μ := by
  have h := (integrable_exp_inner_add hb hμ t ((1 : ℝ≥0) : ℝ)).mul_const M
  refine h.mono' (AEStronglyMeasurable.mul (by fun_prop) hw.norm) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact hM y

theorem hasFPowerSeriesOnBall_laplace (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ)
    (hw : AEStronglyMeasurable w μ) (hM : ∀ y, ‖w y‖ ≤ M) (t : V) :
    HasFPowerSeriesOnBall (laplace w μ) (exponentialIntegralSeries μ (fun y => y) w t) t (1 : ℝ≥0) :=
  hasFPowerSeriesOnBall_exponentialIntegral aestronglyMeasurable_id hw zero_lt_one
    (integrable_laplace_envelope hb hμ hw hM t)

theorem analyticOnNhd_laplace (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ)
    (hw : AEStronglyMeasurable w μ) (hM : ∀ y, ‖w y‖ ≤ M) : AnalyticOnNhd ℝ (laplace w μ) univ :=
  fun t _ => (hasFPowerSeriesOnBall_laplace hb hμ hw hM t).analyticAt

/-- all derivatives of the weighted Laplace transform are bounded by the Gaussian moment, locally uniformly -/
theorem norm_iteratedFDeriv_laplace_le (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ)
    (hw : AEStronglyMeasurable w μ) (hM : ∀ y, ‖w y‖ ≤ M) (k : ℕ) (t : V) :
    ‖iteratedFDeriv ℝ k (laplace w μ) t‖ ≤
      k ! * (M * (Real.exp ((‖t‖ + 1) ^ 2 / (4 * b)) * ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂μ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hI : 0 ≤ ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂μ := integral_nonneg fun y => (Real.exp_pos _).le
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [(hasFPowerSeriesOnBall_laplace hb hμ hw hM t).iteratedFDeriv_eq_sum_of_completeSpace]
  have key : ∀ σ : Equiv.Perm (Fin k), ‖exponentialIntegralSeries μ (fun y => y) w t k (fun i => v (σ i))‖ ≤
      M * (Real.exp ((‖t‖ + 1) ^ 2 / (4 * b)) * ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂μ) * ∏ i, ‖v i‖ := by
    intro σ
    rw [exponentialIntegralSeries_apply (T := fun y : V => y) aestronglyMeasurable_id hw zero_lt_one
      (integrable_laplace_envelope hb hμ hw hM t), ← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (((hμ.const_mul _).const_mul _).mul_const _) (ae_of_all _ fun y => ?_)
    have h1 : |∏ i, ⟪y, v (σ i)⟫| ≤ ‖y‖ ^ k * ∏ i, ‖v i‖ := by
      rw [Finset.abs_prod, ← Equiv.prod_comp σ fun i => ‖v i‖]
      calc _ ≤ ∏ i : Fin k, ‖y‖ * ‖v (σ i)‖ :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_real_inner_le_norm _ _
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have h2 : ‖y‖ ^ k / k ! ≤ Real.exp ‖y‖ := Real.pow_div_factorial_le_exp ‖y‖ (norm_nonneg y) k
    have h3 := exp_inner_add_le hb t y 1
    rw [one_mul, Real.exp_add] at h3
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs (_ / _), abs_div,
      Nat.abs_cast]
    calc _ ≤ Real.exp ⟪t, y⟫ * M * ((‖y‖ ^ k * ∏ i, ‖v i‖) / k !) := by gcongr; exact hM y
      _ = M * (Real.exp ⟪t, y⟫ * (‖y‖ ^ k / k !)) * ∏ i, ‖v i‖ := by ring
      _ ≤ M * (Real.exp ⟪t, y⟫ * Real.exp ‖y‖) * ∏ i, ‖v i‖ := by gcongr
      _ ≤ _ := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => key σ).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### the mean of the tilted law -/

/-- the mean of the exponential tilt of `μ` with parameter `t` -/
def tiltMean (μ : Measure V) (t : V) : V := ∫ y, y ∂(μ.tilted fun y => ⟪t, y⟫)

theorem naturalParameterSpace_eq_univ (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) :
    naturalParameterSpace μ (fun y : V => y) = univ :=
  eq_univ_of_forall fun t => mem_naturalParameterSpace.2 (integrable_exp_inner_of_gaussian hb hμ t)

theorem laplace_one (μ : Measure V) : laplace (fun _ => 1) μ = fun t => ∫ y, Real.exp ⟪t, y⟫ ∂μ := by
  funext t; simp [laplace]

theorem laplace_one_pos [NeZero μ] (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) (t : V) :
    0 < laplace (fun _ => 1) μ t := by
  rw [laplace_one]; exact integral_exp_pos (integrable_exp_inner_of_gaussian hb hμ t)

/-- the Riesz isomorphism as a real linear map -/
def riesz : (V →L[ℝ] ℝ) →L[ℝ] V where
  toFun := (InnerProductSpace.toDual ℝ V).symm
  map_add' := map_add _
  map_smul' c x := by simp
  cont := (InnerProductSpace.toDual ℝ V).symm.continuous

theorem riesz_innerSL (x : V) : riesz (innerSL ℝ x) = x := (InnerProductSpace.toDual ℝ V).symm_apply_apply x

/-- the mean of the tilted law is the gradient of the logarithm of the Laplace transform -/
theorem tiltMean_eq (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) :
    tiltMean μ = fun t => riesz (fderiv ℝ (fun t => Real.log (laplace (fun _ => 1) μ t)) t) := by
  funext t
  have h := hasFDerivAt_logPartition (ν := μ) (T := fun y : V => y) (η := t)
    (by rw [naturalParameterSpace_eq_univ hb hμ, interior_univ]; trivial)
  have h1 : (fun t => Real.log (laplace (fun _ => 1) μ t)) = logPartition μ (fun y : V => y) := by
    funext t; rw [laplace_one, logPartition_def]
  rw [h1, h.fderiv, riesz_innerSL, exponentialFamilyMeasure_def, tiltMean]

theorem analyticOnNhd_tiltMean (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) :
    AnalyticOnNhd ℝ (tiltMean μ) univ := by
  have h := analyticOnNhd_logPartition (ν := μ) (T := fun y : V => y)
  rw [naturalParameterSpace_eq_univ hb hμ, interior_univ] at h
  have h1 : (fun t => Real.log (laplace (fun _ => 1) μ t)) = logPartition μ (fun y : V => y) := by
    funext t; rw [laplace_one, logPartition_def]
  rw [tiltMean_eq hb hμ, h1]
  exact riesz.comp_analyticOnNhd h.fderiv

end SGF
