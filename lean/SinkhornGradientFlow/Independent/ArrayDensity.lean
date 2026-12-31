module

public import SinkhornGradientFlow.Independent.ArraySites
public import TauCeti.Probability.Distributions.Gaussian.Density

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: densities `γ(x) (1 + h(x))`

Facts about a small perturbation of the standard Gaussian: it is a probability measure of finite
second moment, its potential has Hessian near the identity, and odd integrals vanish. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TauCeti
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι]

lemma gaussDensity_pos (x : EuclideanSpace ℝ ι) : 0 < gaussDensity x := by
  unfold gaussDensity
  have : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma gaussDensity_neg (x : EuclideanSpace ℝ ι) : gaussDensity (-x) = gaussDensity x := by
  simp [gaussDensity]

lemma contDiff_gaussDensity : ContDiff ℝ ω (gaussDensity : EuclideanSpace ℝ ι → ℝ) := by
  unfold gaussDensity
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 2))

lemma stdGaussian_eq_gaussDensity : stdGaussian (EuclideanSpace ℝ ι)
    = volume.withDensity fun x => ENNReal.ofReal (gaussDensity x) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  refine congrArg _ (funext fun x => congrArg _ (congrArg (· * _) ?_))
  have h : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h, ← Real.rpow_natCast, ← Real.rpow_mul h]
  congr 1
  ring

/-- `(1 + h) γ` -/
def tilt (h : EuclideanSpace ℝ ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ ι)).withDensity fun y => ENNReal.ofReal (1 + h y)

lemma tilt_eq_volume {h : EuclideanSpace ℝ ι → ℝ} (hm : Measurable h) :
    tilt h = volume.withDensity fun x => ENNReal.ofReal (gaussDensity x * (1 + h x)) := by
  have m1 : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gaussDensity x) :=
    (contDiff_gaussDensity (ι := ι)).continuous.measurable.ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal (1 + h x) := (measurable_const.add hm).ennreal_ofReal
  rw [tilt, stdGaussian_eq_gaussDensity, ← withDensity_mul _ m1 m2]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.mul_apply, ENNReal.ofReal_mul (gaussDensity_pos x).le]

lemma integral_tilt {h : EuclideanSpace ℝ ι → ℝ} (hm : Measurable h) (small : ∀ y, |h y| ≤ 1 / 2)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : EuclideanSpace ℝ ι → F) :
    ∫ y, g y ∂(tilt h) = ∫ y, (1 + h y) • g y ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have m : Measurable fun y => ENNReal.ofReal (1 + h y) := (measurable_const.add hm).ennreal_ofReal
  rw [tilt, integral_withDensity_eq_integral_toReal_smul m (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have := (abs_le.1 (small y)).1
  change (ENNReal.ofReal (1 + h y)).toReal • g y = (1 + h y) • g y
  rw [ENNReal.toReal_ofReal (by linarith)]

lemma isProbability_tilt {h : EuclideanSpace ℝ ι → ℝ} (hm : Measurable h) (small : ∀ y, |h y| ≤ 1 / 2)
    (mass : ∫ y, (1 + h y) ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1) : IsProbabilityMeasure (tilt h) := by
  refine ⟨?_⟩
  have pos : ∀ y, 0 ≤ 1 + h y := fun y => by have := (abs_le.1 (small y)).1; linarith
  have int : Integrable (fun y => 1 + h y) (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine (integrable_const (3 / 2 : ℝ)).mono' (measurable_const.add hm).aestronglyMeasurable
      (.of_forall fun y => ?_)
    have := (abs_le.1 (small y)).2
    rw [Real.norm_of_nonneg (pos y)]; linarith
  rw [tilt, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal int (.of_forall pos), mass, ENNReal.ofReal_one]

lemma memLp_tilt {h : EuclideanSpace ℝ ι → ℝ} (small : ∀ y, |h y| ≤ 1 / 2) :
    MemLp id 2 (tilt h) := by
  have le : tilt h ≤ ENNReal.ofReal (3 / 2) • stdGaussian (EuclideanSpace ℝ ι) := by
    rw [← withDensity_const]
    refine withDensity_mono (.of_forall fun y => ENNReal.ofReal_le_ofReal ?_)
    have := (abs_le.1 (small y)).2
    linarith
  exact (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).of_measure_le_smul
    ENNReal.ofReal_ne_top le

/-- a measure as a point of `P_2`, with a dummy value elsewhere -/
def toPTwo (μ : Measure (EuclideanSpace ℝ ι)) : PTwo (EuclideanSpace ℝ ι) := by
  classical exact
    if h : IsProbabilityMeasure μ ∧ HasFiniteMoment 2 μ then .mk ⟨μ, h.1⟩ h.2
    else empirical (N := 1) fun _ => 0

lemma meas_toPTwo {μ : Measure (EuclideanSpace ℝ ι)} (h1 : IsProbabilityMeasure μ) (h2 : MemLp id 2 μ) :
    (toPTwo μ).meas = μ := by
  have : IsProbabilityMeasure μ ∧ HasFiniteMoment 2 μ := ⟨h1, hasFiniteMoment_iff_memLp_id.2 h2⟩
  rw [toPTwo, dif_pos this]
  exact congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)

/-- integrals of odd functions against the standard Gaussian vanish -/
lemma integral_odd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ ι → F}
    (odd : ∀ y, f (-y) = -f y) : ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  set e := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι)).toHomeomorph.toMeasurableEquiv with he
  have h1 := integral_map_equiv e (μ := stdGaussian (EuclideanSpace ℝ ι)) f
  have h2 : (stdGaussian (EuclideanSpace ℝ ι)).map e = stdGaussian (EuclideanSpace ℝ ι) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι))
  rw [h2] at h1
  have h3 : (fun y => f (e y)) = fun y => -f y := funext fun y => odd y
  rw [h3, integral_neg] at h1
  have : (2 : ℝ) • ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- the potential of `γ (1 + h)` has Hessian near the identity -/
lemma hessian_tilt {h : EuclideanSpace ℝ ι → ℝ} (sm : ContDiff ℝ ∞ h) (small : ∀ y, |h y| ≤ 1 / 2)
    {b1 b2 : ℝ} (d1 : ∀ y, ‖fderiv ℝ h y‖ ≤ b1) (d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ b2) :
    HessianGE (1 - 2 * b2) (fun x => -Real.log (gaussDensity x * (1 + h x))) ∧
      HessianLE (1 + (2 * b2 + 4 * b1 ^ 2)) fun x => -Real.log (gaussDensity x * (1 + h x)) := by
  have pos : ∀ y, 1 / 2 ≤ 1 + h y := fun y => by have := (abs_le.1 (small y)).1; linarith
  have ne : ∀ y, 1 + h y ≠ 0 := fun y => by have := pos y; positivity
  set c : ℝ := (√(2 * Real.pi))⁻¹ ^ Fintype.card ι with hc
  have c0 : 0 < c := by
    have : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    rw [hc]; positivity
  set U : EuclideanSpace ℝ ι → ℝ := fun x => ‖x‖ ^ 2 / 2 - Real.log c - Real.log (1 + h x) with hU
  have eU : (fun x => -Real.log (gaussDensity x * (1 + h x))) = U := by
    funext x
    rw [Real.log_mul (gaussDensity_pos x).ne' (ne x), gaussDensity, ← hc,
      Real.log_mul c0.ne' (Real.exp_ne_zero _), Real.log_exp, hU]
    ring
  have hd : ∀ y, HasFDerivAt h (fderiv ℝ h y) y := fun y => ((sm.differentiable (by simp)) y).hasFDerivAt
  have hd2 : ∀ y, HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) y) y := fun y =>
    (((sm.fderiv_right (m := ∞) (by norm_num)).differentiable (by simp)) y).hasFDerivAt
  obtain ⟨K, hK⟩ : ∃ K : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ, ∀ y v, K y v = ⟪y, v⟫ :=
    ⟨(innerₗ (EuclideanSpace ℝ ι)).mkContinuous₂ 1 fun y v => by
      rw [one_mul]; exact norm_inner_le_norm y v, fun _ _ => rfl⟩
  have U1 : ∀ y, fderiv ℝ U y = K y - (1 + h y)⁻¹ • fderiv ℝ h y := by
    intro y
    have a : HasFDerivAt (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2 / 2) (K y) y := by
      have := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul (1 / 2 : ℝ)
      have e : (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2 / 2) = fun x => 1 / 2 * ‖x‖ ^ 2 := by
        funext x; ring
      rw [e]
      refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [hK]
    have b : HasFDerivAt (fun x => Real.log (1 + h x)) ((1 + h y)⁻¹ • fderiv ℝ h y) y :=
      ((hd y).const_add 1).log (ne y)
    exact ((a.sub_const (Real.log c)).sub b).fderiv
  have U2 : ∀ x v, iteratedFDeriv ℝ 2 U x ![v, v]
      = ‖v‖ ^ 2 - (1 + h x)⁻¹ * fderiv ℝ (fderiv ℝ h) x v v + ((1 + h x)⁻¹ * fderiv ℝ h x v) ^ 2 := by
    intro x v
    have i : HasFDerivAt (fun y => (1 + h y)⁻¹) (-((1 + h x) ^ 2)⁻¹ • fderiv ℝ h x) x :=
      (hasDerivAt_inv (ne x)).comp_hasFDerivAt x ((hd x).const_add 1)
    have j : HasFDerivAt (fun y => K y - (1 + h y)⁻¹ • fderiv ℝ h y)
        (K - ((1 + h x)⁻¹ • fderiv ℝ (fderiv ℝ h) x
            + (-((1 + h x) ^ 2)⁻¹ • fderiv ℝ h x).smulRight (fderiv ℝ h x))) x :=
      K.hasFDerivAt.sub (i.smul (hd2 x))
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show fderiv ℝ U = fun y => K y - (1 + h y)⁻¹ • fderiv ℝ h y from funext U1, j.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hK,
      smul_eq_mul, real_inner_self_eq_norm_sq]
    rw [mul_pow, inv_pow]
    ring
  have bounds : ∀ x v, |(1 + h x)⁻¹ * fderiv ℝ (fderiv ℝ h) x v v| ≤ 2 * b2 * ‖v‖ ^ 2 ∧
      ((1 + h x)⁻¹ * fderiv ℝ h x v) ^ 2 ≤ 4 * b1 ^ 2 * ‖v‖ ^ 2 := by
    intro x v
    have b10 : 0 ≤ b1 := (ContinuousLinearMap.opNorm_nonneg _).trans (d1 x)
    have b20 : 0 ≤ b2 := (ContinuousLinearMap.opNorm_nonneg _).trans (d2 x)
    have inv : |(1 + h x)⁻¹| ≤ 2 := by
      have p := pos x
      rw [abs_of_nonneg (by positivity), inv_le_comm₀ (by positivity) two_pos]
      linarith
    have q2 : |fderiv ℝ (fderiv ℝ h) x v v| ≤ b2 * ‖v‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (fderiv ℝ h) x v).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact ((fderiv ℝ (fderiv ℝ h) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (d2 x) (norm_nonneg _))
    have q1 : |fderiv ℝ h x v| ≤ b1 * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ h x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (d1 x) (norm_nonneg _))
    constructor
    · rw [abs_mul]
      refine (mul_le_mul inv q2 (abs_nonneg _) zero_le_two).trans_eq (by ring)
    · have : |(1 + h x)⁻¹ * fderiv ℝ h x v| ≤ 2 * (b1 * ‖v‖) := by
        rw [abs_mul]; exact mul_le_mul inv q1 (abs_nonneg _) zero_le_two
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this
      exact this.trans_eq (by ring)
  rw [eU]
  refine ⟨fun x v => ?_, fun x v => ?_⟩ <;> rw [U2] <;> obtain ⟨p, q⟩ := bounds x v <;>
    have p' := abs_le.1 p
  · nlinarith [sq_nonneg ((1 + h x)⁻¹ * fderiv ℝ h x v), p'.2]
  · nlinarith [p'.1]

end SGF.CodeArr
