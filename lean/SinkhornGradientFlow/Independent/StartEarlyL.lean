module

public import SinkhornGradientFlow.Independent.StartEarly
public import SinkhornGradientFlow.Independent.StartSplit
public import SinkhornGradientFlow.Flow.Wellposed
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The state at the time `τ_u` for the curve from `σ(G,U)` (lines 17377 to 17398 and 17461 to 17479) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

lemma map_lastPart_std : (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))).map lastPart = gaussianReal 0 1 := by
  classical
  set L : StrongDual ℝ (EuclideanSpace ℝ (ι ⊕ Unit)) := innerSL ℝ (EuclideanSpace.single (.inr ()) (1 : ℝ)) with hL
  have e : (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) = L := by
    funext z
    rw [hL, innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  rw [e, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL,
    innerSL_apply_norm, PiLp.norm_single, norm_one]
  norm_num

/-- the second moment of the standard Gaussian outside a ball -/
lemma exists_tail (ι : Type) [Fintype ι] : ∃ c > 0, ∃ K ≥ (0 : ℝ), ∀ R : ℝ, 0 ≤ R →
    ∫ x, ‖x - (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id x‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)) ≤ K * Real.exp (-(c * R ^ 2 / 2)) := by
  obtain ⟨c, c0, ic⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)))
  set γ := stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)) with hγ
  set I := ∫ x, Real.exp (c * ‖x‖ ^ 2) ∂γ with hI
  have I0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨c, c0, 2 / c * I, by positivity, fun R R0 => ?_⟩
  have dom : ∀ x : EuclideanSpace ℝ (ι ⊕ Unit), ‖x - (Metric.closedBall 0 R).indicator id x‖ ^ 2
      ≤ 2 / c * Real.exp (-(c * R ^ 2 / 2)) * Real.exp (c * ‖x‖ ^ 2) := by
    intro x
    by_cases hx : x ∈ Metric.closedBall 0 R
    · rw [indicator_of_mem hx, id, sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    rw [indicator_of_notMem hx, sub_zero]
    have big : R < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.2 h)
    have h1 : ‖x‖ ^ 2 ≤ 2 / c * Real.exp (c * ‖x‖ ^ 2 / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      linarith [Real.add_one_le_exp (c * ‖x‖ ^ 2 / 2)]
    have h2 : Real.exp (c * ‖x‖ ^ 2 / 2) ≤ Real.exp (-(c * R ^ 2 / 2)) * Real.exp (c * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R0 big.le 2) c0.le
      linarith
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have h := integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    (ic.const_mul (2 / c * Real.exp (-(c * R ^ 2 / 2)))) (.of_forall dom)
  rw [integral_const_mul] at h
  refine h.trans_eq ?_
  rw [← hI]
  ring

/-- the scaled curve from a given initial variable -/
lemma exists_scaled {m : ℝ} (hm : 0 < m) {ε : Coeff} {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    (hp : IsStronglyLogConcave m p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x₀ : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (τσ τu : ℝ) :
    ∃ X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P, X τσ = x₀ ∧ IsScaledCurve ε p X τσ τu := by
  obtain ⟨Z, Z0, hZ, -⟩ := ((wellposed ε hm hp).1 Ω P x₀).1
  refine ⟨fun τ => Z (ε.1 * (τ - τσ)), ?_, fun τ hτ => ?_⟩
  · dsimp only
    rw [sub_self, mul_zero, Z0]
  have nn : ∀ s, τσ ≤ s → 0 ≤ ε.1 * (s - τσ) := fun s hs => mul_nonneg ε.2.le (sub_nonneg.2 hs)
  have d := IsCharacteristicCurve.hasDerivWithinAt (ε := fun _ => ε) continuous_const hZ (nn τ hτ.1)
  have dr : HasDerivWithinAt (fun s => ε.1 * (s - τσ)) ε.1 (Icc τσ τu) τ := by
    refine (((hasDerivAt_id τ).sub_const τσ).const_mul ε.1).hasDerivWithinAt.congr_deriv ?_
    rw [mul_one]
  exact d.scomp τ dr fun s hs => nn s hs.1

/-- two scaled curves separate at most exponentially -/
lemma scaled_distance {m : ℝ} (hm : 0 < m) {ε : Coeff} {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    (hp : IsStronglyLogConcave m p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P} {τσ τu : ℝ} (hX : IsScaledCurve ε p X τσ τu)
    (hY : IsScaledCurve ε p Y τσ τu) : ∀ s ∈ Icc τσ τu, ‖X s - Y s‖ ≤ Real.exp (m⁻¹ * (s - τσ)) * ‖X τσ - Y τσ‖ := by
  intro s hs
  set g := fun z => Real.exp (-(2 * m⁻¹ * (z - τσ))) * ‖X z - Y z‖ ^ 2 with hg
  have dg : ∀ z ∈ Icc τσ τu, HasDerivWithinAt g (Real.exp (-(2 * m⁻¹ * (z - τσ))) *
      (2 * ⟪X z - Y z, ε.1 • drift ε p (X z) - ε.1 • drift ε p (Y z)⟫ - 2 * m⁻¹ * ‖X z - Y z‖ ^ 2))
      (Icc τσ τu) z := fun z hz => by
    have e : HasDerivAt (fun r => Real.exp (-(2 * m⁻¹ * (r - τσ))))
        (Real.exp (-(2 * m⁻¹ * (z - τσ))) * -(2 * m⁻¹)) z := by
      refine ((((hasDerivAt_id z).sub_const τσ).const_mul (2 * m⁻¹)).neg.exp).congr_deriv ?_
      rw [mul_one]
      rfl
    refine (e.hasDerivWithinAt.mul ((hX z hz).sub (hY z hz)).norm_sq).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have anti : AntitoneOn g (Icc τσ τu) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun z hz => (dg z hz).continuousWithinAt)
      (fun z hz => (dg z (interior_subset hz)).mono interior_subset) fun z _ => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have := inner_sub_drift_le (ε := ε) hm hp (X z) (Y z)
    linarith
  have h := anti (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
  rw [hg] at h
  dsimp only at h
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).1 ?_
  have e : Real.exp (m⁻¹ * (s - τσ)) ^ 2 * Real.exp (-(2 * m⁻¹ * (s - τσ))) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : ((2 : ℕ) : ℝ) * (m⁻¹ * (s - τσ)) + -(2 * m⁻¹ * (s - τσ)) = 0 := by
      push_cast
      ring
    rw [this, Real.exp_zero]
  have k := mul_le_mul_of_nonneg_left h (sq_nonneg (Real.exp (m⁻¹ * (s - τσ))))
  rw [← mul_assoc, e, one_mul] at k
  rwa [mul_pow]

/-- the `L²` norm of a variable dominated by a real one -/
lemma sqrt_integral_le {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup F] {h : Ω → F}
    {G : Ω → ℝ} (mG : MemLp G 2 P) (le : ∀ᵐ ω ∂P, ‖h ω‖ ≤ G ω) :
    √(∫ ω, ‖h ω‖ ^ 2 ∂P) ≤ (eLpNorm G 2 P).toReal := by
  have i : Integrable (fun ω => G ω ^ 2) P := mG.integrable_sq
  have a : ∫ ω, ‖h ω‖ ^ 2 ∂P ≤ ∫ ω, G ω ^ 2 ∂P :=
    integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) i
      (le.mono fun ω hω => pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have e : ∫ ω, G ω ^ 2 ∂P = (eLpNorm G 2 P).toReal ^ 2 := by
    rw [← Lp.norm_toLp G mG, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (mG.coeFn_toLp.mono fun ω hω => ?_)
    dsimp only
    rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left ENNReal.toReal_nonneg, ← e]
  exact a

/-- the truncation of a standard Gaussian variable to a ball is centred -/
lemma integral_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lab : Ω → EuclideanSpace ℝ (ι ⊕ Unit)} (law : HasLaw lab (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))) P) (R : ℝ) :
    ∫ ω, (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id (lab ω) ∂P = 0 := by
  set χ := (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id with hχ
  have mχ : Measurable χ := measurable_id.indicator Metric.isClosed_closedBall.measurableSet
  have e : ∫ ω, χ (lab ω) ∂P = ∫ x, χ x ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)) :=
    law.integral_comp mχ.aestronglyMeasurable
  have sym : (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))).map (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (ι ⊕ Unit))) = stdGaussian _ := stdGaussian_map _
  have odd : ∀ x, χ (-x) = -χ x := fun x => by
    have i : -x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R ↔
        x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R := by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_neg]
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R
    · rw [hχ, indicator_of_mem hx, indicator_of_mem (i.2 hx), id, id]
    · rw [hχ, indicator_of_notMem hx, indicator_of_notMem (mt i.1 hx), neg_zero]
  have h : ∫ x, χ x ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))
      = ∫ x, χ (-x) ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)) := by
    conv_lhs => rw [← sym]
    exact integral_map measurable_neg.aemeasurable mχ.aestronglyMeasurable
  rw [integral_congr_ae (.of_forall odd), integral_neg] at h
  have two : (2 : ℝ) • ∫ x, χ x ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)) = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  rw [e]
  exact (smul_eq_zero.1 two).resolve_left two_ne_zero

/-- the `L²` distance to the truncation -/
lemma norm_trunc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lab : Ω → EuclideanSpace ℝ (ι ⊕ Unit)} (law : HasLaw lab (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))) P) {R K s : ℝ}
    (md : MemLp (fun ω => ‖lab ω - (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id (lab ω)‖) 2 P)
    (s0 : 0 ≤ s) (K0 : 0 ≤ K)
    (tail : ∫ x, ‖x - (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id x‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)) ≤ K * s ^ 2) :
    (eLpNorm (fun ω => ‖lab ω - (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id (lab ω)‖)
      2 P).toReal ≤ √K * s := by
  set χ := (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id with hχ
  have mχ : Measurable χ := measurable_id.indicator Metric.isClosed_closedBall.measurableSet
  have e : (eLpNorm (fun ω => ‖lab ω - χ (lab ω)‖) 2 P).toReal ^ 2 = ∫ ω, ‖lab ω - χ (lab ω)‖ ^ 2 ∂P := by
    rw [← Lp.norm_toLp _ md, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (md.coeFn_toLp.mono fun ω h => ?_)
    dsimp only
    rw [h, real_inner_self_eq_norm_sq, norm_norm]
  have v : ∫ ω, ‖lab ω - χ (lab ω)‖ ^ 2 ∂P = ∫ x, ‖x - χ x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit)) :=
    law.integral_comp (f := fun x => ‖x - χ x‖ ^ 2) ((measurable_id.sub mχ).norm.pow_const 2).aestronglyMeasurable
  refine (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _) s0)).1 ?_
  rw [e, v, mul_pow, Real.sq_sqrt K0]
  exact tail

end SGF.StartText
