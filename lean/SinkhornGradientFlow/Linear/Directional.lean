module
public import SinkhornGradientFlow.Linear.MeanExpansion
public import SinkhornGradientFlow.Linear.Generator

/-! # The linearized operator is the derivative of the velocity on the space of labels

(directional) of the manuscript (l. 5413–5475). The estimate `exists_drift_expansion` holds for every field of `𝒢_p`, at every variable near
the displaced one. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {ι : Type} [Fintype ι]

theorem contDiff_gradient {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (gradient φ) :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp (hφ.fderiv_right (m := ∞) (by norm_num))

/-- the two forms of `f_H` for a gradient field -/
theorem divF_eq_score (b : OrthonormalBasis ι ℝ V) (hU : ContDiff ℝ ∞ U) {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    divF b (fun x => Real.exp (-U x)) φ = score U (gradient φ) := funext fun x => by
  have dU := hU.differentiable (by simp) x
  have dg := (contDiff_gradient hφ).differentiable (by simp) x
  have h1 : ∀ i, fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, gradient φ y⟫) x (b i) =
      Real.exp (-U x) * (⟪b i, fderiv ℝ (gradient φ) x (b i)⟫ - fderiv ℝ U x (b i) * ⟪b i, gradient φ x⟫) := fun i => by
    have h2 : HasFDerivAt (fun y => ⟪b i, gradient φ y⟫) ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient φ) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x dg.hasFDerivAt
    have h3 : HasFDerivAt (fun y => Real.exp (-U y)) (Real.exp (-U x) • -fderiv ℝ U x) x := dU.hasFDerivAt.neg.exp
    have h5 : fderiv ℝ (fun y => Real.exp (-U y) * ⟪b i, gradient φ y⟫) x = _ := (h3.mul h2).fderiv
    rw [h5]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have h4 : fderiv ℝ U x (gradient φ x) = ∑ i, fderiv ℝ U x (b i) * ⟪b i, gradient φ x⟫ := by
    conv_lhs => rw [← b.sum_repr (gradient φ x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, b.repr_apply_apply, mul_comm]
  rw [divF, score, divergence, LinearMap.trace_eq_sum_inner _ b, h4, ← Finset.sum_sub_distrib]
  simp only [h1, ← Finset.mul_sum]
  rw [← mul_assoc, neg_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', neg_one_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem score_zero (U : V → ℝ) (x : V) : score U (fun _ => 0) x = 0 := by simp [score, divergence]

section eval
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : Lp V 2 P}

theorem coeFn_compL_law (hG : lawOf G = p) {F : V → V} (hF : MemLp F 2 p.meas) : compL F G =ᵐ[P] fun w => F (G w) :=
  coeFn_compL (memLp_comp_of_le (law_le_of_eq hG) hF)

theorem compL_congr (hG : lawOf G = p) {F F' : V → V} (hF : MemLp F 2 p.meas) (h : F =ᵐ[p.meas] F') : compL F G = compL F' G := by
  have hm := measurePreserving_lawOf G
  rw [hG] at hm
  refine Lp.ext ?_
  filter_upwards [coeFn_compL_law hG hF, coeFn_compL_law hG (hF.ae_eq h), hm.quasiMeasurePreserving.ae h] with w w1 w2 w3
  rw [w1, w2, w3]

theorem norm_compL_toLp_sub_le (hG : lawOf G = p) (E E' : Lp V 2 p.meas) : ‖compL E G - compL E' G‖ ≤ ‖E - E'‖ := by
  have h := norm_compL_sub_le (by norm_num) (law_le_of_eq hG) (Lp.memLp E) (Lp.memLp E')
  have e : ∫ x, ‖E x - E' x‖ ^ 2 ∂p.meas = ‖E - E'‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae ((Lp.coeFn_sub E E').mono fun x hx => by simp only [hx, Pi.sub_apply])
  rwa [e, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one, one_mul] at h

theorem norm_compL_toLp_le (hG : lawOf G = p) (E : Lp V 2 p.meas) : ‖compL E G‖ ≤ ‖E‖ := by
  have h := norm_compL_toLp_sub_le hG E 0
  have h0 : compL (0 : Lp V 2 p.meas) G = 0 := by
    have hm := measurePreserving_lawOf G
    rw [hG] at hm
    refine Lp.ext ?_
    filter_upwards [coeFn_compL_law hG (Lp.memLp (0 : Lp V 2 p.meas)), hm.quasiMeasurePreserving.ae (Lp.coeFn_zero V 2 p.meas), Lp.coeFn_zero V 2 P] with w w1 w2 w3
    rw [w1, w2, w3]; rfl
  rwa [h0, sub_zero, sub_zero] at h

end eval

/-- the property of the linearized operator on test gradients -/
def IsLinearization (ε : Coeff) (p : PTwo V) (U : V → ℝ) (A : GradientFields p →L[ℝ] GradientFields p) : Prop :=
  ∀ (φ : V → ℝ) (hφ : IsTest φ), ∃ u : V → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
    (∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = score U (gradient φ) x) ∧
    (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (avg ε p u) x

variable {A : GradientFields p →L[ℝ] GradientFields p}

/-- the estimate for a test gradient -/
theorem exists_drift_expansion_test (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) {φ : V → ℝ} (hφ : IsTest φ) {η : ℝ}
    (hη : 0 < η) : ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G Z : Lp V 2 P),
      lawOf G = p → ‖drift ε p Z - δ • compL (A (hφ.field p)).toLp G‖ ≤ 3 * linLip ε m * ‖Z - (G + δ • compL (gradient φ) G)‖ + η * |δ| := by
  have hε := ε.2
  have hp := hU.isStronglyLogConcave
  have hG := hp.hasGaussianMoment hm
  have hc0 := linLip_nonneg (ε := ε) hm
  obtain ⟨u, hu, hu0, hus, hAu⟩ := hA φ hφ
  obtain ⟨a1, a2, -⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG hu
  obtain ⟨b1, b2, -⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG a1
  have iu : Integrable u p.meas := hu.integrable (by norm_num)
  have a0 : ∫ x, avg ε p u x ∂p.meas = 0 := (integral_avg iu).2.trans hu0
  have sH := contDiff_gradient hφ.1
  have cH := hasCompactSupport_gradient hφ.2
  -- the equations of the cross plan
  have n1 : MemLp (fun x => 0 - avg ε p u x) 2 p.meas := (MemLp.zero' (p := 2)).sub a1
  have g1 : ∀ x, avg ε p (fun x => 0 - avg ε p u x) x = -avg ε p (avg ε p u) x := fun x => by
    rw [avg_sub hG MemLp.zero' a1]; simp [avg]
  have G1 : ∀ x, gradient (avg ε p fun x => 0 - avg ε p u x) x = -gradient (avg ε p (avg ε p u)) x := fun x => by
    rw [gradient_avg_sub hG MemLp.zero' a1]
    have : avg ε p (fun _ => (0 : ℝ)) = fun _ => 0 := funext fun x => by simp [avg]
    rw [this]; simp [gradient]
  obtain ⟨δ₁, hδ₁, D₁⟩ := exists_condMean_expansion (ε := ε) hm hU (J := fun _ => 0) sH cH contDiff_const HasCompactSupport.zero hu n1 hu0
    (by simp only [zero_sub, integral_neg, a0, neg_zero]) (hus.mono fun x hx => by rw [g1, ← hx]; ring)
    (ae_of_all _ fun x => by rw [score_zero]; ring) (by positivity : 0 < η / 2)
  -- the equations of the self plan
  have n2 : MemLp (fun x => u x - avg ε p u x) 2 p.meas := hu.sub a1
  have e2 : ∀ᵐ x ∂p.meas, (u x - avg ε p u x) + avg ε p (fun x => u x - avg ε p u x) x = score U (gradient φ) x := hus.mono fun x hx => by
    rw [avg_sub hG hu a1, ← hx]; ring
  have n20 : ∫ x, (u x - avg ε p u x) ∂p.meas = 0 := by rw [integral_sub iu (integral_avg iu).1, hu0, a0, sub_zero]
  obtain ⟨δ₂, hδ₂, D₂⟩ := exists_condMean_expansion (ε := ε) hm hU sH cH sH cH n2 n2 n20 n20 e2 e2 (by positivity : 0 < η / 2)
  refine ⟨min δ₁ δ₂, by positivity, fun δ hδ {Ω} _ {P} _ G Z hGp => ?_⟩
  have mφ : MemLp (gradient φ) 2 p.meas := hφ.memLp p
  set X : Lp V 2 P := G + δ • compL (gradient φ) G with hXdef
  have hX : X =ᵐ[P] fun w => G w + δ • gradient φ (G w) := by
    filter_upwards [Lp.coeFn_add G (δ • compL (gradient φ) G), Lp.coeFn_smul δ (compL (gradient φ) G), coeFn_compL_law hGp mφ] with w w1 w2 w3
    rw [hXdef, w1, Pi.add_apply, w2, Pi.smul_apply, w3]
  have q1 := D₁ δ (hδ.trans (min_le_left _ _)) G X G Z p hGp hX (ae_of_all _ fun w => by simp)
  have q2 := D₂ δ (hδ.trans (min_le_right _ _)) G X X Z (lawOf Z) hGp hX hX
  rw [hGp, dist_self, add_zero] at q1
  have q3 := mul_le_mul_of_nonneg_left (dist_lawOf_le Z X) hc0
  -- the difference of the two limits
  have m1 : MemLp (gradient (avg ε p fun x => 0 - avg ε p u x)) 2 p.meas := (integral_avg_sq_add_le (ε := ε) hm hp hG n1).2.1
  have m2 : MemLp (gradient (avg ε p fun x => u x - avg ε p u x)) 2 p.meas := (integral_avg_sq_add_le (ε := ε) hm hp hG n2).2.1
  have hmG := measurePreserving_lawOf G
  rw [hGp] at hmG
  have e3 : (δ * ε.1) • compL (gradient (avg ε p fun x => 0 - avg ε p u x)) G - (δ * ε.1) • compL (gradient (avg ε p fun x => u x - avg ε p u x)) G =
      δ • compL (A (hφ.field p)).toLp G := by
    rw [← smul_sub, mul_smul]
    congr 1
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul ε.1 (compL (gradient (avg ε p fun x => 0 - avg ε p u x)) G - compL (gradient (avg ε p fun x => u x - avg ε p u x)) G),
      Lp.coeFn_sub (compL (gradient (avg ε p fun x => 0 - avg ε p u x)) G) (compL (gradient (avg ε p fun x => u x - avg ε p u x)) G),
      coeFn_compL_law hGp m1, coeFn_compL_law hGp m2, coeFn_compL_law hGp (Lp.memLp (A (hφ.field p)).toLp), hmG.quasiMeasurePreserving.ae hAu] with w w1 w2 w3 w4 w5 w6
    rw [w1, Pi.smul_apply, w2, Pi.sub_apply, w3, w4, w5, w6, G1, gradient_avg_sub hG hu a1, neg_smul, ← smul_neg]
    congr 1; abel
  have e4 : drift ε p Z - δ • compL (A (hφ.field p)).toLp G =
      (condMeanLp ε p Z - compL (condMean ε p p) Z - (δ * ε.1) • compL (gradient (avg ε p fun x => 0 - avg ε p u x)) G) -
        (condMeanLp ε (lawOf Z) Z - compL (condMean ε p p) Z - (δ * ε.1) • compL (gradient (avg ε p fun x => u x - avg ε p u x)) G) := by
    rw [← e3, drift]; abel
  rw [e4]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- the estimate passes to nearby fields -/
theorem drift_estimate_of_near {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G Z : Lp V 2 P} (hG : lawOf G = p)
    {J E : GradientFields p} {δ c η θ : ℝ} (hc : 0 ≤ c) (hn : ‖E - J‖ ≤ θ)
    (h : ‖drift ε p Z - δ • compL (A J).toLp G‖ ≤ c * ‖Z - (G + δ • compL J.toLp G)‖ + η * |δ|) :
    ‖drift ε p Z - δ • compL (A E).toLp G‖ ≤ c * ‖Z - (G + δ • compL E.toLp G)‖ + (η + (c + ‖A‖) * θ) * |δ| := by
  have h2 : ‖compL E.toLp G - compL J.toLp G‖ ≤ θ := (norm_compL_toLp_sub_le hG _ _).trans hn
  have h3 : ‖compL (A E).toLp G - compL (A J).toLp G‖ ≤ ‖A‖ * θ := by
    refine (norm_compL_toLp_sub_le hG _ _).trans ?_
    change ‖A E - A J‖ ≤ _
    rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have h4 : ‖Z - (G + δ • compL J.toLp G)‖ ≤ ‖Z - (G + δ • compL E.toLp G)‖ + |δ| * θ := by
    have e : Z - (G + δ • compL J.toLp G) = (Z - (G + δ • compL E.toLp G)) + δ • (compL E.toLp G - compL J.toLp G) := by
      rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h5 : ‖drift ε p Z - δ • compL (A E).toLp G‖ ≤ ‖drift ε p Z - δ • compL (A J).toLp G‖ + |δ| * (‖A‖ * θ) := by
    have e : drift ε p Z - δ • compL (A E).toLp G = (drift ε p Z - δ • compL (A J).toLp G) -
        δ • (compL (A E).toLp G - compL (A J).toLp G) := by rw [smul_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h4 hc
  linarith

/-- **the derivative of the velocity**, for all fields of `𝒢_p` -/
theorem exists_drift_expansion (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) (J : GradientFields p) {η : ℝ}
    (hη : 0 < η) : ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G Z : Lp V 2 P),
      lawOf G = p → ‖drift ε p Z - δ • compL (A J).toLp G‖ ≤ 3 * linLip ε m * ‖Z - (G + δ • compL J.toLp G)‖ + η * |δ| := by
  have hc0 := linLip_nonneg (ε := ε) hm
  set θ := η / (2 * (3 * linLip ε m + ‖A‖ + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : (3 * linLip ε m + ‖A‖) * θ ≤ η / 2 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg A]
  obtain ⟨φ, hφ, hn⟩ := exists_test_near J hθ0
  obtain ⟨δ₀, h0, D⟩ := exists_drift_expansion_test hm hU hA hφ (by positivity : 0 < η / 2)
  refine ⟨δ₀, h0, fun δ hδ {Ω} _ {P} _ G Z hG => ?_⟩
  have h1 := D δ hδ G Z hG
  rw [compL_congr hG (hφ.memLp p) (hφ.coeFn_field p).symm] at h1
  refine (drift_estimate_of_near hG (by positivity) hn.le h1).trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) _)
  linarith

end SGF.Lin
