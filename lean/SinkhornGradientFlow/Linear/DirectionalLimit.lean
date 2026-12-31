module
public import SinkhornGradientFlow.Linear.ConditionalDerivative
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Flow.Laws

/-! # (conditional-derivative) and (directional)

The derivative of the conditional means under displacements of both marginals (l. 5345–5412), with the projection `𝖯 D` of the text, and the
derivative of the velocity on the space of labels (l. 5456–5475). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {H J : V → V} {w₁ w₂ : V → ℝ}

/-- functions of the first label are orthogonal to functions with vanishing conditional means -/
theorem integral_fst_mul_eq_zero {f g : V → ℝ} (h : IsDualPair ε p p f g) {r : V × V → ℝ} (hr : MemLp r 2 (optimalPlan ε p p)) {a : V → ℝ}
    (ha : MemLp a 2 p.meas) (h0 : ∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) :
    Integrable (fun z => a z.1 * r z) (optimalPlan ε p p) ∧ ∫ z, a z.1 * r z ∂(optimalPlan ε p p) = 0 := by
  have hfst : MeasurePreserving Prod.fst (optimalPlan ε p p) p.meas := ⟨measurable_fst, (isCoupling_optimalPlan ε p p).fst_eq⟩
  have hi : Integrable (fun z => a z.1 * r z) (optimalPlan ε p p) := (ha.comp_measurePreserving hfst).integrable_mul hr
  refine ⟨hi, ?_⟩
  rw [h.optimalPlan_eq_compProd] at hi ⊢
  rw [Measure.integral_compProd hi]
  refine (integral_congr_ae (h0.mono fun x hx => ?_)).trans (integral_zero _ _)
  change ∫ y, a x * r (x, y) ∂(rowLaw ε p g x) = 0
  rw [integral_const_mul, hx, mul_zero]

theorem measurePreserving_swap_selfPlan (ε : Coeff) (p : PTwo V) : MeasurePreserving Prod.swap (optimalPlan ε p p) (optimalPlan ε p p) := by
  have h := isDualPair_selfPot ε p
  have hs : Measurable fun z : V × V => (⟪z.1, z.2⟫ - selfPot ε p z.1 - selfPot ε p z.2) / ε.1 := by
    have := continuous_selfPot ε p; fun_prop
  have h1 := measurePreserving_swap_expPlan (l₁ := p.meas) (l₂ := p.meas) hs
  have e : (fun z : V × V => (⟪z.swap.1, z.swap.2⟫ - selfPot ε p z.swap.1 - selfPot ε p z.swap.2) / ε.1) =
      fun z : V × V => (⟪z.1, z.2⟫ - selfPot ε p z.1 - selfPot ε p z.2) / ε.1 := funext fun z => by
    simp only [Prod.fst_swap, Prod.snd_swap]; rw [real_inner_comm]; congr 1; ring
  rw [e] at h1
  rw [h.optimalPlan_eq]; exact h1

theorem ofReal_bound {e : ℝ≥0∞} (he : 0 < e) : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (2 * η) ≤ e := by
  by_cases h : e = ⊤
  · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
  · exact ⟨e.toReal / 2, by have := ENNReal.toReal_pos he.ne' h; positivity, by rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal h]⟩

theorem memLp_displaced (p : PTwo V) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (δ : ℝ) : MemLp (fun x => x + δ • H x) 2 p.meas :=
  p.memLp_id.add ((hH.continuous.memLp_of_hasCompactSupport hHc).const_smul δ)

/-- the expansion on the label space `(V, p)` -/
theorem exists_displaced_expansion (hm : 0 < m) (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (h₁ : MemLp w₁ 2 p.meas) (h₂ : MemLp w₂ 2 p.meas)
    (h₁0 : ∫ x, w₁ x ∂p.meas = 0) (h₂0 : ∫ x, w₂ x ∂p.meas = 0) (e₁ : ∀ᵐ x ∂p.meas, w₁ x + avg ε p w₂ x = score U H x)
    (e₂ : ∀ᵐ x ∂p.meas, w₂ x + avg ε p w₁ x = score U J x) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) → ν.meas = p.meas.map (fun x => x + δ • J x) →
      eLpNorm (fun x => condMean ε q ν (x + δ • H x) - condMean ε p p x -
        δ • (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x)) 2 p.meas ≤ ENNReal.ofReal (2 * η * |δ|) := by
  have hsl := hU.isStronglyLogConcave
  have hG := hsl.hasGaussianMoment hm
  obtain ⟨δ₀, h0, D⟩ := exists_condMean_expansion (ε := ε) hm hU hH hHc hJ hJc h₁ h₂ h₁0 h₂0 e₁ e₂ hη
  obtain ⟨δ₁, h1, D'⟩ := exists_field_expansion (contDiff_selfMean ε p) hH hHc hη
  refine ⟨min δ₀ δ₁, by positivity, fun δ hδ q ν hq hν => ?_⟩
  have mX := memLp_displaced p hH hHc δ
  have mY := memLp_displaced p hJ hJc δ
  set X : Lp V 2 p.meas := mX.toLp with hX
  set Y : Lp V 2 p.meas := mY.toLp with hY
  have lX : lawOf X = q := PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr mX.coeFn_toLp).trans hq.symm))
  have lY : lawOf Y = ν := PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr mY.coeFn_toLp).trans hν.symm))
  have gX : X =ᵐ[p.meas] fun w => idLp p w + δ • H (idLp p w) := by
    filter_upwards [mX.coeFn_toLp, coeFn_idLp p] with x x1 x2; rw [hX, x1, x2]
  have gY : Y =ᵐ[p.meas] fun w => idLp p w + δ • J (idLp p w) := by
    filter_upwards [mY.coeFn_toLp, coeFn_idLp p] with x x1 x2; rw [hY, x1, x2]
  have main := D δ (hδ.trans (min_le_left _ _)) (idLp p) X Y X ν (lawOf_idLp p) gX gY
  rw [sub_self, norm_zero, lY, dist_self, add_zero, mul_zero, zero_add] at main
  have mg : MemLp (gradient (avg ε p w₂)) 2 p.meas := (integral_avg_sq_add_le (ε := ε) hm hsl hG h₂).2.1
  set W := condMeanLp ε ν X - compL (condMean ε p p) X - (δ * ε.1) • compL (gradient (avg ε p w₂)) (idLp p) with hW
  let R : V → V := fun x => condMean ε p p (x + δ • H x) - condMean ε p p x - δ • fderiv ℝ (condMean ε p p) x (H x)
  have hR : eLpNorm R 2 p.meas ≤ ENNReal.ofReal (η * |δ|) := by
    have cR : Continuous R := by
      have c1 := continuous_selfMean ε p
      have c2 : Continuous (fderiv ℝ (condMean ε p p)) := (contDiff_selfMean ε p).continuous_fderiv (by simp)
      have c3 := hH.continuous
      have c4 : Continuous fun x => fderiv ℝ (condMean ε p p) x (H x) := c2.clm_apply c3
      fun_prop
    have h2 := eLpNorm_le_of_ae_bound (p := 2) (μ := p.meas) (f := R) (C := η * |δ|) cR.aestronglyMeasurable (ae_of_all _ fun x => D' δ (hδ.trans (min_le_right _ _)) x)
    simpa using h2
  have e : (fun x => condMean ε q ν (x + δ • H x) - condMean ε p p x - δ • (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x)) =ᵐ[p.meas] ⇑W + R := by
    filter_upwards [Lp.coeFn_sub (condMeanLp ε ν X - compL (condMean ε p p) X) ((δ * ε.1) • compL (gradient (avg ε p w₂)) (idLp p)),
      Lp.coeFn_sub (condMeanLp ε ν X) (compL (condMean ε p p) X), Lp.coeFn_smul (δ * ε.1) (compL (gradient (avg ε p w₂)) (idLp p)),
      coeFn_condMeanLp ε ν X, coeFn_compL (memLp_condMean_comp' (ε := ε) hm hsl X), coeFn_compL_law (lawOf_idLp p) mg, coeFn_idLp p, mX.coeFn_toLp]
      with x x1 x2 x3 x4 x5 x6 x7 x8
    rw [Pi.add_apply, hW, x1, Pi.sub_apply, x2, Pi.sub_apply, x3, Pi.smul_apply, x4, x5, x6, x7, lX, hX, x8, smul_add, mul_smul]
    simp only [R]
    abel
  rw [eLpNorm_congr_ae e]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  have hW2 : eLpNorm W 2 p.meas ≤ ENNReal.ofReal (η * |δ|) := by
    rw [eLpNorm_eq_ofReal]; exact ENNReal.ofReal_le_ofReal main
  refine (add_le_add hW2 hR).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **(conditional-derivative)**, l. 5345–5412. Let `T_δ(X)` be the conditional mean of `Y + δ J(Y)` given `X` under the optimal plan of the
displaced marginals. Then `(T_δ - B)/δ → P J + E[(Y - B(X)) 𝖯 D | X]` in `L²(p)`, where `D = (H(X)·Y + X·J(Y))/ε` and `Z = 𝖯 D` is the
orthogonal projection onto the functions with both conditional means zero. -/
theorem conditional_derivative (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {f g : V → ℝ} (hfg : IsDualPair ε p p f g)
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ Z : V × V → ℝ, MemLp Z 2 (optimalPlan ε p p) ∧
      (∀ᵐ x ∂p.meas, ∫ y, Z (x, y) ∂(rowLaw ε p g x) = 0) ∧ (∀ᵐ y ∂p.meas, ∫ x, Z (x, y) ∂(rowLaw ε p f y) = 0) ∧
      (∃ a b : V → ℝ, MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ ∀ z : V × V, (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) - Z z = a z.1 + b z.2) ∧
      (∀ r : V × V → ℝ, MemLp r 2 (optimalPlan ε p p) → (∀ᵐ x ∂p.meas, ∫ y, r (x, y) ∂(rowLaw ε p g x) = 0) →
        (∀ᵐ y ∂p.meas, ∫ x, r (x, y) ∂(rowLaw ε p f y) = 0) →
        ∫ z, ((ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) - Z z) * r z ∂(optimalPlan ε p p) = 0) ∧
      ∀ q ν : ℝ → PTwo V, (∀ δ, (q δ).meas = p.meas.map fun x => x + δ • H x) → (∀ δ, (ν δ).meas = p.meas.map fun x => x + δ • J x) →
        Tendsto (fun δ : ℝ => eLpNorm (fun x => δ⁻¹ • (condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x) -
          (∫ y, J y ∂(rowLaw ε p g x) + ∫ y, Z (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x))) 2 p.meas) (𝓝[≠] 0) (𝓝 0) := by
  have hε := ε.2
  obtain ⟨U, hU⟩ := exists_isPotential hm hp
  have hsl := hU.isStronglyLogConcave
  have hG := hsl.hasGaussianMoment hm
  obtain ⟨w₁, w₂, h₁, h₂, h₁0, h₂0, e₁, e₂⟩ := exists_marginal_solution (ε := ε) hm hmL hp (memLp_score hU hH hHc) (memLp_score hU hJ hJc)
    (integral_score hU hH hHc) (integral_score hU hJ hJc)
  have hfst : MeasurePreserving Prod.fst (optimalPlan ε p p) p.meas := ⟨measurable_fst, (isCoupling_optimalPlan ε p p).fst_eq⟩
  have hsnd : MeasurePreserving Prod.snd (optimalPlan ε p p) p.meas := ⟨measurable_snd, (isCoupling_optimalPlan ε p p).snd_eq⟩
  have ma := memLp_sideTerm (ε := ε) hU hH hHc h₁
  have mb := memLp_sideTerm (ε := ε) hU hJ hJc h₂
  have hab : ∀ z : V × V, (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) - centredPart ε p U H J w₁ w₂ z = sideTerm ε p U H w₁ z.1 + sideTerm ε p U J w₂ z.2 :=
    fun z => by rw [centredPart]; ring
  have hrow : ∀ {k l : V → ℝ}, IsDualPair ε p p k l → ∀ (F : V → ℝ) x, ∫ y, F y ∂(rowLaw ε p l x) = ∫ y, kern ε p x y * F y ∂p.meas := fun h F x => by
    rw [h.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot]; rfl
  have hrowV : ∀ (F : V → V) x, ∫ y, F y ∂(rowLaw ε p g x) = ∫ y, kern ε p x y • F y ∂p.meas := fun F x => by
    rw [hfg.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot]
  refine ⟨centredPart ε p U H J w₁ w₂, ?_, ?_, ?_, ⟨_, _, ma, mb, hab⟩, fun r hr r1 r2 => ?_, fun q ν hq hν => ?_⟩
  · -- square integrability
    have cH := hH.continuous
    have cJ := hJ.continuous
    obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous cH
    obtain ⟨N, hN⟩ := hJc.exists_bound_of_continuous cJ
    have k1 : MemLp (fun z : V × V => ⟪H z.1, z.2⟫) 2 (optimalPlan ε p p) := by
      refine (p.memLp_id.comp_measurePreserving hsnd).of_le_mul (c := M) (by fun_prop) (ae_of_all _ fun z => ?_)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    have k2 : MemLp (fun z : V × V => ⟪z.1, J z.2⟫) 2 (optimalPlan ε p p) := by
      refine (p.memLp_id.comp_measurePreserving hfst).of_le_mul (c := N) (by fun_prop) (ae_of_all _ fun z => ?_)
      exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _))).trans_eq (mul_comm _ _)
    exact (((k1.add k2).const_mul (ε.1)⁻¹).sub (ma.comp_measurePreserving hfst)).sub (mb.comp_measurePreserving hsnd)
  · simp only [hrow hfg]
    exact centredPart_centred hG hU hJ hJc h₂ e₁
  · simp only [centredPart_swap (ε := ε) (p := p) (U := U) H J w₁ w₂]
    simp only [hrow hfg.swap]
    exact centredPart_centred hG hU hH hHc h₁ e₂
  · -- orthogonality
    simp only [hab, add_mul]
    obtain ⟨i1, z1⟩ := integral_fst_mul_eq_zero hfg hr ma r1
    have hsw := measurePreserving_swap_selfPlan ε p
    obtain ⟨i2, z2⟩ := integral_fst_mul_eq_zero hfg.swap (hr.comp_measurePreserving hsw) mb r2
    have i2' : Integrable (fun z : V × V => sideTerm ε p U J w₂ z.2 * r z) (optimalPlan ε p p) := by
      have := (hsw.integrable_comp i2.aestronglyMeasurable).2 i2
      refine this.congr (ae_of_all _ fun z => ?_)
      simp [Function.comp_apply]
    have z2' : ∫ z : V × V, sideTerm ε p U J w₂ z.2 * r z ∂(optimalPlan ε p p) = 0 := by
      rw [← z2, ← hsw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
      exact integral_congr_ae (ae_of_all _ fun z => by simp [Function.comp_apply])
    rw [integral_add i1 i2', z1, z2', add_zero]
  · -- the limit
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    obtain ⟨η, hη, hηe⟩ := ofReal_bound he
    obtain ⟨δ₀, h0, D⟩ := exists_displaced_expansion (ε := ε) hm hU hH hHc hJ hJc h₁ h₂ h₁0 h₂0 e₁ e₂ hη
    have hnear : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), |δ| ≤ δ₀ := nhdsWithin_le_nhds (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) h0] with δ hδ
      rwa [Metric.mem_closedBall, dist_zero_right] at hδ)
    filter_upwards [hnear, self_mem_nhdsWithin] with δ hδ hδ0
    have h1 := D δ hδ (q δ) (ν δ) (hq δ) (hν δ)
    have e3 : (fun x => δ⁻¹ • (condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x) -
        (∫ y, J y ∂(rowLaw ε p g x) + ∫ y, centredPart ε p U H J w₁ w₂ (x, y) • (y - condMean ε p p x) ∂(rowLaw ε p g x))) =
        δ⁻¹ • fun x => condMean ε (q δ) (ν δ) (x + δ • H x) - condMean ε p p x -
          δ • (fderiv ℝ (condMean ε p p) x (H x) + ε.1 • gradient (avg ε p w₂) x) := funext fun x => by
      rw [Pi.smul_apply, hrowV, hrowV, limit_eq hG hU hJ hJc h₂ x]
      conv_rhs => rw [smul_sub, inv_smul_smul₀ hδ0]
    rw [e3, eLpNorm_const_smul]
    refine le_trans ?_ hηe
    refine (mul_le_mul_of_nonneg_left h1 zero_le).trans_eq ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
    congr 1
    have : |δ| ≠ 0 := abs_ne_zero.2 hδ0
    field_simp

/-- the derivative of the velocity, uniformly on compact sets of fields -/
theorem exists_drift_expansion_compact {A : GradientFields p →L[ℝ] GradientFields p} (hm : 0 < m) (hU : IsPotential m L p U)
    (hA : IsLinearization ε p U A) {𝒦 : Set (GradientFields p)} (hK : IsCompact 𝒦) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ E ∈ 𝒦, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G Z : Lp V 2 P),
      lawOf G = p → ‖drift ε p Z - δ • compL (A E).toLp G‖ ≤ 3 * linLip ε m * ‖Z - (G + δ • compL E.toLp G)‖ + η * |δ| := by
  have hc0 := linLip_nonneg (ε := ε) hm
  set θ := η / (2 * (3 * linLip ε m + ‖A‖ + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : (3 * linLip ε m + ‖A‖) * θ ≤ η / 2 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg A]
  obtain ⟨s, -, hs, hcov⟩ := hK.finite_cover_balls hθ0
  choose r hr D using fun J : GradientFields p => exists_drift_expansion hm hU hA J (by positivity : 0 < η / 2)
  have h2 : ∀ᶠ δ₀ in 𝓝[>] (0 : ℝ), ∀ J ∈ s, δ₀ ≤ r J :=
    (Filter.eventually_all_finite hs).2 fun J _ => nhdsWithin_le_nhds (Iic_mem_nhds (hr J))
  obtain ⟨δ₀, hle, h0⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨δ₀, h0, fun δ hδ E hE {Ω} _ {P} _ G Z hG => ?_⟩
  obtain ⟨J, hJ, hn⟩ := mem_iUnion₂.1 (hcov hE)
  rw [Metric.mem_ball, dist_eq_norm] at hn
  refine (drift_estimate_of_near hG (by positivity) hn.le (D J δ (hδ.trans (hle J hJ)) G Z hG)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) _)
  linarith

/-- **(directional)**, l. 5456–5475: `δ⁻¹ F_p(G + δ H(G)) → (A H)(G)` in `L²`, uniformly for `H` in a compact subset of `𝒢_p` (in particular of
the span of finitely many test gradients) and over all spaces of labels -/
theorem directional {A : GradientFields p →L[ℝ] GradientFields p} (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A)
    {𝒦 : Set (GradientFields p)} (hK : IsCompact 𝒦) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, δ ≠ 0 → |δ| ≤ δ₀ → ∀ E ∈ 𝒦, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G X : Lp V 2 P),
      lawOf G = p → X =ᵐ[P] (fun w => G w + δ • E.toLp (G w)) →
      eLpNorm (fun w => δ⁻¹ • velocity ε (lawOf X) p (X w) - (A E).toLp (G w)) 2 P ≤ ENNReal.ofReal η := by
  obtain ⟨δ₀, h0, D⟩ := exists_drift_expansion_compact (ε := ε) hm hU hA hK hη
  refine ⟨δ₀, h0, fun δ hδ0 hδ E hE {Ω} _ {P} _ G X hG hX => ?_⟩
  have h1 : X = G + δ • compL E.toLp G := by
    refine Lp.ext ?_
    filter_upwards [hX, Lp.coeFn_add G (δ • compL E.toLp G), Lp.coeFn_smul δ (compL E.toLp G), coeFn_compL_law hG (Lp.memLp E.toLp)] with w x1 x2 x3 x4
    rw [x1, x2, Pi.add_apply, x3, Pi.smul_apply, x4]
  have h2 := D δ hδ E hE G X hG
  rw [← h1, sub_self, norm_zero, mul_zero, zero_add] at h2
  have e : (fun w => δ⁻¹ • velocity ε (lawOf X) p (X w) - (A E).toLp (G w)) =ᵐ[P] (δ⁻¹ • (drift ε p X - δ • compL (A E).toLp G) : Lp V 2 P) := by
    filter_upwards [Lp.coeFn_smul δ⁻¹ (drift ε p X - δ • compL (A E).toLp G), Lp.coeFn_sub (drift ε p X) (δ • compL (A E).toLp G), coeFn_drift ε p X,
      Lp.coeFn_smul δ (compL (A E).toLp G), coeFn_compL_law hG (Lp.memLp (A E).toLp)] with w x1 x2 x3 x4 x5
    rw [x1, Pi.smul_apply, x2, Pi.sub_apply, x3, x4, Pi.smul_apply, x5, smul_sub, inv_smul_smul₀ hδ0]
  rw [eLpNorm_congr_ae e, eLpNorm_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 < |δ| := abs_pos.2 hδ0
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div, div_le_iff₀ h3]
  exact h2

/-- (directional) for one test gradient, as a limit -/
theorem tendsto_directional {A : GradientFields p →L[ℝ] GradientFields p} (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A)
    {φ : V → ℝ} (hφ : IsTest φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp V 2 P) (hG : lawOf G = p)
    (X : ℝ → Lp V 2 P) (hX : ∀ δ, X δ =ᵐ[P] fun w => G w + δ • gradient φ (G w)) :
    Tendsto (fun δ : ℝ => eLpNorm (fun w => δ⁻¹ • velocity ε (lawOf (X δ)) p (X δ w) - (A (hφ.field p)).toLp (G w)) 2 P) (𝓝[≠] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨η, hη, hηe⟩ := ofReal_bound he
  obtain ⟨δ₀, h0, D⟩ := directional (ε := ε) hm hU hA (isCompact_singleton (x := hφ.field p)) (by positivity : 0 < 2 * η)
  have hnear : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), |δ| ≤ δ₀ := nhdsWithin_le_nhds (by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) h0] with δ hδ
    rwa [Metric.mem_closedBall, dist_zero_right] at hδ)
  have hmG := measurePreserving_lawOf G
  rw [hG] at hmG
  filter_upwards [hnear, self_mem_nhdsWithin] with δ hδ hδ0
  refine (D δ hδ0 hδ _ (mem_singleton _) G (X δ) hG ?_).trans hηe
  filter_upwards [hX δ, hmG.quasiMeasurePreserving.ae (hφ.coeFn_field p)] with w x1 x2
  rw [x1, x2]

end SGF.Lin
