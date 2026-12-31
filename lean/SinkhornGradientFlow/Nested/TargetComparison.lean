module
public import SinkhornGradientFlow.Nested.TargetScore
public import SinkhornGradientFlow.GaussianTarget.SelfEntropy

/-! # N115 (point), l. 4993, together with (static), and the steps of its proof, l. 5021–5040 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ} {m L : ℝ}

/-- l. 5021–5027: (HR) for `(q,p)` and for `(p,p)` -/
theorem sinkhornDiv_split_target (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hKL : klDiv p.meas γ.meas ≠ ⊤) (q : PTwo (E d)) :
    sinkhornDiv ε q p / ε.1 = (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q + selfExcess ε ρ p - (klDiv p.meas γ.meas).toReal ∧
    sinkhornDiv ε q p / ε.1 = (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q -
      ((crossEntropy ε ρ p p).toReal + (klDiv p.meas γ.meas).toReal) / 2 ∧
    sinkhornDiv ε q p / ε.1 ≤ (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q := by
  have hε := ε.2
  have a1 := (crossEntropy_spec (q := q) hγ hρ hKL).2.2
  have a2 := (crossEntropy_spec (q := p) hγ hρ hKL).2.2
  have e1 : sinkhornDiv ε q p / ε.1 =
      (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q + selfExcess ε ρ p - (klDiv p.meas γ.meas).toReal := by
    rw [sinkhornDiv_eq_payoff, selfExcess, selfExcess]
    field_simp
    linarith
  have e2 : 2 * selfExcess ε ρ p = (klDiv p.meas γ.meas).toReal - (crossEntropy ε ρ p p).toReal := by
    rw [selfExcess]
    field_simp
    linarith
  have e3 : sinkhornDiv ε q p / ε.1 = (crossEntropy ε ρ q p).toReal + selfExcess ε ρ q -
      ((crossEntropy ε ρ p p).toReal + (klDiv p.meas γ.meas).toReal) / 2 := by rw [e1]; linarith
  refine ⟨e1, e3, e3.trans_le ?_⟩
  have := ENNReal.toReal_nonneg (a := crossEntropy ε ρ p p)
  have := ENNReal.toReal_nonneg (a := klDiv p.meas γ.meas)
  linarith

/-- (cross-score) for the target `p = e^v γ`, l. 5030–5034: the density of the row at `x` with respect to `P(x,·)` and its score
`ε ∂_i log = ρ_iy_i - g_i(y) + εψ_i(y)` -/
theorem cross_score_target {v : E d → ℝ} (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hv : ContDiff ℝ 2 v) (hv' : ∀ y, HasGradientAt v (relScore β U y) y)
    (hpv : p.meas = γ.meas.withDensity fun y => ENNReal.ofReal (Real.exp (v y))) {q : PTwo (E d)} {f g : E d → ℝ}
    (h : IsDualPair ε q p f g) :
    ∃ r : E d → E d → ℝ, (∀ x, ContDiff ℝ 1 (r x)) ∧ (∀ x y, 0 < r x y) ∧
      (∀ᵐ x ∂q.meas, rowLaw ε p g x = (gaussRow ε ρ x).withDensity fun y => ENNReal.ofReal (r x y)) ∧
      ∀ x y i, ε.1 * fderiv ℝ (fun y => Real.log (r x y)) y (EuclideanSpace.single i 1) =
        ρ i * y i - condMean ε p q y i + ε.1 * relScore β U y i := by
  have hε := ε.2
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have hme : Measurable fun y => ENNReal.ofReal (Real.exp (v y)) := hv.continuous.rexp.measurable.ennreal_ofReal
  have hγp : γ.meas ≪ p.meas := by
    rw [hpv]
    exact withDensity_absolutelyContinuous' hme.aemeasurable (ae_of_all _ fun y => by simp [Real.exp_pos])
  have hac : (volume : Measure (E d)) ≪ p.meas := (hγ ▸ volume_absolutelyContinuous_gaussian hβ).trans hγp
  have hζ := h.contDiff_rightPot hac
  have hg : ContDiff ℝ 1 (gaussPot ε ρ : E d → ℝ) := contDiff_gaussPot.of_le (by simp)
  have hζ1 : ContDiff ℝ 1 (rightPot ε q f) := hζ.of_le (by simp)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  refine ⟨fun x y => Real.exp ((gaussPot ε ρ x + gaussPot ε ρ y - f x - rightPot ε q f y) / ε.1 + v y), fun x => by fun_prop,
    fun x y => Real.exp_pos _, ?_, fun x y i => ?_⟩
  · have hgm : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
    have hζm := hζ1.continuous.measurable
    have hvm := hv1.continuous.measurable
    filter_upwards [h.ae_rowLaw_eq] with x hx
    have hgm' := h.measurable_right
    rw [hx, gausskernel hρ, ← hγ, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    conv_lhs => rw [hpv]
    rw [← withDensity_mul _ hme (by fun_prop)]
    refine withDensity_congr_ae ?_
    filter_upwards [hγp.ae_le h.ae_eq_rightPot] with y hy
    rw [Pi.mul_apply, Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add, hy]
    congr 2; ring
  · have h1 : (fun y => Real.log (Real.exp ((gaussPot ε ρ x + gaussPot ε ρ y - f x - rightPot ε q f y) / ε.1 + v y))) =
        fun y => ε.1⁻¹ * (gaussPot ε ρ y - rightPot ε q f y) + (gaussPot ε ρ x - f x) / ε.1 + v y := by
      funext y; rw [Real.log_exp]; ring
    have h2 : HasFDerivAt (gaussPot ε ρ) (fderiv ℝ (gaussPot ε ρ) y) y := (hg.differentiable (by simp) y).hasFDerivAt
    have h3 := ((((h2.sub (h.hasFDerivAt_rightPot hac y)).const_mul ε.1⁻¹).add_const ((gaussPot ε ρ x - f x) / ε.1)).add
      (hv' y).hasFDerivAt).fderiv
    have h4 : InnerProductSpace.toDual ℝ (E d) (relScore β U y) (EuclideanSpace.single i 1) = relScore β U y i := by
      rw [InnerProductSpace.toDual_apply_apply, ← EuclideanSpace.basisFun_apply, inner_basisFun]
    rw [h1]
    refine (congrArg (fun T : E d →L[ℝ] ℝ => ε.1 * T (EuclideanSpace.single i 1)) h3).trans ?_
    simp only [smul_apply, _root_.sub_apply, _root_.add_apply, smul_eq_mul, h4]
    rw [fderiv_gaussPot, innerSL_apply_apply, ← EuclideanSpace.basisFun_apply, inner_basisFun]
    field_simp

/-- l. 5036–5040: `ε ℋ(q,p) ≤ (1/2) ∑ ρ_i E|L_i(Y) + (ε/2)ψ_i(Y)|² ≤ ∑ ρ_i (D_{c,i} + (ε²/4)J_i)` -/
theorem crossEntropy_target_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    crossEntropy ε ρ q p ≠ ⊤ ∧
    ε.1 * (crossEntropy ε ρ q p).toReal ≤
      2⁻¹ * ∑ i, ρ i * ∫ y, ((ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas ∧
    2⁻¹ * ∑ i, ρ i * ∫ y, ((ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas ≤
      ∑ i, ρ i * (crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) (relScore β U) +
        ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas) := by
  have hε := ε.2
  have hβ0 : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  obtain ⟨γ, hγ⟩ : ∃ γ : PTwo (E d), γ.meas = multivariateGaussian 0 (Matrix.diagonal β) := exists_gaussian_PTwo β
  obtain ⟨⟨v, hv, hv', hpv⟩, -, hKL⟩ := exists_relative_potential hm hmL hU h1 h2 hp hβ0 hγ
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  obtain ⟨r, c1, c2, c3, c4⟩ := cross_score_target hγ hρ hv hv' hpv h
  have hBm := measurable_condMean ε p q
  have hRm (i : Fin d) : Measurable fun y => relScore β U y i := by
    have : Continuous (gradient U) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hU.continuous_fderiv (by norm_num))
    simp only [relScore_apply]
    have := this.measurable
    fun_prop
  have hB (i : Fin d) := memLp_inner_condMean ε p q (EuclideanSpace.basisFun (Fin d) ℝ i)
  simp only [inner_basisFun] at hB
  have hR (i : Fin d) := memLp_relScore (β := β) hm hmL hU h1 h2 p i
  have m1 (i : Fin d) : MemLp (fun y : E d => ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) 2 p.meas :=
    (((memLp_coord p i).const_mul (ρ i)).sub (hB i)).add ((hR i).const_mul _)
  have m2 (i : Fin d) : Integrable (fun y : E d =>
      ((ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) + ε.1 / 2 * relScore β U y i) ^ 2) p.meas :=
    ((m1 i).add ((hR i).const_mul _)).integrable_sq
  set I : Fin d → ℝ := fun i =>
    ∫ y, ((ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas with hI
  have hI0 (i) : 0 ≤ I i := integral_nonneg fun y => sq_nonneg _
  set F : Fin d → E d → ℝ≥0∞ := fun i y => ENNReal.ofReal ((ε.1⁻¹ * (ρ i * y i - condMean ε p q y i + ε.1 * relScore β U y i)) ^ 2) with hF
  have hFm (i) : Measurable (F i) := by
    have hBi : Measurable fun y => condMean ε p q y i := by fun_prop
    exact ((measurable_const.mul (((measurable_const.mul (by fun_prop)).sub hBi).add (measurable_const.mul (hRm i)))).pow_const 2).ennreal_ofReal
  have k1 : crossEntropy ε ρ q p = ∫⁻ x, klDiv (rowLaw ε p g x) (gaussRow ε ρ x) ∂q.meas := by
    rw [crossEntropy_eq, h.optimalPlan_eq_compProd]
    exact klDiv_compProd_right (μ := q.meas) (κ := rowKernel ε p h.measurable_right) (η := gaussRowKernel ε ρ)
  have k2 : ∀ᵐ x ∂q.meas, klDiv (rowLaw ε p g x) (gaussRow ε ρ x) ≤
      ENNReal.ofReal (1 / 2) * ∑ i, ENNReal.ofReal (ε.1 * ρ i) * ∫⁻ y, F i y ∂rowLaw ε p g x := by
    filter_upwards [c3, h.ae_isProbabilityMeasure_rowLaw] with x hx hx'
    have hint : ∫ y, r x y ∂gaussRow ε ρ x = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (c2 x y).le) (c1 x).continuous.aestronglyMeasurable,
        ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hx, measure_univ, ENNReal.toReal_one]
    have h3 := klDiv_withDensity_multivariateGaussian_diagonal_le (scalePoint ρ x) (b := fun i => ε.1 * ρ i)
      (fun i => mul_pos hε (hρ i).1) (c1 x) (c2 x) hint
    have h4 (i : Fin d) (y : E d) : fderiv ℝ (fun y => Real.log (r x y)) y (EuclideanSpace.single i 1) =
        ε.1⁻¹ * (ρ i * y i - condMean ε p q y i + ε.1 * relScore β U y i) := by rw [← c4 x y i]; field_simp
    simp only [h4] at h3
    rw [← gaussRow, ← hx] at h3
    exact h3
  have k3 (i) : ∫⁻ x, ∫⁻ y, F i y ∂rowLaw ε p g x ∂q.meas = ENNReal.ofReal (ε.1⁻¹ ^ 2 * I i) := by
    rw [h.lintegral_lintegral_rowLaw (hFm i), hI, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((m2 i).const_mul _) (ae_of_all _ fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [hF]; simp only [mul_pow]
    congr 3; ring
  have hκ (i) : Measurable fun x => ∫⁻ y, F i y ∂rowLaw ε p g x :=
    Measurable.lintegral_kernel (κ := rowKernel ε p h.measurable_right) (hFm i)
  have k4 : crossEntropy ε ρ q p ≤ ENNReal.ofReal (1 / 2) * ∑ i, ENNReal.ofReal (ε.1 * ρ i) * ENNReal.ofReal (ε.1⁻¹ ^ 2 * I i) := by
    rw [k1]
    refine (lintegral_mono_ae k2).trans_eq ?_
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => (hκ i).const_mul _),
      lintegral_finsetSum _ fun i _ => (hκ i).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (hκ i), k3]
  have k5 (i) : 0 ≤ ε.1 * ρ i * (ε.1⁻¹ ^ 2 * I i) := mul_nonneg (mul_pos hε (hρ i).1).le (mul_nonneg (by positivity) (hI0 i))
  simp only [← ENNReal.ofReal_mul (mul_pos hε (hρ _).1).le] at k4
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => k5 i, ← ENNReal.ofReal_mul (by norm_num)] at k4
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top k4, ?_, ?_⟩
  · have k6 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => k5 i)) k4
    refine (mul_le_mul_of_nonneg_left k6 hε.le).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ε.1 * (1 / 2 * (ε.1 * ρ i * (ε.1⁻¹ ^ 2 * I i))) = 2⁻¹ * (ρ i * I i)
    generalize I i = A
    have := hε.ne'
    field_simp
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(crossDefect_target hm hmL hU h1 h2 hp hβ q i (hρ i)).1]
    have k7 : I i ≤ 2 * ∫ y, (ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) ^ 2 ∂p.meas +
        2 * (ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((m1 i).integrable_sq.const_mul _) (((hR i).integrable_sq.const_mul _).const_mul _)]
      refine integral_mono (m2 i)
        (((m1 i).integrable_sq.const_mul _).add (((hR i).integrable_sq.const_mul _).const_mul _)) fun y => ?_
      nlinarith [sq_nonneg ((ρ i * y i - condMean ε p q y i + ε.1 / 2 * relScore β U y i) - ε.1 / 2 * relScore β U y i)]
    have := (hρ i).1
    nlinarith

/-- **(static) and (point)**, l. 4989–4993. The constants `ρ_i` solve `β_i(1-ρ_i²) = ερ_i`, `a_i = ρ_i + ρ_i⁻¹`,
`β_i = E Y_i²`, and `β_*` is the largest `β_i` -/
theorem target_comparison [NeZero d] (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let Ds i := selfDefect ε q (e i) (ρ i)
    let Dc i := crossDefect ε q p (e i) (ρ i) (relScore β U)
    let J i := ∫ y, relScore β U y i ^ 2 ∂p.meas
    (∀ i, Ds i + Dc i = β i - ∫ x, x i ^ 2 ∂q.meas - aCoeff (ρ i) * ∫ x, x i * velocity ε q p x i ∂q.meas + ε.1 ^ 2 / 4 * J i) ∧
    sinkhornDiv ε q p ≤ ∑ i, (β i / ε.1 * Ds i + ρ i * (Dc i + ε.1 ^ 2 / 4 * J i)) ∧
    ∀ βs, IsGreatest (range β) βs →
      ∑ i, (β i / ε.1 * Ds i + ρ i * (Dc i + ε.1 ^ 2 / 4 * J i)) ≤
        βs / ε.1 * defect ε q p e ρ (relScore β U) + ε.1 ^ 2 / 4 * relFisher β U p := by
  intro e Ds Dc J
  have hε := ε.2
  have hβ0 : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have hDs (i) : 0 ≤ Ds i := mul_nonneg (inv_nonneg.2 (hρ i).1.le) (integral_nonneg fun z => sq_nonneg _)
  have hDc (i) : 0 ≤ Dc i := integral_nonneg fun z => sq_nonneg _
  have hJ (i) : 0 ≤ J i := integral_nonneg fun z => sq_nonneg _
  refine ⟨fun i => defect_target hm hmL hU h1 h2 hp hβ q i (hρ i), ?_, fun βs hs => ?_⟩
  · obtain ⟨γ, hγ⟩ : ∃ γ : PTwo (E d), γ.meas = multivariateGaussian 0 (Matrix.diagonal β) := exists_gaussian_PTwo β
    obtain ⟨-, -, hKL⟩ := exists_relative_potential hm hmL hU h1 h2 hp hβ0 hγ
    obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
    obtain ⟨s1, s2⟩ := hf.self_entropy hρ hγ hβ0
    obtain ⟨-, c1, c2⟩ := crossEntropy_target_le hm hmL hU h1 h2 hp hβ hρ q
    have s3 := (sinkhornDiv_split_target hγ hρ hKL q).2.2
    rw [div_le_iff₀ hε] at s3
    have h6 : ∑ i, β i / ε.1 * Ds i = 1 / ε.1 * ∑ i, β i * Ds i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_add_distrib, h6]
    have s4 := s1.trans s2
    have c3 := c1.trans c2
    change sinkhornDiv ε q p ≤ 1 / ε.1 * ∑ i, β i * selfDefect ε q (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) +
      ∑ i, ρ i * (crossDefect ε q p (EuclideanSpace.basisFun (Fin d) ℝ i) (ρ i) (relScore β U) +
        ε.1 ^ 2 / 4 * ∫ y, relScore β U y i ^ 2 ∂p.meas)
    linarith
  · rw [defect, relFisher, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨r0, r1, r2⟩ := hρ i
    have a1 : β i ≤ βs := hs.2 (mem_range_self i)
    have a2 : ρ i ≤ βs / ε.1 := by
      rw [le_div_iff₀ hε]
      nlinarith [mul_pos (hβ0 i) (pow_pos r0 2)]
    have a3 : β i / ε.1 ≤ βs / ε.1 := by gcongr
    have b1 := mul_le_mul_of_nonneg_right a3 (hDs i)
    have b2 := mul_le_mul_of_nonneg_right a2 (hDc i)
    have b3 : ρ i * (ε.1 ^ 2 / 4 * J i) ≤ ε.1 ^ 2 / 4 * J i := mul_le_of_le_one_left (mul_nonneg (by positivity) (hJ i)) r1.le
    change β i / ε.1 * Ds i + ρ i * (Dc i + ε.1 ^ 2 / 4 * J i) ≤ βs / ε.1 * (Ds i + Dc i) + ε.1 ^ 2 / 4 * J i
    linarith

end SGF
