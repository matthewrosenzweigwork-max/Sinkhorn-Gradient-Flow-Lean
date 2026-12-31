module
public import SinkhornGradientFlow.Flow.UpperRate
public import SinkhornGradientFlow.Flow.Travel
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # The steps of the upper bound (N103), l. 4573–4600, and the whole chain (travel) (N104), l. 4610 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ε : Coeff} {p : PTwo V}

/-- l. 4574–4576 -/
theorem mul_integral_sq_le_klDiv {q γ : PTwo V} {b : ℝ} (hi : Integrable (fun x => Real.exp (b * ‖x‖ ^ 2)) γ.meas)
    (hKL : klDiv q.meas γ.meas ≠ ⊤) :
    b * ∫ x, ‖x‖ ^ 2 ∂q.meas ≤ (klDiv q.meas γ.meas).toReal + Real.log (∫ x, Real.exp (b * ‖x‖ ^ 2) ∂γ.meas) := by
  have h := (ENNReal.ofReal_le_iff_le_toReal hKL).1 (ofReal_integral_sub_log_integral_exp_le_klDiv (q.integrable_sq.const_mul b) hi)
  rw [integral_const_mul] at h
  linarith

/-- (travel) with its middle terms, l. 4610 -/
theorem IsCharacteristicCurve.travel {X : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve (fun _ => ε) p X) {t : ℝ} (ht : 0 ≤ t) :
    dist (lawOf (X t)) (lawOf (X 0)) ^ 2 ≤ ‖X t - X 0‖ ^ 2 ∧
    ‖X t - X 0‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖drift ε p (X s)‖ ^ 2 ∧
    ∫ s in (0 : ℝ)..t, ‖drift ε p (X s)‖ ^ 2 = sinkhornDiv ε (lawOf (X 0)) p - sinkhornDiv ε (lawOf (X t)) p := by
  refine ⟨pow_le_pow_left₀ dist_nonneg (dist_lawOf_le (X t) (X 0)) 2, ?_, hX.integral_norm_drift_sq ht⟩
  rw [hX.eq_add_integral ht, add_sub_cancel_left]
  exact norm_integral_sq_le ht ((hX.continuousOn_drift continuous_const).mono Icc_subset_Ici_self)

/-- the law `r_t`, l. 4582–4586 -/
theorem exists_duhamel_law (ε : Coeff) (hp : HasGaussianMoment p.meas) : ∃ b > 0, ∃ C : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Lp V 2 P),
      IsCharacteristicCurve (fun _ => ε) p X → ∀ t ≥ 0,
        ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(lawOf (X t - Real.exp (-t) • X 0)).meas ≤ ENNReal.ofReal C ∧
        dist (lawOf (X t)) (lawOf (X t - Real.exp (-t) • X 0)) ≤ Real.exp (-t) * ‖X 0‖ := by
  obtain ⟨b, hb, hb', hsb⟩ := exists_sourceBound_ne_top ε hp
  refine ⟨b, hb, (sourceBound ε p b).toReal, fun Ω _ P _ X hX t ht => ⟨?_, ?_⟩⟩
  · rw [ENNReal.ofReal_toReal hsb]
    exact mem_expBall_iff_lawOf.1 (hX.sub_exp_smul_mem hb hb' ht)
  · refine (dist_lawOf_le _ _).trans_eq ?_
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
end general

section gaussian
variable {d : ℕ} {ε : Coeff} {γ : PTwo (E d)} {m : E d} {S : Matrix (Fin d) (Fin d) ℝ}

/-- the restriction `b < 1/(2β_*)` of l. 4573 -/
theorem integrable_exp_sq_gaussian (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian m S) {β b : ℝ}
    (hβ : IsGreatest (spectrum ℝ S) β) (hb2 : b < 1 / (2 * β)) :
    Integrable (fun x : E d => Real.exp (b * ‖x‖ ^ 2)) γ.meas := by
  have hA := hS.isHermitian
  have hev (i : Fin d) : hA.eigenvalues i ≤ β := hβ.2 (by rw [hA.spectrum_real_eq_range_eigenvalues]; exact mem_range_self i)
  have hβ0 : 0 < β := by
    have := hβ.1; rw [hA.spectrum_real_eq_range_eigenvalues] at this
    obtain ⟨i, rfl⟩ := this; exact hS.eigenvalues_pos i
  have hv (v : E d) : 1 / β * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
    set w := S⁻¹.toEuclideanLin v with hw
    have e : S.toEuclideanLin w = v := by
      rw [hw]; ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit)]
    set B := hA.eigenvectorBasis with hB
    have hB1 (i : Fin d) : ⟪B i, v⟫ = hA.eigenvalues i * ⟪B i, w⟫ := by
      have h1 := (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) (B i) w
      rw [e] at h1
      have h2 : S.toEuclideanLin (B i) = hA.eigenvalues i • B i := by
        ext j; have := congrFun (hA.mulVec_eigenvectorBasis i) j; simpa [Matrix.toLpLin_apply] using this
      rw [← h1, h2, inner_smul_left]; simp
    have h3 : ‖v‖ ^ 2 = ∑ i, (hA.eigenvalues i * ⟪B i, w⟫) ^ 2 := by
      rw [← B.sum_sq_norm_inner_right v]
      exact Finset.sum_congr rfl fun i _ => by rw [hB1, Real.norm_eq_abs, sq_abs]
    have h4 : ⟪v, w⟫ = ∑ i, hA.eigenvalues i * ⟪B i, w⟫ ^ 2 := by
      rw [← B.sum_inner_mul_inner v w]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm, hB1]; ring
    rw [h3, h4, one_div, inv_mul_le_iff₀ hβ0, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hS.eigenvalues_pos i
    have h5 := mul_le_mul_of_nonneg_right (hev i) (mul_nonneg this.le (sq_nonneg ⟪B i, w⟫))
    calc _ = hA.eigenvalues i * (hA.eigenvalues i * ⟪B i, w⟫ ^ 2) := by ring
      _ ≤ _ := h5
  obtain ⟨U, -, hU, hpU⟩ := (isStronglyLogConcave_gaussian hS hγ hv).exists_strongConvexOn
  have := Port.StrongConvexOn.integrable_exp_mul_sq_norm_gibbsMeasure hU (c := b) (by
    rwa [show 1 / β / 2 = 1 / (2 * β) by field_simp])
  rwa [Port.gibbsMeasure_def, ← hpU] at this

variable [NeZero d]
/-- l. 4588–4594: `S_ε(r_t,γ) ≤ C/t` -/
theorem duhamel_law_sinkhornDiv_le (ε : Coeff) (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian m S) (M : ℝ) :
    ∃ b > 0, ∃ C : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Lp (E d) 2 P),
      IsCharacteristicCurve (fun _ => ε) γ X → klDiv (lawOf (X 0)).meas γ.meas ≤ ENNReal.ofReal M →
      ‖X 0‖ ≤ C ∧ ∀ t ≥ 2,
        ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(lawOf (X t - Real.exp (-t) • X 0)).meas ≤ ENNReal.ofReal C ∧
        sinkhornDiv ε (lawOf (X t - Real.exp (-t) • X 0)) γ ≤ C / t := by
  obtain ⟨κ, hκ, hκγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  have hp := hκγ.hasGaussianMoment hκ
  obtain ⟨β, hβ0, hβ⟩ := exists_isGreatest_spectrum hS
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isCorrelation ε hβ0
  obtain ⟨c, hc, B, hr⟩ := exists_duhamel_law ε hp
  have hε := ε.2
  have hρ0 := hρ.pos
  set B' := max B 0 with hB'
  have hB0 : 0 ≤ B' := le_max_right _ _
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  set K := β / ε.1 * (ε.1 + ρ * β) * M' with hK
  have hK0 : 0 ≤ K := by positivity
  set g := √(∫ x, ‖x‖ ^ 2 ∂γ.meas) with hg
  set a := g + √(2 / κ * M') with ha
  have ha0 : 0 ≤ a := by positivity
  set A := 2 * √(B' / c) + a + g with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨c, hc, a + B' + (K + A * a), fun Ω _ P _ X hX hKL => ?_⟩
  have hq : IsFlow (fun _ => ε) γ fun t => lawOf (X t) := ⟨Ω, _, P, _, X, hX, fun _ _ => rfl⟩
  have hKL' : klDiv (lawOf (X 0)).meas γ.meas ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hKLr : (klDiv (lawOf (X 0)).meas γ.meas).toReal ≤ M' :=
    ENNReal.toReal_le_of_le_ofReal hM0 (hKL.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have h0 : ‖X 0‖ ≤ a := by
    have : ‖X 0‖ = √(∫ x, ‖x‖ ^ 2 ∂(lawOf (X 0)).meas) := by rw [← norm_sq_eq_integral_lawOf, Real.sqrt_sq (norm_nonneg _)]
    rw [this]
    refine (sqrt_integral_sq_le_add_dist (lawOf (X 0)) γ).trans (add_le_add_right ?_ _)
    exact Real.le_sqrt_of_sq_le ((hκγ.dist_sq_le hκ hKL').trans (by gcongr))
  refine ⟨h0.trans (by nlinarith [mul_nonneg hA0 ha0]), fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨hr1, hr2⟩ := hr Ω P X hX t ht0.le
  set r := lawOf (X t - Real.exp (-t) • X 0) with hrd
  have hr1' : ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂r.meas ≤ ENNReal.ofReal B' :=
    hr1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  refine ⟨hr1'.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hA0 ha0])), ?_⟩
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he2 : Real.exp (-t) ≤ 1 / t := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le ht0 (by linarith [Real.add_one_le_exp t])
  have hr3 : dist (lawOf (X t)) r ≤ Real.exp (-t) * a := hr2.trans (by gcongr)
  have hr4 : √(∫ x, ‖x‖ ^ 2 ∂r.meas) ≤ √(B' / c) := Real.sqrt_le_sqrt (integral_norm_sq_le_of_lintegral_exp hc hB0 hr1')
  have hr5 : √(∫ x, ‖x‖ ^ 2 ∂(lawOf (X t)).meas) ≤ √(B' / c) + a := by
    refine (sqrt_integral_sq_le_add_dist (lawOf (X t)) r).trans (add_le_add hr4 (hr3.trans ?_))
    exact mul_le_of_le_one_left ha0 he1
  have hS1 : sinkhornDiv ε (lawOf (X t)) γ ≤ K / t := by
    rw [le_div_iff₀ ht0, mul_comm]
    exact ((gaussian_time_integral hS hγ hβ hρ hq hKL').2.2.1 t ht0).trans
      (mul_le_mul_of_nonneg_left hKLr (by positivity))
  have h1 := (abs_le.1 (abs_sinkhornDiv_sub_le ε r (lawOf (X t)) γ)).2
  have h2 : (√(∫ y, ‖y‖ ^ 2 ∂r.meas) + √(∫ y, ‖y‖ ^ 2 ∂(lawOf (X t)).meas) + √(∫ y, ‖y‖ ^ 2 ∂γ.meas)) * dist r (lawOf (X t)) ≤
      A * (1 / t * a) := by
    rw [dist_comm]
    refine mul_le_mul (by linarith) (hr3.trans (by gcongr)) dist_nonneg hA0
  have h3 : (K + A * a) / t = K / t + A * (1 / t * a) := by ring
  have h4 : (K + A * a) / t ≤ (a + B' + (K + A * a)) / t := div_le_div_of_nonneg_right (by linarith) ht0.le
  linarith

/-- l. 4595–4600, before the choice of `R` -/
theorem dist_sq_gaussian_le (ε : Coeff) (hS : S.PosDef) (hγ : γ.meas = multivariateGaussian m S) (M : ℝ) : ∃ C : ℝ, ∀ q, IsFlow (fun _ => ε) γ q →
      klDiv (q 0).meas γ.meas ≤ ENNReal.ofReal M → ∀ t ≥ 2, ∀ R ≥ 1,
      dist (q t) γ ^ 2 ≤ C * Real.exp (-2 * t) + C / R ^ 2 + C * Real.exp (C * R ^ 2) / √t := by
  obtain ⟨κ, hκ, hκγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  obtain ⟨b, hb, C, hr⟩ := duhamel_law_sinkhornDiv_le ε hS hγ M
  obtain ⟨a, ha, hi⟩ := hκγ.hasGaussianMoment hκ
  set c := min a b with hc
  have hc0 : 0 < c := lt_min ha hb
  have hmono {s : ℝ} (hs : c ≤ s) (μ : Measure (E d)) : ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * ‖x‖ ^ 2)) ∂μ := lintegral_mono fun x => by gcongr
  set G := ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) ∂γ.meas with hG
  have hGt : G ≠ ⊤ := by
    have := hi.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)] at this
    exact this.ne
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  obtain ⟨C₀, hC₀⟩ := fourier_inverse d ε c (C' + G.toReal) hc0
  set D := max C₀ 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set F := 2 * C' ^ 2 + 2 * D * C' with hF
  have hDF : D ≤ F := by rw [hF]; nlinarith [sq_nonneg C']
  refine ⟨F, fun q hq hKL t ht R hR => ?_⟩
  obtain ⟨Ω, _, P, _, X, hX, hXq⟩ := hq
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  rw [hXq 0 le_rfl] at hKL
  rw [hXq t ht0.le]
  obtain ⟨h0, h1⟩ := hr Ω P X hX hKL
  obtain ⟨h2, h3⟩ := h1 t ht
  set r := lawOf (X t - Real.exp (-t) • X 0) with hrd
  have h4 : dist (lawOf (X t)) r ≤ Real.exp (-t) * C' := by
    refine (dist_lawOf_le _ _).trans ?_
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr; exact h0.trans (le_max_left _ _)
  have h5 : ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂(r.meas + γ.meas) ≤ ENNReal.ofReal (C' + G.toReal) := by
    rw [lintegral_add_measure, ENNReal.ofReal_add (by linarith) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hGt]
    exact add_le_add ((hmono (min_le_right _ _) _).trans (h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))) (hmono (min_le_left _ _) _)
  have h6 : dist r γ ^ 2 ≤ D / R ^ 2 + D * Real.exp (D * R ^ 2) * (C' / √t) := by
    have hs : √(sinkhornDiv ε r γ) ≤ C' / √t := by
      have : C / t ≤ (C' / √t) ^ 2 := by
        rw [div_pow, Real.sq_sqrt ht0.le]
        gcongr
        exact (le_max_left C 1).trans (by nlinarith)
      exact Real.sqrt_le_iff.2 ⟨by positivity, h3.trans this⟩
    refine (hC₀ r γ h5 R hR).trans ?_
    have : C₀ ≤ D := le_max_left _ _
    gcongr
  have h7 : dist (lawOf (X t)) γ ^ 2 ≤ 2 * dist (lawOf (X t)) r ^ 2 + 2 * dist r γ ^ 2 := by
    have h8 := dist_triangle (lawOf (X t)) r γ
    have h9 := pow_le_pow_left₀ dist_nonneg h8 2
    nlinarith [sq_nonneg (dist (lawOf (X t)) r - dist r γ)]
  have h8 : dist (lawOf (X t)) r ^ 2 ≤ C' ^ 2 * Real.exp (-2 * t) := by
    refine (pow_le_pow_left₀ dist_nonneg h4 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul, mul_comm]; congr 2; push_cast; ring
  have b1 : 2 * (C' ^ 2 * Real.exp (-2 * t)) ≤ F * Real.exp (-2 * t) := by
    rw [← mul_assoc]; gcongr; rw [hF]; nlinarith
  have b2 : 2 * (D / R ^ 2) ≤ F / R ^ 2 := by
    rw [← mul_div_assoc]; gcongr; rw [hF]; nlinarith [sq_nonneg C']
  have b3 : 2 * (D * Real.exp (D * R ^ 2) * (C' / √t)) ≤ F * Real.exp (F * R ^ 2) / √t := by
    calc _ = 2 * D * C' * Real.exp (D * R ^ 2) / √t := by ring
      _ ≤ _ := by gcongr; rw [hF]; nlinarith [sq_nonneg C']
  linarith
end gaussian

end SGF
