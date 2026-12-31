module
public import SinkhornGradientFlow.Flow.RowCov
public import SinkhornGradientFlow.Flow.Energy

/-! # The mean divergence of the velocity

Continuity in `W₂` (lines 3326–3332 of the manuscript) and the trace identity (trace) at a stationary measure
(line 3193). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p s : PTwo V}

theorem norm_condMeanLp_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ε : Coeff)
    (ν : PTwo V) (X : Lp V 2 P) : ‖condMeanLp ε ν X‖ ^ 2 = ∫ x, ‖condMean ε (lawOf X) ν x‖ ^ 2 ∂(lawOf X).meas := by
  rw [norm_sq_eq_integral, lawOf_meas, integral_map (Lp.stronglyMeasurable X).measurable.aemeasurable
    ((measurable_condMean ε (lawOf X) ν).norm.pow_const 2).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_condMeanLp ε ν X] with w hw
  rw [hw]

/-- the second moment is continuous in `W₂` -/
theorem continuous_integral_norm_sq : Continuous fun q : PTwo V => ∫ x, ‖x‖ ^ 2 ∂q.meas := by
  have h : Continuous fun q : PTwo V => √(∫ x, ‖x‖ ^ 2 ∂q.meas) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun q q' => ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have h1 := sqrt_integral_sq_le_add_dist q q'
    have h2 := sqrt_integral_sq_le_add_dist q' q
    rw [dist_comm] at h2
    constructor <;> linarith
  exact (h.pow 2).congr fun q => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- the second moment of the conditional mean is continuous in `W₂`, jointly in the law and the target -/
theorem continuous_integral_norm_condMean_sq (ε : Coeff) {ν : PTwo V → PTwo V} (hν : Continuous ν) :
    Continuous fun q : PTwo V => ∫ x, ‖condMean ε q (ν q) x‖ ^ 2 ∂q.meas := by
  suffices h : Continuous fun q : PTwo V => √(∫ x, ‖condMean ε q (ν q) x‖ ^ 2 ∂q.meas) from
    (h.pow 2).congr fun q => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  -- couple every law optimally to the limit
  choose π hπ X X' _ _ _ hX hX' hd using fun q : PTwo V => exists_isCoupling_norm_eq_dist q₀ q
  choose π₂ hπ₂ Y Y' _ _ _ hY hY' hd' using fun q : PTwo V => exists_isCoupling_norm_eq_dist (ν q₀) (ν q)
  have dX : Tendsto (fun q => ‖X q - X' q‖) (𝓝 q₀) (𝓝 0) := by
    simp only [hd]
    simpa using (tendsto_const_nhds (x := q₀)).dist (tendsto_id (x := 𝓝 q₀))
  have dY : Tendsto (fun q => ‖Y q - Y' q‖) (𝓝 q₀) (𝓝 0) := by
    simp only [hd']
    simpa using (tendsto_const_nhds (x := ν q₀)).dist (hν.tendsto q₀)
  have h := tendsto_eLpNorm_condMean_sub (l₁ := π) (l₂ := π₂) (tendsto_const_nhds (x := ε) (f := 𝓝 q₀)) hX hY dX dY
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h2
  have n1 : √(∫ x, ‖condMean ε q (ν q) x‖ ^ 2 ∂q.meas) = ‖condMeanLp ε (ν q) (X' q)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (condMeanLp ε (ν q) (X' q))), norm_condMeanLp_sq, hX']
  have n2 : √(∫ x, ‖condMean ε q₀ (ν q₀) x‖ ^ 2 ∂q₀.meas) = ‖condMeanLp ε (ν q₀) (X q)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (condMeanLp ε (ν q₀) (X q))), norm_condMeanLp_sq, hX]
  change dist (√(∫ x, ‖condMean ε q (ν q) x‖ ^ 2 ∂q.meas)) (√(∫ x, ‖condMean ε q₀ (ν q₀) x‖ ^ 2 ∂q₀.meas)) ≤ _
  rw [n1, n2, dist_comm, Real.dist_eq, Function.comp_apply]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (condMeanLp ε (ν q₀) (X q)) (condMeanLp ε (ν q) (X' q)), coeFn_condMeanLp ε (ν q₀) (X q),
    coeFn_condMeanLp ε (ν q) (X' q)] with w w1 w2 w3
  rw [w1, Pi.sub_apply, w2, w3, hX, hX', hY']

/-- **the mean divergence is continuous in `W₂`** -/
theorem continuous_integral_divergence (ε : Coeff) (hp : HasGaussianMoment p.meas) :
    Continuous fun q : PTwo V => ∫ x, divergence (velocity ε q p) x ∂q.meas := by
  have e : (fun q : PTwo V => ∫ x, divergence (velocity ε q p) x ∂q.meas) = fun q => ε.1⁻¹ *
      ((∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖condMean ε q p x‖ ^ 2 ∂q.meas) -
        (∫ x, ‖x‖ ^ 2 ∂q.meas - ∫ x, ‖condMean ε q q x‖ ^ 2 ∂q.meas)) := funext fun q => by
    rw [← (integral_divergence_velocity ε q hp).2, inv_mul_cancel_left₀ ε.2.ne']
  rw [e]
  exact ((continuous_const.sub (continuous_integral_norm_condMean_sq ε continuous_const)).sub
    (continuous_integral_norm_sq.sub (continuous_integral_norm_condMean_sq ε continuous_id))).const_mul _

/-- the conditional mean has the mean of the target -/
theorem integral_condMean (ε : Coeff) (q ν : PTwo V) : ∫ x, condMean ε q ν x ∂q.meas = ∫ y, y ∂ν.meas := by
  have hπ := isCoupling_optimalPlan ε q ν
  have : IsProbabilityMeasure (optimalPlan ε q ν) := hπ.isProbabilityMeasure
  have hm : MeasurableSpace.comap (Prod.fst : V × V → V) inferInstance ≤ (inferInstance : MeasurableSpace (V × V)) :=
    measurable_fst.comap_le
  have h1 : ∫ z, z.2 ∂optimalPlan ε q ν = ∫ y, y ∂ν.meas := by
    rw [← hπ.measurePreserving_snd.map_eq,
      integral_map measurable_snd.aemeasurable (f := fun y : V => y) aestronglyMeasurable_id]
  have h2 : ∫ z, condMean ε q ν z.1 ∂optimalPlan ε q ν = ∫ x, condMean ε q ν x ∂q.meas := by
    conv_rhs => rw [← hπ.measurePreserving_fst.map_eq]
    rw [integral_map measurable_fst.aemeasurable (measurable_condMean ε q ν).aestronglyMeasurable]
  rw [← h2, ← h1, ← integral_condExp hm (f := (Prod.snd : V × V → V))]
  exact (integral_congr_ae (condExp_snd_optimalPlan ε q ν)).symm

theorem totalVar_eq (q : PTwo V) : totalVar q = ∫ x, ‖x‖ ^ 2 ∂q.meas - ‖∫ x, x ∂q.meas‖ ^ 2 := by
  have hi : Integrable (fun x : V => x) q.meas := q.memLp_id.integrable (by norm_num)
  have i2 : Integrable (fun x : V => ‖x‖ ^ 2) q.meas := q.memLp_id.integrable_norm_pow two_ne_zero
  set c := ∫ x, x ∂q.meas
  have i3 : Integrable (fun x : V => 2 * ⟪x, c⟫) q.meas := (hi.inner_const c).const_mul 2
  have i4 : Integrable (fun x : V => ‖x‖ ^ 2 - 2 * ⟪x, c⟫) q.meas := i2.sub i3
  have h : ∫ x, ⟪x, c⟫ ∂q.meas = ‖c‖ ^ 2 := by
    simp only [real_inner_comm c]
    rw [integral_inner hi, real_inner_self_eq_norm_sq]
  rw [totalVar]
  simp only [norm_sub_sq_real]
  rw [integral_add i4 (integrable_const _), integral_sub i2 i3, integral_const_mul, h]
  simp
  ring

/-- **(trace)**: at a stationary measure the mean divergence is the difference of the total variances -/
theorem IsStationary.integral_divergence_eq (hp : HasGaussianMoment p.meas) (hs : IsStationary ε s p) :
    ε.1 * ∫ x, divergence (velocity ε s p) x ∂s.meas = totalVar p - totalVar s := by
  have h0 : ∀ᵐ x ∂s.meas, condMean ε s p x = condMean ε s s x := by
    filter_upwards [(isStationary_iff ε hp).1 hs] with x hx using sub_eq_zero.1 hx
  have h1 : ∫ x, ‖condMean ε s p x‖ ^ 2 ∂s.meas = ∫ x, ‖condMean ε s s x‖ ^ 2 ∂s.meas :=
    integral_congr_ae (h0.mono fun x hx => by simp only [hx])
  have h2 : ∫ y, y ∂p.meas = ∫ y, y ∂s.meas := by
    rw [← integral_condMean ε s p, ← integral_condMean ε s s]
    exact integral_congr_ae h0
  rw [(integral_divergence_velocity ε s hp).2, totalVar_eq, totalVar_eq, h1, h2]
  ring

/-- total covariance for the rows, in the direction `v` -/
theorem integral_inner_fderiv_condMean (ε : Coeff) (hν : HasGaussianMoment ν.meas ∨ ν = q) (v : V) :
    Integrable (fun x => ⟪v, fderiv ℝ (condMean ε q ν) x v⟫) q.meas ∧
      ε.1 * ∫ x, ⟪v, fderiv ℝ (condMean ε q ν) x v⟫ ∂q.meas =
        ∫ y, ⟪v, y⟫ ^ 2 ∂ν.meas - ∫ x, ⟪v, condMean ε q ν x⟫ ^ 2 ∂q.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have hε := ε.2
  have hF : Measurable fun z : V × V => ENNReal.ofReal (⟪v, z.2⟫ ^ 2) := by fun_prop
  have hG : Measurable fun y : V => ENNReal.ofReal (⟪v, y⟫ ^ 2) := by fun_prop
  set u : V → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (⟪v, y⟫ ^ 2) ∂(rowLaw ε ν g x) with hu
  have hum : Measurable u := hF.lintegral_kernel_prod_right' (κ := rowKernel ε ν h.measurable_right)
  have hi : Integrable (fun y : V => ⟪v, y⟫ ^ 2) ν.meas := (ν.memLp_id.const_inner v).integrable_sq
  have hui : ∫⁻ x, u x ∂q.meas = ENNReal.ofReal (∫ y, ⟪v, y⟫ ^ 2 ∂ν.meas) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ← (isCoupling_optimalPlan ε q ν).measurePreserving_snd.lintegral_comp hG, ← h.lintegral_lintegral_rowLaw_prod hF]
  have hur (x : V) : ∫ y, ⟪v, y⟫ ^ 2 ∂(rowLaw ε ν g x) = (u x).toReal := by
    simp only [hu]
    rw [← ofReal_integral_eq_lintegral_ofReal (h.memLp_inner_rowLaw hν x v).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hfin : ∫⁻ x, u x ∂q.meas ≠ ⊤ := by rw [hui]; exact ENNReal.ofReal_ne_top
  have i1 : Integrable (fun x => (u x).toReal) q.meas := integrable_toReal_of_lintegral_ne_top hum.aemeasurable hfin
  have i2 : Integrable (fun x => ⟪v, condMean ε q ν x⟫ ^ 2) q.meas := ((memLp_condMean ε q ν).const_inner v).integrable_sq
  have e' : (fun x => ⟪v, fderiv ℝ (condMean ε q ν) x v⟫) =
      fun x => ε.1⁻¹ * ((u x).toReal - ⟪v, condMean ε q ν x⟫ ^ 2) := funext fun x => by
    have := h.isProbabilityMeasure_rowLaw hν x
    have hm := h.memLp_inner_rowLaw hν x v
    have hm' : Integrable (fun y : V => y) (rowLaw ε ν g x) := (h.memLp_id_rowLaw hν x).integrable (by norm_num)
    rw [← hur, h.condMean_eq, ← integral_inner hm', eq_inv_mul_iff_mul_eq₀ hε.ne',
      h.inner_fderiv_condMean hν x v, variance_eq_sub hm]
    rfl
  refine ⟨e' ▸ (i1.sub i2).const_mul _, ?_⟩
  rw [e', integral_const_mul, mul_inv_cancel_left₀ hε.ne', integral_sub i1 i2,
    integral_toReal hum.aemeasurable (ae_lt_top hum hfin), hui,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- **(trace)** before taking the trace, as an identity of quadratic forms (N064) -/
theorem IsStationary.integral_inner_fderiv_velocity_eq (hp : HasGaussianMoment p.meas) (hs : IsStationary ε s p) (v : V) :
    ε.1 * ∫ x, ⟪v, fderiv ℝ (velocity ε s p) x v⟫ ∂s.meas =
      variance (fun y => ⟪v, y⟫) p.meas - variance (fun x => ⟪v, x⟫) s.meas := by
  obtain ⟨i1, e1⟩ := integral_inner_fderiv_condMean (q := s) (ν := p) ε (Or.inl hp) v
  obtain ⟨i2, e2⟩ := integral_inner_fderiv_condMean (q := s) (ν := s) ε (Or.inr rfl) v
  have e : (fun x => ⟪v, fderiv ℝ (velocity ε s p) x v⟫) =
      fun x => ⟪v, fderiv ℝ (condMean ε s p) x v⟫ - ⟪v, fderiv ℝ (condMean ε s s) x v⟫ := funext fun x => by
    have : fderiv ℝ (velocity ε s p) x = fderiv ℝ (condMean ε s p) x - fderiv ℝ (condMean ε s s) x :=
      fderiv_sub (SGF.analyticOnNhd_condMean _ (Or.inl hp) x (mem_univ _)).differentiableAt
        (SGF.analyticOnNhd_condMean _ (Or.inr rfl) x (mem_univ _)).differentiableAt
    rw [this, ← inner_sub_right]
    rfl
  have h0 : ∀ᵐ x ∂s.meas, condMean ε s p x = condMean ε s s x := by
    filter_upwards [(isStationary_iff ε hp).1 hs] with x hx using sub_eq_zero.1 hx
  have h1 : ∫ x, ⟪v, condMean ε s p x⟫ ^ 2 ∂s.meas = ∫ x, ⟪v, condMean ε s s x⟫ ^ 2 ∂s.meas :=
    integral_congr_ae (h0.mono fun x hx => by simp only [hx])
  have h2 : ∫ y, y ∂p.meas = ∫ y, y ∂s.meas := by
    rw [← integral_condMean ε s p, ← integral_condMean ε s s]
    exact integral_congr_ae h0
  have hvar (q : PTwo V) : variance (fun y => ⟪v, y⟫) q.meas = ∫ y, ⟪v, y⟫ ^ 2 ∂q.meas - ⟪v, ∫ y, y ∂q.meas⟫ ^ 2 := by
    rw [variance_eq_sub (q.memLp_id.const_inner v), ← integral_inner (q.memLp_id.integrable (by norm_num))]
    rfl
  rw [e, integral_sub i1 i2, mul_sub, e1, e2, hvar, hvar, h1, h2]
  ring

end SGF
