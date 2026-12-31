module
public import SinkhornGradientFlow.Flow.CrossRow
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import SinkhornGradientFlow.Plans.SelfPlan
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The divergence of the conditional mean

(rowcov) of the manuscript in the form used in Section 3.3: `ε D_x B_{q,ν}(x)` is the covariance of the row at `x`, so
`ε div B_{q,ν}(x)` is its total variance. Bounds for the divergence of the velocity (lines 3300–3312). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν p : PTwo V} {f g : V → ℝ} {m : ℝ}

namespace IsDualPair

theorem isProbabilityMeasure_rowLaw (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    IsProbabilityMeasure (rowLaw ε ν g x) := isProbabilityMeasure_tilted (h.rowFinite hν x).1

theorem integrable_exp_inner_rowLaw (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x t : V) :
    Integrable (fun y => Real.exp ⟪t, y⟫) (rowLaw ε ν g x) := by
  have hε := ε.2
  refine (integrable_tilted_iff (h.rowFinite hν x).1 _).2 ((h.rowFinite hν (x + ε.1 • t)).1.congr (ae_of_all _ fun y => ?_))
  simp only [smul_eq_mul, ← Real.exp_add, inner_add_left, real_inner_smul_left]
  congr 1
  field_simp
  ring

theorem integrableExpSet_eq_univ (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x v : V) :
    integrableExpSet (fun y => ⟪v, y⟫) (rowLaw ε ν g x) = univ := by
  refine eq_univ_of_forall fun t => ?_
  have := h.integrable_exp_inner_rowLaw hν x (t • v)
  simpa [integrableExpSet, real_inner_smul_left] using this

theorem memLp_inner_rowLaw (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x v : V) :
    MemLp (fun y => ⟪v, y⟫) 2 (rowLaw ε ν g x) := by
  have h1 := memLp_of_mem_interior_integrableExpSet (X := fun y => ⟪v, y⟫) (μ := rowLaw ε ν g x)
    (by rw [h.integrableExpSet_eq_univ hν, interior_univ]; trivial) 2
  exact_mod_cast h1

theorem memLp_id_rowLaw (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    MemLp (fun y : V => y) 2 (rowLaw ε ν g x) := by
  let b := stdOrthonormalBasis ℝ V
  have e : (fun y : V => y) = fun y => ∑ i, ⟪b i, y⟫ • b i := funext fun y => (b.sum_repr y).symm.trans (by
    simp [b.repr_apply_apply])
  rw [e]
  refine memLp_finsetSum _ fun i _ => ?_
  exact (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp_memLp' (h.memLp_inner_rowLaw hν x (b i))

/-- **(rowcov)** on the diagonal: the derivative of the conditional mean is the covariance of the row over `ε` -/
theorem inner_fderiv_condMean (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x v : V) :
    ε.1 * ⟪v, fderiv ℝ (condMean ε q ν) x v⟫ = variance (fun y => ⟪v, y⟫) (rowLaw ε ν g x) := by
  have hε := ε.2
  have hp := h.isProbabilityMeasure_rowLaw hν x
  set ρ := rowLaw ε ν g x with hρ
  set Z : V → ℝ := fun y => ⟪v, y⟫ with hZ
  have hint (t : ℝ) : t ∈ interior (integrableExpSet Z ρ) := by
    rw [h.integrableExpSet_eq_univ hν, interior_univ]; trivial
  -- the component of the mean along the line is a derivative of the cumulant generating function
  have h1 (r : ℝ) : ⟪v, condMean ε q ν (x + r • v)⟫ = deriv (cgf Z ρ) (ε.1⁻¹ * r) := by
    have e1 : rowLaw ε ν g (x + r • v) = ρ.tilted fun y => ε.1⁻¹ * r * Z y := by
      rw [rowLaw_eq_tilted (h.rowFinite hν x).1 (x + r • v)]
      congr 1; funext y
      rw [add_sub_cancel_left, smul_smul, real_inner_smul_left]
    have h2 : Integrable (fun y : V => y) (rowLaw ε ν g (x + r • v)) := by
      have := h.isProbabilityMeasure_rowLaw hν (x + r • v)
      exact (h.memLp_id_rowLaw hν _).integrable (by norm_num)
    rw [h.condMean_eq, ← integral_inner h2, e1]
    exact integral_tilted_mul_self (hint _)
  have hB : HasFDerivAt (condMean ε q ν) (fderiv ℝ (condMean ε q ν) x) x :=
    (SGF.analyticOnNhd_condMean ε hν x (mem_univ x)).differentiableAt.hasFDerivAt
  have d1 : HasDerivAt (fun r : ℝ => ⟪v, condMean ε q ν (x + r • v)⟫) ⟪v, fderiv ℝ (condMean ε q ν) x v⟫ 0 := by
    have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hB' : HasFDerivAt (condMean ε q ν) (fderiv ℝ (condMean ε q ν) x) (x + (0 : ℝ) • v) := by simpa using hB
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 (hB'.comp_hasDerivAt 0 hl)
  have hcgf : HasDerivAt (deriv (cgf Z ρ)) (variance Z ρ) 0 := by
    have h3 := variance_tilted_mul (hint 0)
    simp only [zero_mul, tilted_const', measure_univ, inv_one, one_smul] at h3
    rw [h3, iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticAt_cgf (hint 0)).deriv.differentiableAt.hasDerivAt
  have d2 : HasDerivAt (fun r : ℝ => deriv (cgf Z ρ) (ε.1⁻¹ * r)) (variance Z ρ * ε.1⁻¹) 0 := by
    have hl : HasDerivAt (fun r : ℝ => ε.1⁻¹ * r) ε.1⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε.1⁻¹
    have hcgf' : HasDerivAt (deriv (cgf Z ρ)) (variance Z ρ) (ε.1⁻¹ * 0) := by simpa using hcgf
    exact hcgf'.comp 0 hl
  have := (d1.congr_of_eventuallyEq (.of_forall fun r => (h1 r).symm)).unique d2
  rw [this]
  field_simp

/-- `ε div B_{q,ν}(x)` is the total variance of the row -/
theorem divergence_condMean (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    ε.1 * divergence (condMean ε q ν) x = ∫ y, ‖y‖ ^ 2 ∂(rowLaw ε ν g x) - ‖condMean ε q ν x‖ ^ 2 := by
  have hp := h.isProbabilityMeasure_rowLaw hν x
  let b := stdOrthonormalBasis ℝ V
  have h2 : Integrable (fun y : V => y) (rowLaw ε ν g x) := (h.memLp_id_rowLaw hν _).integrable (by norm_num)
  rw [divergence, LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]
  have e (i) : ε.1 * ⟪b i, (fderiv ℝ (condMean ε q ν) x).toLinearMap (b i)⟫ =
      ∫ y, ⟪b i, y⟫ ^ 2 ∂(rowLaw ε ν g x) - ⟪b i, condMean ε q ν x⟫ ^ 2 := by
    have := h.inner_fderiv_condMean hν x (b i)
    rw [ContinuousLinearMap.coe_coe, this, variance_eq_sub (h.memLp_inner_rowLaw hν x (b i)), h.condMean_eq,
      ← integral_inner h2]
    rfl
  simp only [e, Finset.sum_sub_distrib]
  rw [← integral_finsetSum _ fun i _ => (h.memLp_inner_rowLaw hν x (b i)).integrable_sq]
  have n (y : V) : ∑ i, ⟪b i, y⟫ ^ 2 = ‖y‖ ^ 2 := by
    have := b.sum_sq_norm_inner_right y
    simpa [Real.norm_eq_abs, sq_abs] using this
  simp only [n]

theorem divergence_condMean_nonneg (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    0 ≤ divergence (condMean ε q ν) x := by
  have hp := h.isProbabilityMeasure_rowLaw hν x
  let b := stdOrthonormalBasis ℝ V
  rw [divergence, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 := h.inner_fderiv_condMean hν x (b i)
  have h2 := variance_nonneg (fun y => ⟪b i, y⟫) (rowLaw ε ν g x)
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 ε.2

/-- the cross part: `ε div B_{q,p} ≤ d/m` -/
theorem divergence_condMean_cross_le (h : IsDualPair ε q p f g) (hp : IsStronglyLogConcave m p) (hm : 0 < m)
    (hp' : HasGaussianMoment p.meas) (x : V) :
    divergence (condMean ε q p) x ≤ Module.finrank ℝ V / (m * ε.1) := by
  have hε := ε.2
  let b := stdOrthonormalBasis ℝ V
  rw [divergence, LinearMap.trace_eq_sum_inner _ b]
  have h1 (i) : ⟪b i, (fderiv ℝ (condMean ε q p) x).toLinearMap (b i)⟫ ≤ 1 / (m * ε.1) := by
    have h2 := (h.inner_fderiv_condMean (Or.inl hp') x (b i)).le.trans (h.variance_inner_rowLaw_cross_le hp hm x (b i))
    rw [b.norm_eq_one, one_pow, mul_comm, ← le_div_iff₀ hε, div_div] at h2
    exact h2
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

end IsDualPair

/-- the total variances of the rows integrate to the defect in Jensen's inequality -/
theorem integral_divergence_condMean (ε : Coeff) (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    Integrable (divergence (condMean ε q ν)) q.meas ∧
      ε.1 * ∫ x, divergence (condMean ε q ν) x ∂q.meas =
        ∫ y, ‖y‖ ^ 2 ∂ν.meas - ∫ x, ‖condMean ε q ν x‖ ^ 2 ∂q.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have hε := ε.2
  have hF : Measurable fun z : V × V => ENNReal.ofReal (‖z.2‖ ^ 2) := by fun_prop
  have hG : Measurable fun y : V => ENNReal.ofReal (‖y‖ ^ 2) := by fun_prop
  set u : V → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(rowLaw ε ν g x) with hu
  have hum : Measurable u := hF.lintegral_kernel_prod_right' (κ := rowKernel ε ν h.measurable_right)
  have hi : Integrable (fun y : V => ‖y‖ ^ 2) ν.meas := ν.memLp_id.integrable_norm_pow two_ne_zero
  have hui : ∫⁻ x, u x ∂q.meas = ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂ν.meas) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ← (isCoupling_optimalPlan ε q ν).measurePreserving_snd.lintegral_comp hG, ← h.lintegral_lintegral_rowLaw_prod hF]
  have hue (x : V) : u x = ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂(rowLaw ε ν g x)) :=
    (ofReal_integral_eq_lintegral_ofReal ((h.memLp_id_rowLaw hν x).integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hur (x : V) : ∫ y, ‖y‖ ^ 2 ∂(rowLaw ε ν g x) = (u x).toReal := by
    rw [hue, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hfin : ∫⁻ x, u x ∂q.meas ≠ ⊤ := by rw [hui]; exact ENNReal.ofReal_ne_top
  have i1 : Integrable (fun x => (u x).toReal) q.meas := integrable_toReal_of_lintegral_ne_top hum.aemeasurable hfin
  have i2 : Integrable (fun x => ‖condMean ε q ν x‖ ^ 2) q.meas := (memLp_condMean ε q ν).integrable_norm_pow two_ne_zero
  have e (x : V) : divergence (condMean ε q ν) x = ε.1⁻¹ * ((u x).toReal - ‖condMean ε q ν x‖ ^ 2) := by
    rw [← hur, ← h.divergence_condMean hν x, inv_mul_cancel_left₀ hε.ne']
  have e' : divergence (condMean ε q ν) = fun x => ε.1⁻¹ * ((u x).toReal - ‖condMean ε q ν x‖ ^ 2) := funext e
  refine ⟨e' ▸ (i1.sub i2).const_mul _, ?_⟩
  rw [e', integral_const_mul, mul_inv_cancel_left₀ hε.ne', integral_sub i1 i2,
    integral_toReal hum.aemeasurable (ae_lt_top hum hfin), hui,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- `E |X - X'|² ≤ d ε` for the self plan, from the exponential bound (eq:subgauss) at zero -/
theorem integral_norm_sub_sq_self_le (ε : Coeff) (q : PTwo V) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε q q ≤ Module.finrank ℝ V * ε.1 := by
  have hε := ε.2
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hπ := isCoupling_optimalPlan ε q q
  have : IsProbabilityMeasure (optimalPlan ε q q) := hπ.isProbabilityMeasure
  set φ : ℝ → ℝ := fun a => (1 - 2 * a * ε.1) ^ (-d / 2) with hφ
  have hd : HasDerivAt φ (d * ε.1) 0 := by
    have h1 : HasDerivAt (fun a : ℝ => 1 - 2 * a * ε.1) (-(2 * ε.1)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ε.1).const_sub 1
      simpa using this
    have h2 := h1.rpow_const (p := -d / 2) (Or.inl (by norm_num))
    convert h2 using 1
    norm_num
    ring
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 1 / (2 * ε.1))] with a ha
  have hbd := lintegral_exp_sq_sub_le ε q ha.1 ha.2
  have hpos : 0 < 1 - 2 * a * ε.1 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * ε.1)).1 ha.2; linarith
  have hc : Continuous fun z : V × V => Real.exp (a * ‖z.1 - z.2‖ ^ 2) := by fun_prop
  have hi : Integrable (fun z : V × V => Real.exp (a * ‖z.1 - z.2‖ ^ 2)) (optimalPlan ε q q) :=
    (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (hbd.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbd
  have h1 : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε q q ≤
      ∫ z, a⁻¹ * (Real.exp (a * ‖z.1 - z.2‖ ^ 2) - 1) ∂optimalPlan ε q q := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hi.sub (integrable_const 1)).const_mul _)
      (ae_of_all _ fun z => ?_)
    have := Real.add_one_le_exp (a * ‖z.1 - z.2‖ ^ 2)
    simp only
    rw [← div_eq_inv_mul, le_div_iff₀ ha.1]
    linarith
  rw [integral_const_mul, integral_sub hi (integrable_const 1)] at h1
  refine h1.trans ?_
  have h0 : φ 0 = 1 := by simp [hφ]
  rw [slope_def_field, h0, sub_zero, div_eq_inv_mul]
  have := ha.1
  gcongr
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

/-- `ε ∫ div B_{q,q} dq ≤ d ε` (lines 3310–3321) -/
theorem integral_divergence_self_le (ε : Coeff) (q : PTwo V) :
    ∫ x, divergence (condMean ε q q) x ∂q.meas ≤ Module.finrank ℝ V := by
  obtain ⟨f, h⟩ := exists_isDualPair_self ε q
  have hε := ε.2
  have hν : HasGaussianMoment q.meas ∨ q = q := Or.inr rfl
  have hF : Measurable fun z : V × V => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by fun_prop
  -- pointwise: the total variance of the row is at most its mean squared distance to `x`
  have key (x : V) : ENNReal.ofReal (ε.1 * divergence (condMean ε q q) x) ≤
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ 2) ∂(rowLaw ε q f x) := by
    have := h.isProbabilityMeasure_rowLaw hν x
    have hm := h.memLp_id_rowLaw hν x
    have hi : Integrable (fun y : V => y) (rowLaw ε q f x) := hm.integrable (by norm_num)
    have i2 : Integrable (fun y : V => ‖y‖ ^ 2) (rowLaw ε q f x) := hm.integrable_norm_pow two_ne_zero
    have i3 : Integrable (fun y : V => ⟪x, y⟫) (rowLaw ε q f x) := hi.const_inner x
    have e (y : V) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have i4 : Integrable (fun y : V => ‖x‖ ^ 2 - 2 * ⟪x, y⟫) (rowLaw ε q f x) := (integrable_const _).sub (i3.const_mul 2)
    have i5 : Integrable (fun y : V => ‖x - y‖ ^ 2) (rowLaw ε q f x) := by simp only [e]; exact i4.add i2
    rw [← ofReal_integral_eq_lintegral_ofReal i5 (ae_of_all _ fun _ => sq_nonneg _), h.divergence_condMean hν x]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ y, ‖x - y‖ ^ 2 ∂(rowLaw ε q f x) =
        ‖x‖ ^ 2 - 2 * ⟪x, condMean ε q q x⟫ + ∫ y, ‖y‖ ^ 2 ∂(rowLaw ε q f x) := by
      simp only [e]
      rw [integral_add i4 i2, integral_sub (integrable_const _) (i3.const_mul 2), integral_const_mul, integral_inner hi,
        ← h.condMean_eq]
      simp
    rw [h1]
    have h2 := norm_sub_sq_real x (condMean ε q q x)
    nlinarith [sq_nonneg ‖x - condMean ε q q x‖]
  have h1 := lintegral_mono (μ := q.meas) key
  have hi5 : Integrable (fun z : V × V => ‖z.1 - z.2‖ ^ 2) (optimalPlan ε q q) := by
    have hπ := isCoupling_optimalPlan ε q q
    exact ((q.memLp_id.comp_measurePreserving hπ.measurePreserving_fst).sub
      (q.memLp_id.comp_measurePreserving hπ.measurePreserving_snd)).integrable_norm_pow two_ne_zero
  rw [h.lintegral_lintegral_rowLaw_prod hF, ← ofReal_integral_eq_lintegral_ofReal hi5 (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal ((integral_divergence_condMean ε hν).1.const_mul _)
      (ae_of_all _ fun x => mul_nonneg hε.le (h.divergence_condMean_nonneg hν x)), integral_const_mul,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)] at h1
  have h2 := h1.trans (integral_norm_sub_sq_self_le ε q)
  rw [mul_comm] at h2
  exact le_of_mul_le_mul_right h2 hε

/-- the divergence of the velocity -/
theorem divergence_velocity (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) (x : V) :
    divergence (velocity ε q p) x = divergence (condMean ε q p) x - divergence (condMean ε q q) x := by
  have e : fderiv ℝ (velocity ε q p) x = fderiv ℝ (condMean ε q p) x - fderiv ℝ (condMean ε q q) x :=
    fderiv_sub (SGF.analyticOnNhd_condMean _ (Or.inl hp) x (mem_univ _)).differentiableAt
      (SGF.analyticOnNhd_condMean _ (Or.inr rfl) x (mem_univ _)).differentiableAt
  rw [divergence, divergence, divergence, e, ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- N067: `div V ≤ d / (m ε)` everywhere -/
theorem divergence_velocity_le (ε : Coeff) (q : PTwo V) (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hp' : HasGaussianMoment p.meas) (x : V) : divergence (velocity ε q p) x ≤ Module.finrank ℝ V / (m * ε.1) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  obtain ⟨f', h'⟩ := exists_isDualPair_self ε q
  rw [divergence_velocity ε q hp']
  linarith [h.divergence_condMean_cross_le hp hm hp' x, h'.divergence_condMean_nonneg (Or.inr rfl) x]

/-- N067: the negative part of the divergence of the velocity has integral at most `d` -/
theorem integral_negPart_divergence_velocity_le (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) :
    ε.1 * ∫ x, (divergence (velocity ε q p) x)⁻ ∂q.meas ≤ Module.finrank ℝ V * ε.1 := by
  have hε := ε.2
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  obtain ⟨f', h'⟩ := exists_isDualPair_self ε q
  have h1 : ∫ x, (divergence (velocity ε q p) x)⁻ ∂q.meas ≤ ∫ x, divergence (condMean ε q q) x ∂q.meas := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => negPart_nonneg _)
      (integral_divergence_condMean (q := q) (ν := q) ε (Or.inr rfl)).1 (ae_of_all _ fun x => ?_)
    simp only [negPart_def, divergence_velocity ε q hp]
    refine sup_le ?_ (h'.divergence_condMean_nonneg (Or.inr rfl) x)
    linarith [h.divergence_condMean_nonneg (Or.inl hp) x]
  rw [mul_comm]
  gcongr
  exact h1.trans (integral_divergence_self_le ε q)

/-- the mean divergence of the velocity (the total variance identity, lines 3326–3331) -/
theorem integral_divergence_velocity (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) :
    Integrable (divergence (velocity ε q p)) q.meas ∧ ε.1 * ∫ x, divergence (velocity ε q p) x ∂q.meas =
      (∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖condMean ε q p x‖ ^ 2 ∂q.meas) -
        (∫ x, ‖x‖ ^ 2 ∂q.meas - ∫ x, ‖condMean ε q q x‖ ^ 2 ∂q.meas) := by
  obtain ⟨i1, e1⟩ := integral_divergence_condMean (q := q) (ν := p) ε (Or.inl hp)
  obtain ⟨i2, e2⟩ := integral_divergence_condMean (q := q) (ν := q) ε (Or.inr rfl)
  have e : divergence (velocity ε q p) = fun x => divergence (condMean ε q p) x - divergence (condMean ε q q) x :=
    funext fun x => divergence_velocity ε q hp x
  refine ⟨e ▸ i1.sub i2, ?_⟩
  rw [e, integral_sub i1 i2, mul_sub, e1, e2]

end SGF
