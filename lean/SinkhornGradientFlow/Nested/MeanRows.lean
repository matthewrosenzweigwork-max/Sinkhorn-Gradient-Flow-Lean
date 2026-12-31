module
public import SinkhornGradientFlow.Nested.CostRows
public import SinkhornGradientFlow.Flow.StationaryDensity
public import SinkhornGradientFlow.Empirical.ConditionalCovariance
public import SinkhornGradientFlow.Flow.RowCov
public import SinkhornGradientFlow.Terminal.OneLabel
public import SinkhornGradientFlow.Terminal.Order

/-! # Statements of the introduction and Section 2

N002 (l. 267–276) and N011 = N224 (l. 279–295, 792–799, 10424–10427): the means of the particles after one step, and the point mass at
the mean of the target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
open SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integral_empirical_vec {N : ℕ} [NeZero N] (x : Fin N → V) (F : V → V) : ∫ y, F y ∂(empirical x).meas = (N : ℝ)⁻¹ • ∑ i, F (x i) := by
  rw [empirical_meas, empiricalMeasure, integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
  simp

/-- the conditional means at a point mass, cross and self -/
theorem condMean_pointMass (ε : Coeff) {s p : PTwo V} {a : V} (hs : s.meas = Measure.dirac a) : condMean ε s p a = ∫ y, y ∂p.meas := by
  rw [← integral_condMean ε s p, hs, integral_dirac]

/-- **l. 267–276**: the means of the particles after one step, and particles that all start at the mean of the target -/
theorem mean_step (ε : Coeff) (ν : PTwo V) {N : ℕ} [NeZero N] (x : Fin N → V) (h : ℝ) :
    ((N : ℝ)⁻¹ • ∑ i, condMean ε (empirical x) ν (x i) = ∫ y, y ∂ν.meas) ∧
    ((N : ℝ)⁻¹ • ∑ i, condMean ε (empirical x) (empirical x) (x i) = (N : ℝ)⁻¹ • ∑ i, x i) ∧
    ((N : ℝ)⁻¹ • ∑ i, particleStep ε ν h x i - ∫ y, y ∂ν.meas = (1 - h) • ((N : ℝ)⁻¹ • ∑ i, x i - ∫ y, y ∂ν.meas)) ∧
    ((∀ i, x i = ∫ y, y ∂ν.meas) → (∀ i, condMean ε (empirical x) ν (x i) = x i ∧ condMean ε (empirical x) (empirical x) (x i) = x i) ∧
      IsStationary ε (empirical x) ν ∧ ∀ t : ℝ, particleStep ε ν t x = x) := by
  have h1 : (N : ℝ)⁻¹ • ∑ i, condMean ε (empirical x) ν (x i) = ∫ y, y ∂ν.meas := by
    rw [← integral_empirical_vec, integral_condMean]
  have h2 : (N : ℝ)⁻¹ • ∑ i, condMean ε (empirical x) (empirical x) (x i) = (N : ℝ)⁻¹ • ∑ i, x i := by
    rw [← integral_empirical_vec, integral_condMean]; exact integral_empirical_vec x fun y => y
  refine ⟨h1, h2, ?_, fun hx => ?_⟩
  · have e : (N : ℝ)⁻¹ • ∑ i, particleStep ε ν h x i = (N : ℝ)⁻¹ • ∑ i, x i + h • (∫ y, y ∂ν.meas - (N : ℝ)⁻¹ • ∑ i, x i) := by
      simp only [particleStep, velocity]
      rw [Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, Finset.sum_sub_distrib, smul_comm, smul_sub, h1, h2]
    rw [e]; module
  · have hs : (empirical x).meas = Measure.dirac (∫ y, y ∂ν.meas) := by
      rw [empirical_meas, empiricalMeasure]
      simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N), one_smul]
    have c1 (i : Fin N) : condMean ε (empirical x) ν (x i) = x i := by rw [hx i]; exact condMean_pointMass ε hs
    have c2 (i : Fin N) : condMean ε (empirical x) (empirical x) (x i) = x i := by rw [hx i, condMean_pointMass ε hs, hs]; exact integral_dirac _ _
    have c3 (i : Fin N) : velocity ε (empirical x) ν (x i) = 0 := by rw [velocity, c1, c2, sub_self]
    exact ⟨fun i => ⟨c1 i, c2 i⟩, isStationary_empirical (funext c3), fun t => funext fun i => by rw [particleStep, c3, smul_zero, add_zero]⟩

theorem IsDualPair.rowLaw_pointMass {ε : Coeff} {s p : PTwo V} {f g : V → ℝ} (h : IsDualPair ε s p f g) {a : V} (hs : s.meas = Measure.dirac a) :
    rowLaw ε p g a = p.meas := by
  ext A hA
  have hF : Measurable fun z : V × V => A.indicator (fun _ => (1 : ℝ≥0∞)) z.2 := (measurable_const.indicator hA).comp measurable_snd
  have e := h.lintegral_lintegral_rowLaw_prod hF
  have hG : Measurable fun y : V => A.indicator (fun _ => (1 : ℝ≥0∞)) y := measurable_const.indicator hA
  have hR : Measurable fun x : V => ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂rowLaw ε p g x :=
    hF.lintegral_kernel_prod_right' (κ := rowKernel ε p h.measurable_right)
  simp only at e
  rw [hs, lintegral_dirac' _ hR, (isCoupling_optimalPlan ε s p).measurePreserving_snd.lintegral_comp hG] at e
  rwa [lintegral_indicator_const hA, lintegral_indicator_const hA, one_mul, one_mul] at e

/-- a measure of which every direction has variance zero is a point mass -/
theorem eq_dirac_of_covarianceBilin {p : PTwo V} (h : ∀ v, covarianceBilin p.meas v v = 0) : p.meas = Measure.dirac (∫ y, y ∂p.meas) := by
  have hi : Integrable (fun y : V => y) p.meas := p.memLp_id.integrable (by norm_num)
  have key (v : V) : ∀ᵐ y ∂p.meas, ⟪v, y⟫ = ⟪v, ∫ y, y ∂p.meas⟫ := by
    have h1 := h v
    rw [covarianceBilin_self p.memLp_id, variance_eq_integral (by fun_prop)] at h1
    have h2 : MemLp (fun y : V => ⟪v, y⟫) 2 p.meas := p.memLp_id.const_inner v
    have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ((h2.sub (memLp_const (∫ x, ⟪v, x⟫ ∂p.meas))).integrable_sq)).1 h1
    filter_upwards [h3] with y hy
    have := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hy)
    rwa [integral_inner hi] at this
  have h3 : ∀ᵐ y ∂p.meas, y = ∫ y, y ∂p.meas := by
    filter_upwards [ae_all_iff.2 fun i => key (stdOrthonormalBasis ℝ V i)] with y hy
    exact InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) (stdOrthonormalBasis ℝ V).toBasis fun i => by rw [OrthonormalBasis.coe_toBasis]; exact hy i
  calc p.meas = p.meas.map fun y => y := Measure.map_id'.symm
    _ = p.meas.map fun _ => ∫ y, y ∂p.meas := Measure.map_congr h3
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

/-- **l. 279–295, 792–799 and 10424–10427**: the point mass at the mean of `p` is stationary; its cross and self conditional laws at the mean `a` are `p` and
`δ_a`; the velocity vanishes at `a` with derivative `Cov(p)/ε`; it does not move under any coefficient; if `p` is not a point mass, then the derivative is not zero
and `S_ε(s,p) > 0` -/
theorem point_mass_stationary (ε : Coeff) {s p : PTwo V} (hp : HasGaussianMoment p.meas) {a : V} (ha : a = ∫ y, y ∂p.meas) (hs : s.meas = Measure.dirac a) :
    IsStationary ε s p ∧ (∀ f g, IsDualPair ε s p f g → rowLaw ε p g a = p.meas) ∧ (∀ f g, IsDualPair ε s s f g → rowLaw ε s g a = Measure.dirac a) ∧
    velocity ε s p a = 0 ∧ (∀ v w, ε.1 * ⟪fderiv ℝ (velocity ε s p) a v, w⟫ = covarianceBilin p.meas v w) ∧
    (∀ e : ℝ → Coeff, IsFlow e p fun _ => s) ∧
    ((∀ b, p.meas ≠ Measure.dirac b) → fderiv ℝ (velocity ε s p) a ≠ 0 ∧ 0 < sinkhornDiv ε s p) := by
  have hv (e : Coeff) : velocity e s p a = 0 := by
    rw [velocity, condMean_pointMass e hs, condMean_pointMass e hs, hs, integral_dirac, ← ha, sub_self]
  have hD : ∀ v w, ε.1 * ⟪fderiv ℝ (velocity ε s p) a v, w⟫ = covarianceBilin p.meas v w := by
    intro v w
    obtain ⟨f, g, h⟩ := exists_isDualPair ε s p
    obtain ⟨f', g', h'⟩ := exists_isDualPair ε s s
    have d1 := h.hasFDerivAt_condMean (.inl hp) a
    have d2 := h'.hasFDerivAt_condMean (.inr rfl) a
    have e : fderiv ℝ (velocity ε s p) a = fderiv ℝ (condMean ε s p) a - fderiv ℝ (condMean ε s s) a :=
      fderiv_sub d1.differentiableAt d2.differentiableAt
    rw [e, _root_.sub_apply, inner_sub_left, mul_sub, (h.inner_fderiv_condMean_eq_covariance (.inl hp) a v w).2,
      (h'.inner_fderiv_condMean_eq_covariance (.inr rfl) a v w).2, h.rowLaw_pointMass hs, h'.rowLaw_pointMass hs, hs,
      covarianceBilin_apply_eq_cov p.memLp_id]
    simp only [real_inner_comm v, real_inner_comm w]
    simp [covariance]
  refine ⟨?_, fun f g h => h.rowLaw_pointMass hs, fun f g h => (h.rowLaw_pointMass hs).trans hs, hv ε, hD, fun e => ?_, fun hd => ⟨fun h0 => ?_, ?_⟩⟩
  · rw [isStationary_iff ε hp, hs]
    exact by rw [ae_dirac_eq]; exact hv ε
  · refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => (memLp_const a).toLp _, ⟨fun _ => 0, fun t _ => ?_, fun t _ => ⟨by simp, by simp⟩⟩, fun t _ => ?_⟩
    · have hl : lawOf ((memLp_const a).toLp (fun _ : Unit => a) : Lp V 2 (Measure.dirac ())) = s := by
        refine PTwo.ext_meas ?_
        rw [lawOf_meas, Measure.map_congr (memLp_const a).coeFn_toLp, hs]; simp
      filter_upwards [(memLp_const a).coeFn_toLp (μ := Measure.dirac ()) (p := 2), Lp.coeFn_zero V 2 (Measure.dirac ())] with w h1 h2
      rw [h2, h1, hl, hv, Pi.zero_apply]
    · refine PTwo.ext_meas ?_
      rw [lawOf_meas, Measure.map_congr (memLp_const a).coeFn_toLp, hs]; simp
  · refine hd _ (eq_dirac_of_covarianceBilin fun v => ?_)
    rw [← hD, h0]; simp
  · refine (sinkhornDiv_nonneg ε s p).lt_of_ne fun h0 => hd a ?_
    rw [← (sinkhornDiv_eq_zero_iff ε s p).1 h0.symm, hs]

end SGF
