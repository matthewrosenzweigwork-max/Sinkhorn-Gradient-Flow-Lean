module
public import SinkhornGradientFlow.GaussianTarget.Bridge
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Plans.OptimalPlanSpec
public import TauCeti.Statistics.ExponentialFamily.Basic
import TauCeti.Statistics.ExponentialFamily.LogPartition

/-! # The density of the middle variable of the bridge

The first identity of (middle-rows) and the displays after it (manuscript, lines 4152-4186): `0 < h < ∞`, `log h` is
smooth, the law of `X` given `M = z` is `r(z,x)/h(z) b_q(dx)`, and the logarithmic derivative of `h² = dμ/dγ`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}

theorem fderiv_sum_sq (c : Fin d → ℝ) (y : E d) (i : Fin d) :
    fderiv ℝ (fun y : E d => ∑ j, c j * y j ^ 2) y (EuclideanSpace.single i 1) = 2 * c i * y i := by
  have h1 (j : Fin d) : HasFDerivAt (fun y : E d => c j * y j ^ 2)
      (c j • ((2 * y j) • (EuclideanSpace.proj (𝕜 := ℝ) j : E d →L[ℝ] ℝ))) y := by
    have h2 : HasFDerivAt (fun y : E d => y j) (EuclideanSpace.proj (𝕜 := ℝ) j : E d →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    simpa using (h2.pow 2).const_mul (c j)
  rw [(HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j).fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- `∑ ρ_i x_i² / (2 β_i (1 - ρ_i))` -/
def bridgeQuad (β ρ : Fin d → ℝ) (x : E d) : ℝ := ∑ i, ρ i / (2 * β i * (1 - ρ i)) * x i ^ 2

@[fun_prop]
theorem measurable_bridgeQuad : Measurable (bridgeQuad β ρ : E d → ℝ) := by unfold bridgeQuad; fun_prop

/-- the coefficients `√ρ_i / (β_i (1 - ρ_i))` -/
def bridgeCoef (β ρ : Fin d → ℝ) (i : Fin d) : ℝ := √(ρ i) / (β i * (1 - ρ i))

/-- `r(z,x)` as an exponential family in `z` -/
theorem gaussRowDensity_eq_bridge (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (z x : E d) :
    gaussRowDensity β (fun i => √(ρ i)) z x = Real.exp (-bridgeQuad β ρ z - (∑ i, Real.log (1 - ρ i)) / 2) *
      Real.exp (-bridgeQuad β ρ x) * Real.exp ⟪z, scalePoint (bridgeCoef β ρ) x⟫ := by
  rw [← Real.exp_add, ← Real.exp_add, gaussRowDensity, bridgeQuad, bridgeQuad, PiLp.inner_apply]
  congr 1
  rw [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (hρ i).var_pos
  have h2 : 0 < 1 - ρ i := by linarith [(hρ i).lt_one]
  rw [lineExponent, Real.sq_sqrt (hρ i).pos.le]
  simp only [scalePoint, bridgeCoef, RCLike.inner_apply, conj_trivial]
  field_simp
  ring

/-- `r(z,x)` is bounded in `x`, locally uniformly in `z` -/
theorem inner_sub_bridgeQuad_le (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (z x : E d) :
    ⟪z, scalePoint (bridgeCoef β ρ) x⟫ - bridgeQuad β ρ x ≤ ∑ i, z i ^ 2 / (2 * β i * (1 - ρ i)) := by
  rw [PiLp.inner_apply, bridgeQuad, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := (hρ i).var_pos
  have h2 : 0 < 1 - ρ i := by linarith [(hρ i).lt_one]
  have h3 := Real.sq_sqrt (hρ i).pos.le
  simp only [scalePoint, bridgeCoef, RCLike.inner_apply, conj_trivial]
  have : z i ^ 2 / (2 * β i * (1 - ρ i)) - (√(ρ i) / (β i * (1 - ρ i)) * x i * z i -
      ρ i / (2 * β i * (1 - ρ i)) * x i ^ 2) = (√(ρ i) * x i - z i) ^ 2 / (2 * β i * (1 - ρ i)) := by
    rw [← h3, Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    ring
  have h4 : 0 ≤ (√(ρ i) * x i - z i) ^ 2 / (2 * β i * (1 - ρ i)) := by positivity
  linarith

/-- the reference measure `e^{-∑ ρ_i x_i²/(2β_i(1-ρ_i))} b_q(dx)` of the exponential family -/
def bridgeBase (ε : Coeff) (β ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) : Measure (E d) :=
  (bridgeWeight ε ρ q f).withDensity fun x => ENNReal.ofReal (Real.exp (-bridgeQuad β ρ x))

/-- `log h` -/
def bridgeLog (ε : Coeff) (β ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) (z : E d) : ℝ :=
  -bridgeQuad β ρ z - (∑ i, Real.log (1 - ρ i)) / 2 +
    logPartition (bridgeBase ε β ρ q f) (scalePoint (bridgeCoef β ρ)) z

/-- the law of `X` given `M = z`: `r(z,x)/h(z) b_q(dx)` -/
def bridgeRow (ε : Coeff) (β ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) : Kernel (E d) (E d) :=
  Kernel.withDensity (Kernel.const (E d) (bridgeWeight ε ρ q f)) fun z x =>
    (bridgeMass ε β ρ q f z)⁻¹ * halfDensity β ρ z x

theorem measurable_bridgeRow_density : Measurable (Function.uncurry fun z x : E d =>
    (bridgeMass ε β ρ q f z)⁻¹ * halfDensity β ρ z x) :=
  (measurable_bridgeMass.inv.comp measurable_fst).mul (measurable_halfDensity β ρ)

section
variable (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
  (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
include h hρ hγ

theorem IsDualPair.isFiniteMeasure_bridgeWeight : IsFiniteMeasure (bridgeWeight ε ρ q f) :=
  ⟨(h.bridgeWeight_univ_le hρ hγ).2.trans_lt ENNReal.one_lt_top⟩

theorem IsDualPair.bridgeWeight_ne_zero : bridgeWeight ε ρ q f ≠ 0 := by
  intro h0
  have h1 := h.lintegral_bridgeMass_sq hρ hγ
  simp [bridgeMass, h0] at h1

theorem IsDualPair.integrable_bridgeBase (z : E d) :
    Integrable (fun x => Real.exp ⟪z, scalePoint (bridgeCoef β ρ) x⟫) (bridgeBase ε β ρ q f) := by
  have := h.isFiniteMeasure_bridgeWeight hρ hγ
  have hT : Measurable (scalePoint (bridgeCoef β ρ) : E d → E d) := by unfold scalePoint; fun_prop
  rw [bridgeBase, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine Integrable.of_bound (by fun_prop) (Real.exp (∑ i, z i ^ 2 / (2 * β i * (1 - ρ i))))
    (ae_of_all _ fun x => ?_)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have := inner_sub_bridgeQuad_le hρ z x
  linarith

theorem IsDualPair.mem_interior_bridge (z : E d) :
    z ∈ interior (naturalParameterSpace (bridgeBase ε β ρ q f) (scalePoint (bridgeCoef β ρ))) := by
  have : naturalParameterSpace (bridgeBase ε β ρ q f) (scalePoint (bridgeCoef β ρ)) = univ :=
    eq_univ_of_forall fun z => mem_naturalParameterSpace.2 (h.integrable_bridgeBase hρ hγ z)
  rw [this, interior_univ]; trivial

theorem IsDualPair.neZero_bridgeBase : NeZero (bridgeBase ε β ρ q f) := ⟨fun h0 => h.bridgeWeight_ne_zero hρ hγ (by
  have h1 : bridgeWeight ε ρ q f ≪ bridgeBase ε β ρ q f :=
    withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x => by simp [Real.exp_pos])
  rw [h0] at h1
  exact Measure.absolutelyContinuous_zero_iff.1 h1)⟩

theorem IsDualPair.integral_bridgeBase_pos (z : E d) :
    0 < ∫ x, Real.exp ⟪z, scalePoint (bridgeCoef β ρ) x⟫ ∂bridgeBase ε β ρ q f := by
  have := h.neZero_bridgeBase hρ hγ
  exact integral_exp_pos (h.integrable_bridgeBase hρ hγ z)

/-- `0 < h < ∞` -/
theorem IsDualPair.bridgeMass_eq (z : E d) :
    bridgeMass ε β ρ q f z = ENNReal.ofReal (Real.exp (bridgeLog ε β ρ q f z)) := by
  have hT : Measurable (scalePoint (bridgeCoef β ρ) : E d → E d) := by unfold scalePoint; fun_prop
  have h1 := h.integrable_bridgeBase hρ hγ z
  have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp ⟪z, scalePoint (bridgeCoef β ρ) x⟫) ∂bridgeBase ε β ρ q f =
      ENNReal.ofReal (∫ x, Real.exp ⟪z, scalePoint (bridgeCoef β ρ) x⟫ ∂bridgeBase ε β ρ q f) :=
    (ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
  rw [bridgeLog, Real.exp_add, logPartition_def, Real.exp_log (h.integral_bridgeBase_pos hρ hγ z),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← h2, bridgeBase,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    bridgeMass]
  refine lintegral_congr fun x => ?_
  rw [halfDensity, gaussRowDensity_eq_bridge hρ, Pi.mul_apply, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), mul_assoc]

theorem IsDualPair.bridgeMass_ne_zero (z : E d) : bridgeMass ε β ρ q f z ≠ 0 := by
  rw [h.bridgeMass_eq hρ hγ]; simp [Real.exp_pos]

theorem IsDualPair.bridgeMass_ne_top (z : E d) : bridgeMass ε β ρ q f z ≠ ⊤ := by
  rw [h.bridgeMass_eq hρ hγ]; exact ENNReal.ofReal_ne_top

theorem IsDualPair.contDiff_bridgeLog : ContDiff ℝ ω (bridgeLog ε β ρ q f) := by
  have h1 : ContDiff ℝ ω (logPartition (bridgeBase ε β ρ q f) (scalePoint (bridgeCoef β ρ))) :=
    contDiff_iff_contDiffAt.2 fun y => (analyticOnNhd_logPartition y (h.mem_interior_bridge hρ hγ y)).contDiffAt
  unfold bridgeLog bridgeQuad
  fun_prop

/-- integrals against the law of `X` given `M = z` -/
theorem IsDualPair.bridgeRow_apply (z : E d) : bridgeRow ε β ρ q f z =
    exponentialFamilyMeasure (bridgeBase ε β ρ q f) (scalePoint (bridgeCoef β ρ)) z := by
  have hT : Measurable (scalePoint (bridgeCoef β ρ) : E d → E d) := by unfold scalePoint; fun_prop
  rw [bridgeRow, Kernel.withDensity_apply _ measurable_bridgeRow_density, Kernel.const_apply,
    exponentialFamilyMeasure_def, Measure.tilted, bridgeBase, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  have h1 := h.integral_bridgeBase_pos hρ hγ z
  rw [h.bridgeMass_eq hρ hγ, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), halfDensity, Pi.mul_apply,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), gaussRowDensity_eq_bridge hρ,
    bridgeLog, Real.exp_add, logPartition_def, Real.exp_log h1, bridgeBase]
  rw [bridgeBase] at h1
  congr 1
  field_simp

theorem IsDualPair.isMarkovKernel_bridgeRow : IsMarkovKernel (bridgeRow ε β ρ q f) := ⟨fun z => by
  have := h.neZero_bridgeBase hρ hγ
  rw [h.bridgeRow_apply hρ hγ]
  exact isProbabilityMeasure_exponentialFamilyMeasure (interior_subset (h.mem_interior_bridge hρ hγ z))⟩

end
end SGF
