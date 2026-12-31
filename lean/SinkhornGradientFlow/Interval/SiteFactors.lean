module
public import SinkhornGradientFlow.Interval.KernelFormula
public import SinkhornGradientFlow.Flow.Field
public import SinkhornGradientFlow.Flow.RowCov
import Mathlib.Tactic

/-! # The factors `F`, `G` and the function `z_1`

(sc:sign), manuscript lines 10902-10907: `u_1 = g_1 F`, `v_1 = g_1 G`, `z_1 = -v_1 V` on the line and
`z_1' = -v_1 V'` on the support of the stationary law. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace SGF

/-- `σ = e^{-f} s`, the factor of the self plan -/
@[expose] def selfSigma (s : PTwo ℝ) (fs : ℝ → ℝ) : Measure ℝ := s.meas.withDensity fun y => ENNReal.ofReal (Real.exp (-fs y))

theorem integral_ofReal_exp_withDensity {μ : Measure ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) (F : ℝ → ℝ) :
    ∫ y, F y ∂μ.withDensity (fun y => ENNReal.ofReal (Real.exp (φ y))) = ∫ y, F y * Real.exp (φ y) ∂μ := by
  have hm : Measurable fun y => Real.exp (φ y) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring

theorem integrable_ofReal_exp_withDensity {μ : Measure ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) (F : ℝ → ℝ) :
    Integrable F (μ.withDensity fun y => ENNReal.ofReal (Real.exp (φ y))) ↔ Integrable (fun y => F y * Real.exp (φ y)) μ := by
  have hm : Measurable fun y => Real.exp (φ y) := by fun_prop
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring

theorem selfA_eq (s : PTwo ℝ) (fs : ℝ → ℝ) :
    selfA s fs = s.meas.withDensity fun y => ENNReal.ofReal (Real.exp (y ^ 2 / 2 - fs y)) := by
  rw [selfA, selfFactor]
  simp only [unitCoeff, div_one, Real.norm_eq_abs, sq_abs]

section
variable {s p : PTwo ℝ} {f g fs : ℝ → ℝ} {U : ℝ → ℝ}

theorem IsDualPair.integrable_exp_line {ν q : PTwo ℝ} {f g : ℝ → ℝ} (h : IsDualPair unitCoeff q ν f g)
    (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : ℝ) : Integrable (fun y => Real.exp (x * y) * Real.exp (-g y)) ν.meas := by
  refine (h.rowFinite hν x).1.congr (.of_forall fun y => ?_)
  simp only [unitCoeff, RCLike.inner_apply, conj_trivial, div_one]
  rw [← Real.exp_add]; congr 1; ring

/-- the conditional mean as a quotient of exponential integrals -/
theorem IsDualPair.condMean_mul_line {ν q : PTwo ℝ} {f g : ℝ → ℝ} (h : IsDualPair unitCoeff q ν f g)
    (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : ℝ) :
    condMean unitCoeff q ν x * ∫ y, Real.exp (x * y) * Real.exp (-g y) ∂ν.meas = ∫ y, y * (Real.exp (x * y) * Real.exp (-g y)) ∂ν.meas := by
  have hne : NeZero ν.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  have e (y : ℝ) : Real.exp ((⟪x, y⟫_ℝ - g y) / unitCoeff.1) = Real.exp (x * y) * Real.exp (-g y) := by
    simp only [unitCoeff, RCLike.inner_apply, conj_trivial, div_one]
    rw [← Real.exp_add]; congr 1; ring
  have h0 : 0 < ∫ y, Real.exp (x * y) * Real.exp (-g y) ∂ν.meas := by
    have h1 := integral_exp_pos (h.rowFinite hν x).1
    simpa only [e] using h1
  rw [h.condMean_eq x, rowLaw, integral_tilted]
  simp only [e, smul_eq_mul]
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  field_simp

variable (hs : IsDualPair unitCoeff s s fs fs)
include hs

theorem allExp_selfSigma : AllExp (selfSigma s fs) := fun x => by
  rw [selfSigma, integrable_ofReal_exp_withDensity hs.measurable_left.fun_neg]
  exact hs.integrable_exp_line (.inr rfl) x

theorem expInt_selfSigma (n : ℕ) (x : ℝ) :
    expInt (selfSigma s fs) (fun _ => 1) n x = ∫ y, y ^ n * (Real.exp (x * y) * Real.exp (-fs y)) ∂s.meas := by
  rw [expInt, selfSigma, integral_ofReal_exp_withDensity hs.measurable_left.fun_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only; ring

theorem expInt_selfSigma_pos (x : ℝ) : 0 < expInt (selfSigma s fs) (fun _ => 1) 0 x := by
  have hne : NeZero s.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  rw [expInt_selfSigma hs]
  have h1 := integral_exp_pos (hs.rowFinite (.inr rfl) x).1
  refine h1.trans_eq (integral_congr_ae (.of_forall fun y => ?_))
  simp only [unitCoeff, RCLike.inner_apply, conj_trivial, div_one, pow_zero, one_mul]
  rw [← Real.exp_add]; congr 1; ring

/-- `G' = B_{s,s} G` -/
theorem condMean_self_mul (x : ℝ) : condMean unitCoeff s s x * expInt (selfSigma s fs) (fun _ => 1) 0 x =
    expInt (selfSigma s fs) (fun _ => 1) 1 x := by
  have := hs.condMean_mul_line (.inr rfl) x
  rw [expInt_selfSigma hs, expInt_selfSigma hs]
  simpa only [pow_zero, pow_one, one_mul] using this

/-- integrals against `a` with the heat kernel -/
theorem integral_heatKernel_selfA (φ : ℝ → ℝ) (x : ℝ) :
    ∫ y, φ y * heatKernel 1 (x - y) ∂selfA s fs = heatKernel 1 x * ∫ y, φ y * Real.exp (x * y) ∂selfSigma s fs := by
  have hm := hs.measurable_left
  rw [selfA_eq, selfSigma, integral_ofReal_exp_withDensity (by fun_prop), integral_ofReal_exp_withDensity hm.fun_neg, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [heatKernel]
  have e : Real.exp (-(x - y) ^ 2 / (2 * 1)) * Real.exp (y ^ 2 / 2 - fs y) =
      Real.exp (-x ^ 2 / (2 * 1)) * (Real.exp (x * y) * Real.exp (-fs y)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination φ y * (√(2 * Real.pi * 1))⁻¹ * e

theorem integrable_heatKernel_selfA (φ : ℝ → ℝ) (x : ℝ) :
    Integrable (fun y => φ y * heatKernel 1 (x - y)) (selfA s fs) ↔ Integrable (fun y => φ y * Real.exp (x * y)) (selfSigma s fs) := by
  have hm := hs.measurable_left
  rw [selfA_eq, selfSigma, integrable_ofReal_exp_withDensity (by fun_prop), integrable_ofReal_exp_withDensity hm.fun_neg]
  have hc : heatKernel 1 x ≠ 0 := by unfold heatKernel; positivity
  refine Iff.trans ?_ (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _)
  refine integrable_congr (.of_forall fun y => ?_)
  simp only [heatKernel]
  have e : Real.exp (-(x - y) ^ 2 / (2 * 1)) * Real.exp (y ^ 2 / 2 - fs y) =
      Real.exp (-x ^ 2 / (2 * 1)) * (Real.exp (x * y) * Real.exp (-fs y)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination φ y * (√(2 * Real.pi * 1))⁻¹ * e

/-- `v_1 = g_1 G` -/
theorem heatOne_eq (x : ℝ) : heatOne (selfA s fs) x = heatKernel 1 x * expInt (selfSigma s fs) (fun _ => 1) 0 x := by
  have := integral_heatKernel_selfA hs (fun _ => 1) x
  simpa only [heatOne, expInt, one_mul, pow_zero] using this

theorem heatOne_pos (x : ℝ) : 0 < heatOne (selfA s fs) x := by
  rw [heatOne_eq hs]
  exact mul_pos (by unfold heatKernel; positivity) (expInt_selfSigma_pos hs x)

theorem hasDerivAt_expInt_selfSigma (n : ℕ) (x : ℝ) : HasDerivAt (expInt (selfSigma s fs) (fun _ => 1) n)
    (expInt (selfSigma s fs) (fun _ => 1) (n + 1) x) x :=
  (allExp_selfSigma hs).hasDerivAt aestronglyMeasurable_const (M := 1) (by simp) n x

theorem hasDerivAt_heatOne (x : ℝ) : HasDerivAt (heatOne (selfA s fs)) (-x * heatKernel 1 x * expInt (selfSigma s fs) (fun _ => 1) 0 x +
    heatKernel 1 x * expInt (selfSigma s fs) (fun _ => 1) 1 x) x := by
  rw [show heatOne (selfA s fs) = _ from funext (heatOne_eq hs)]
  exact (IsHeatWeight.hasDerivAt_heatKernel_one x).fun_mul (hasDerivAt_expInt_selfSigma hs 0 x)

omit hs

/-- `B_{s,p}(x) = x + b_1(x)` -/
theorem condMean_cross_eq (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x : ℝ) :
    condMean unitCoeff s p x = x + heatB U s f 1 x := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  obtain ⟨hU, ⟨m', L, hm', hge, hle⟩, hp, hst, -⟩ := h
  have hslc : IsStronglyLogConcave m' p := ⟨U, hU, hge, hp⟩
  have hG : HasGaussianMoment p.meas := hslc.hasGaussianMoment hm'
  have hvol := hp.volume_absolutelyContinuous_line
  have h1 := hd.condMean_mul_line (.inl hG) x
  have hZ := integral_exp_pos hp.integrable_exp_neg_line
  -- `e^{-g} p = β dy`
  have key (φ : ℝ → ℝ) : ∫ y, φ y * (Real.exp (x * y) * Real.exp (-g y)) ∂p.meas =
      ∫ y, φ y * Real.exp (x * y) ∂lineMeasure (lineW U s f) := by
    have h2 : ∫ y, φ y * (Real.exp (x * y) * Real.exp (-g y)) ∂p.meas =
        ∫ y, φ y * (Real.exp (x * y) * Real.exp (-rightPot unitCoeff s f y)) ∂p.meas :=
      integral_congr_ae (hd.ae_eq_rightPot.mono fun y hy => by simp only [hy])
    rw [h2, integral_lineMeasure w.continuous_W, show p.meas = _ from hp, integral_tilted]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    have e : Real.exp (-lineW U s f y) = Real.exp (-U y) / (∫ x, Real.exp (-U x)) * Real.exp (-rightPot unitCoeff s f y) := by
      rw [lineW, show -(U y + Real.log (∫ x, Real.exp (-U x)) + rightPot unitCoeff s f y) =
        -U y - Real.log (∫ x, Real.exp (-U x)) + -rightPot unitCoeff s f y by ring, Real.exp_add, Real.exp_sub, Real.exp_log hZ]
    rw [e]; ring
  have k0 := key fun _ => 1
  have k1 := key fun y => y
  simp only [one_mul] at k0
  rw [k0, k1] at h1
  have h3 := w.add_weightB_one x
  have hF := w.expInt_pos x
  simp only [expInt, pow_zero, pow_one, one_mul, mul_one] at h3 hF
  rw [(heatU_eq hd hp w zero_le_one).2.1]
  exact mul_right_cancel₀ hF.ne' (h1.trans h3.symm)

/-- **(sc:sign), first part**: `z_1 = -v_1 V` on the line -/
theorem heatZ_eq (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs) (x : ℝ) :
    heatZ U s f fs x = -(heatOne (selfA s fs) x * velocity unitCoeff s p x) := by
  rw [heatZ, (hasDerivAt_heatOne hs x).deriv, velocity, condMean_cross_eq h hd, heatOne_eq hs, ← condMean_self_mul hs]
  ring

theorem IsLineStationary.hasGaussianMoment_target (h : IsLineStationary U s p) : HasGaussianMoment p.meas := by
  obtain ⟨hU, ⟨m', L, hm', hge, hle⟩, hp, hst, -⟩ := h
  exact (show IsStronglyLogConcave m' p from ⟨U, hU, hge, hp⟩).hasGaussianMoment hm'

theorem IsLineStationary.hasGaussianMoment_source (h : IsLineStationary U s p) : HasGaussianMoment s.meas := by
  obtain ⟨hU, ⟨m', L, hm', hge, hle⟩, hp, hst, -⟩ := h
  exact hst.hasGaussianMoment hm' (show IsStronglyLogConcave m' p from ⟨U, hU, hge, hp⟩)

/-- **(sc:sign), second part**: `z_1' = -v_1 V'` on the support of `s` -/
theorem hasDerivAt_heatZ_of_mem_support (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g)
    (hs : IsDualPair unitCoeff s s fs fs) {x : ℝ} (hx : x ∈ s.meas.support) :
    HasDerivAt (heatZ U s f fs) (-(heatOne (selfA s fs) x * deriv (velocity unitCoeff s p) x)) x := by
  rw [show heatZ U s f fs = _ from funext (heatZ_eq h hd hs)]
  have h1 := (hasDerivAt_heatOne hs x).fun_mul (differentiable_velocity unitCoeff s h.hasGaussianMoment_target x).hasDerivAt
  refine h1.fun_neg.congr_deriv ?_
  rw [h.stationary x hx, mul_zero, zero_add]

end
end SGF
