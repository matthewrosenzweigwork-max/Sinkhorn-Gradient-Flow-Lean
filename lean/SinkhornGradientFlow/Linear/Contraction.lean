module
public import SinkhornGradientFlow.Linear.Average

/-! # Strict contraction of the averages on functions of mean zero (l. 5176–5196) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m : ℝ} {u : V → ℝ}

theorem norm_gradient_eq (f : V → ℝ) (x : V) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem continuous_gradient {f : V → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

theorem ae_integrable_kern_mul {F : V → ℝ} (hF : Integrable F p.meas) : ∀ᵐ x ∂p.meas, Integrable (fun y => kern ε p x y * F y) p.meas :=
  (integrable_prod_kern_mul hF).prod_right_ae

/-- the average and its gradient are square integrable -/
theorem integral_avg_sq_add_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas) :
    MemLp (avg ε p u) 2 p.meas ∧ MemLp (gradient (avg ε p u)) 2 p.meas ∧
      ∫ x, avg ε p u x ^ 2 ∂p.meas + m * ε.1 ^ 2 * ∫ x, ‖gradient (avg ε p u) x‖ ^ 2 ∂p.meas ≤ ∫ x, u x ^ 2 ∂p.meas := by
  have hε := ε.2
  have hc := contDiff_avg (ε := ε) hG hu
  have hc0 : Continuous (avg ε p u) := hc.continuous
  have hc1 : Continuous (gradient (avg ε p u)) := continuous_gradient (hc.of_le (by exact WithTop.coe_le_coe.2 le_top))
  obtain ⟨i1, e1⟩ := integral_avg (ε := ε) hu.integrable_sq
  have hb : ∀ᵐ x ∂p.meas, (avg ε p u x) ^ 2 + m * ε.1 ^ 2 * ‖gradient (avg ε p u) x‖ ^ 2 ≤ avg ε p (fun y => u y ^ 2) x :=
    (ae_integrable_kern_mul hu.integrable_sq).mono fun x hx => norm_gradient_avg_sq_le hm hp hG hu hx
  have j1 : Integrable (fun x => avg ε p u x ^ 2) p.meas := i1.mono' (by fun_prop) (hb.mono fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have : 0 ≤ m * ε.1 ^ 2 * ‖gradient (avg ε p u) x‖ ^ 2 := by positivity
    linarith)
  have j2 : Integrable (fun x => m * ε.1 ^ 2 * ‖gradient (avg ε p u) x‖ ^ 2) p.meas := i1.mono' (by fun_prop) (hb.mono fun x hx => by
    rw [Real.norm_of_nonneg (by positivity)]
    have : 0 ≤ avg ε p u x ^ 2 := sq_nonneg _
    linarith)
  have j3 : Integrable (fun x => ‖gradient (avg ε p u) x‖ ^ 2) p.meas := by
    have := j2.const_mul (m * ε.1 ^ 2)⁻¹
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  refine ⟨(memLp_two_iff_integrable_sq hc0.aestronglyMeasurable).2 j1, (memLp_two_iff_integrable_sq_norm hc1.aestronglyMeasurable).2 j3, ?_⟩
  rw [← integral_const_mul, ← integral_add j1 j2, ← e1]
  exact integral_mono_ae (j1.add j2) i1 hb

/-- the averages of functions of mean zero have mean zero and a strictly smaller norm -/
theorem integral_avg_sq_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) (hu : MemLp u 2 p.meas)
    (h0 : ∫ x, u x ∂p.meas = 0) : (1 + (m * ε.1) ^ 2) * ∫ x, avg ε p u x ^ 2 ∂p.meas ≤ ∫ x, u x ^ 2 ∂p.meas := by
  have hε := ε.2
  obtain ⟨h1, h2, h3⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG hu
  have h4 : MemLp (fun x => ‖fderiv ℝ (avg ε p u) x‖) 2 p.meas := by
    simp only [← norm_gradient_eq]; exact h2.norm
  have h5 := hp.variance_le hm (contDiff_avg hG hu) h1 h4
  have e : ∫ x, avg ε p u x ∂p.meas = 0 := by rw [(integral_avg (hu.integrable (by norm_num))).2, h0]
  rw [variance_eq_sub h1, e] at h5
  simp only [Pi.pow_apply, ← norm_gradient_eq] at h5
  rw [zero_pow two_ne_zero, sub_zero, ← div_eq_inv_mul, le_div_iff₀ hm] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ m * ε.1 ^ 2)
  nlinarith

end SGF.Lin
