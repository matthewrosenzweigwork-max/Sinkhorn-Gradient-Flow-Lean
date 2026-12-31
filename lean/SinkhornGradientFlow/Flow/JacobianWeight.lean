module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Mean logarithm of a Jacobian

The entropy estimate in the proof of Lemma 3.4 of the manuscript (lines 3270–3298), without entropies: the elementary
inequality `log a ≤ a - 1` is applied to the Jacobian weighted by a Gaussian and divided by the initial density. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the mass of the Gaussian weight -/
def gaussMass (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] : ℝ := ∫ x : V, Real.exp (-‖x‖ ^ 2)

theorem integrable_exp_neg_norm_sq : Integrable fun x : V => Real.exp (-‖x‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := 1) (by simp) 0 0).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- the mean of the logarithm of a Jacobian on a set where the initial density is at most `C` -/
theorem setIntegral_log_det_le {q₀ : Measure V} [IsProbabilityMeasure q₀] (hq : q₀ ≪ volume) {Φ : V → V}
    (hΦ : Differentiable ℝ Φ) (hinj : Function.Injective Φ) {D : Set V} (hD : MeasurableSet D) {L : V → ℝ}
    (hL : Measurable L) (hdet : ∀ x ∈ D, (fderiv ℝ Φ x).det = Real.exp (L x)) {C : ℝ} (hC : 1 ≤ C)
    (hρ : ∀ x ∈ D, q₀.rnDeriv volume x ≤ ENNReal.ofReal C) (hLi : IntegrableOn L D q₀)
    (hΦi : IntegrableOn (fun x => ‖Φ x‖ ^ 2) D q₀) :
    ∫ x in D, L x ∂q₀ ≤ gaussMass V + ∫ x in D, ‖Φ x‖ ^ 2 ∂q₀ + Real.log C := by
  set ρ := q₀.rnDeriv volume with hρdef
  have hΦm : Measurable Φ := hΦ.continuous.measurable
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  set h : V → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (L x) * Real.exp (-‖Φ x‖ ^ 2)) / ρ x with hh
  have hnm : Measurable fun x => ENNReal.ofReal (Real.exp (L x) * Real.exp (-‖Φ x‖ ^ 2)) := by fun_prop
  have hhm : Measurable h := hnm.div hρm
  have hG : Measurable fun x : V => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) := by fun_prop
  -- change of variables
  have key : ∫⁻ x in D, h x ∂q₀ ≤ ENNReal.ofReal (gaussMass V) := by
    calc ∫⁻ x in D, h x ∂q₀ = ∫⁻ x in D, ρ x * h x := (setLIntegral_rnDeriv_mul hq hhm.aemeasurable hD).symm
      _ ≤ ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ Φ x).det| * ENNReal.ofReal (Real.exp (-‖Φ x‖ ^ 2)) := by
          refine setLIntegral_mono' hD fun x hx => ?_
          rw [hdet x hx, abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.mul_div_le
      _ = ∫⁻ y in Φ '' D, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) :=
          (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
            (fun x _ => (hΦ x).hasFDerivAt.hasFDerivWithinAt) hinj.injOn
            (fun y => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)))).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (gaussMass V) :=
          (ofReal_integral_eq_lintegral_ofReal integrable_exp_neg_norm_sq (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  have hfin : ∫⁻ x in D, h x ∂q₀ ≠ ⊤ := (key.trans_lt ENNReal.ofReal_lt_top).ne
  have hhi : IntegrableOn (fun x => (h x).toReal) D q₀ := integrable_toReal_of_lintegral_ne_top hhm.aemeasurable hfin
  have hhI : ∫ x in D, (h x).toReal ∂q₀ ≤ gaussMass V := by
    rw [integral_toReal hhm.aemeasurable (ae_lt_top hhm hfin)]
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le) key
  -- the pointwise inequality
  have hpt : ∀ᵐ x ∂(q₀.restrict D), L x ≤ (h x).toReal + ‖Φ x‖ ^ 2 + Real.log C := by
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae (Measure.rnDeriv_pos hq)] with x hx h0
    have hr : ρ x ≤ ENNReal.ofReal C := hρ x hx
    have hr1 : ρ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
    set r := (ρ x).toReal with hrdef
    have hr0 : 0 < r := ENNReal.toReal_pos h0.ne' hr1
    have hrC : r ≤ C := ENNReal.toReal_le_of_le_ofReal (by linarith) hr
    have e : (h x).toReal = Real.exp (L x) * Real.exp (-‖Φ x‖ ^ 2) / r := by
      simp only [hh]
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (x := Real.exp (L x) * Real.exp (-‖Φ x‖ ^ 2) / r) (by positivity)
    rw [Real.log_div (by positivity) hr0.ne', ← Real.exp_add, Real.log_exp] at h1
    have h2 := Real.log_le_log hr0 hrC
    rw [e, ← Real.exp_add]
    linarith
  have h1 : ∫ x in D, L x ∂q₀ ≤ ∫ x in D, ((h x).toReal + ‖Φ x‖ ^ 2 + Real.log C) ∂q₀ :=
    integral_mono_ae hLi ((hhi.add hΦi).add (integrable_const _)) hpt
  have i2 : IntegrableOn (fun x => (h x).toReal + ‖Φ x‖ ^ 2) D q₀ := hhi.add hΦi
  rw [integral_add i2 (integrable_const _), integral_add hhi hΦi, integral_const, smul_eq_mul] at h1
  have h2 : (q₀.restrict D).real univ * Real.log C ≤ Real.log C := by
    have h3 : (q₀.restrict D).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]; exact measureReal_le_one
    nlinarith [Real.log_nonneg hC]
  linarith

end SGF
