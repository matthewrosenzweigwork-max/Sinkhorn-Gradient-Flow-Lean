module
public import SinkhornGradientFlow.Inverse.TestFunction
public import SinkhornGradientFlow.Independent.SmoothingProduct
import TauCeti.Probability.Distributions.Gaussian.HeatKernel

/-! # The densities of the smoothed laws, for Lemma 4.3

The kernel `kd a 0` has compact Fourier support, so it is the convolution of the bounded function `kd a b`,
`b = ε/a²`, with the Gaussian of variance `ε`. The densities of `q * kd a 0` and `p * kd a 0` then differ by at
most `C_a S_ε(q,p)^{1/2}` everywhere; manuscript lines 4520–4560. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Smoothing
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {d : ℕ}

/-- the bound of `kd a b` -/
theorem abs_kd_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (x : E d) :
    |kd a b x| ≤ (a⁻¹ * (Real.exp (b / 2) / mass)) ^ d := by
  have hm := mass_pos
  rw [kd, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [k1, abs_mul, abs_div, abs_of_pos (inv_pos.2 ha), abs_of_pos hm]
  gcongr
  exact abs_kern_le_exp hb _

/-- the Gaussian `gam d ε` in terms of its density -/
theorem lintegral_gam (ε : Coeff) {F : E d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂gam d ε.nn = ∫⁻ w, ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (2 * ε.1))) * F w := by
  have h : gam d ε.nn = volume.withDensity fun w => ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (2 * ε.1))) := by
    rw [gam, show ((ε.nn : ℝ≥0) : ℝ) = ε.1 from rfl, TauCeti.Probability.multivariateGaussian_smul_one_eq_withDensity_heatKernel ε.2]
    congr 1
    funext w
    rw [sub_zero, heatKernel_apply]
    congr 3 <;> ring_nf
  rw [h, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
  rfl

/-- the densities of the two smoothed laws are close everywhere -/
theorem lintegral_kd_le (ε : Coeff) {a : ℝ} (ha : 0 < a) (q p : PTwo (E d)) (x₀ : E d) :
    ∫⁻ y, ENNReal.ofReal (kd a 0 (x₀ - y)) ∂q.meas ≤ ∫⁻ y, ENNReal.ofReal (kd a 0 (x₀ - y)) ∂p.meas +
      ENNReal.ofReal (4 * (a⁻¹ * (Real.exp (ε.1 / a ^ 2 / 2) / mass)) ^ d * √(2 * sinkhornDiv ε q p / ε.1)) := by
  have hε := ε.2
  have hm := mass_pos
  set b : ℝ≥0 := ⟨ε.1 / a ^ 2, by positivity⟩ with hb
  have hb' : (b : ℝ) = (ε.nn : ℝ) / a ^ 2 := rfl
  set M : ℝ := (a⁻¹ * (Real.exp (ε.1 / a ^ 2 / 2) / mass)) ^ d with hM
  have hM0 : 0 ≤ M := by positivity
  have h1 : ∀ x : E d, |kd a b x| ≤ M := abs_kd_le ha b.2
  have h2 : ∀ x : E d, |kd a 0 x| ≤ M := fun x => (abs_kd_le ha le_rfl x).trans (by
    rw [hM, zero_div]; gcongr; positivity)
  have hc : ∀ b : ℝ, Continuous (kd (d := d) a b) := continuous_kd a
  set F : E d → ℝ≥0∞ := fun u => ENNReal.ofReal (kd a b (x₀ - u) + M) with hF
  set J : E d → ℝ≥0∞ := fun u => ENNReal.ofReal (kd a 0 (x₀ - u) + M) with hJ
  have hFm : Measurable F := by have := (hc b).measurable; fun_prop
  have hJm : Measurable J := by have := (hc 0).measurable; fun_prop
  have hle : ∀ {t : ℝ}, |t| ≤ M → ENNReal.ofReal (t + M) ≤ ENNReal.ofReal (2 * M) := fun {t} ht =>
    ENNReal.ofReal_le_ofReal (by linarith [le_abs_self t])
  have hconv : ∀ x, ∫⁻ w, F (x + w) ∂gam d ε.nn = J x := by
    intro x
    have hi := integrable_kd_sub_gam a b ha b.2 ε.nn (x₀ - x)
    have e : ∀ w, F (x + w) = ENNReal.ofReal (kd a b (x₀ - x - w) + M) := fun w => by
      simp only [hF]; rw [sub_sub]
    simp_rw [e]
    have hn : ∀ w, 0 ≤ kd a b (x₀ - x - w) + M := fun w => by linarith [neg_le_of_abs_le (h1 (x₀ - x - w))]
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun w => kd a b (x₀ - x - w) + M) (hi.add (integrable_const M))
      (ae_of_all _ hn), integral_add hi (integrable_const M), integral_kd_gam ha hb']
    simp [hJ]
  have key := lintegral_test_le (ε := ε) (F := F) (J := J) (M := ENNReal.ofReal (2 * M)) hFm hJm
    (fun x => hle (h1 _)) (fun x => hle (h2 _)) (fun x y => by
      rw [lintegral_gaussk_mul_comp ε x y hFm, ← lintegral_gam ε (F := fun w => F (x + w)) (by fun_prop), hconv]) q p
  have e : ∀ r : PTwo (E d), ∫⁻ x, J x ∂r.meas = ∫⁻ y, ENNReal.ofReal (kd a 0 (x₀ - y)) ∂r.meas + ENNReal.ofReal M := by
    intro r
    have : ∀ y, J y = ENNReal.ofReal (kd a 0 (x₀ - y)) + ENNReal.ofReal M := fun y =>
      ENNReal.ofReal_add (kd_zero_nonneg ha _) hM0
    simp_rw [this]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rw [e, e, add_right_comm, ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at key
  refine key.trans_eq ?_
  congr 1
  have e2 : 2 * ENNReal.ofReal (2 * M) = ENNReal.ofReal (4 * M) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [e2, ← ENNReal.ofReal_mul (by positivity)]

end SGF
