module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian square root of the quadratic kernel

Two elementary facts used in the manuscript, `paper/Sinkhorn_Final_20261227_1219_MST.tex`.

* `half_norm_sub_sq_add_two_mul`: the completed square at source line 1166 (and again at 3947).
* `integral_gaussRoot_mul_gaussRoot`: the first line of display `selfnorm` in the proof of
  Lemma 3.1 (`selfmeasure`), namely `∫ k(z - x) k(z - y) dz = K(x, y)`.
-/

public section

open MeasureTheory Real

namespace SinkhornGradientFlow

/-- `½|x - x'|² + 2|z - (x + x')/2|² = |x - z|² + |x' - z|²`. -/
theorem half_norm_sub_sq_add_two_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x x' z : E) :
    (1 / 2) * ‖x - x'‖ ^ 2 + 2 * ‖z - (1 / 2 : ℝ) • (x + x')‖ ^ 2
      = ‖x - z‖ ^ 2 + ‖x' - z‖ ^ 2 := by
  have h₁ : x - x' = (x - z) - (x' - z) := by abel
  have h₂ : z - (1 / 2 : ℝ) • (x + x') = -((1 / 2 : ℝ) • ((x - z) + (x' - z))) := by module
  rw [h₁, h₂, norm_neg, norm_smul, mul_pow, norm_sub_sq_real, norm_add_sq_real]
  norm_num
  ring

/-- With `k(z) = (2/(π ε))^{d/4} exp(-|z|²/ε)` one has
`∫ k(z - x) k(z - y) dz = exp(-|x - y|²/(2ε))`. -/
theorem integral_gaussRoot_mul_gaussRoot {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        ((2 / (π * ε)) ^ ((d : ℝ) / 4) * rexp (-‖z - x‖ ^ 2 / ε)) *
          ((2 / (π * ε)) ^ ((d : ℝ) / 4) * rexp (-‖z - y‖ ^ 2 / ε))
      = rexp (-‖x - y‖ ^ 2 / (2 * ε)) := by
  have hc : 0 < 2 / (π * ε) := by positivity
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ((2 / (π * ε)) ^ ((d : ℝ) / 4) * rexp (-‖z - x‖ ^ 2 / ε)) *
          ((2 / (π * ε)) ^ ((d : ℝ) / 4) * rexp (-‖z - y‖ ^ 2 / ε))
        = ((2 / (π * ε)) ^ ((d : ℝ) / 2) * rexp (-‖x - y‖ ^ 2 / (2 * ε))) *
          rexp (-(2 / ε) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
    intro z
    have hs := half_norm_sub_sq_add_two_mul x y z
    rw [norm_sub_rev x z, norm_sub_rev y z] at hs
    have hp : (2 / (π * ε)) ^ ((d : ℝ) / 2)
        = (2 / (π * ε)) ^ ((d : ℝ) / 4) * (2 / (π * ε)) ^ ((d : ℝ) / 4) := by
      rw [← rpow_add hc]; ring_nf
    have he : rexp (-‖z - x‖ ^ 2 / ε) * rexp (-‖z - y‖ ^ 2 / ε)
        = rexp (-‖x - y‖ ^ 2 / (2 * ε)) *
          rexp (-(2 / ε) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      linarith
    rw [hp, mul_mul_mul_comm, he]
    ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub_right_eq_self
      (fun z : EuclideanSpace ℝ (Fin d) => rexp (-(2 / ε) * ‖z‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < 2 / ε)]
  have hinv : π / (2 / ε) = (2 / (π * ε))⁻¹ := by field_simp
  rw [finrank_euclideanSpace_fin, hinv, inv_rpow hc.le, mul_right_comm,
    mul_inv_cancel₀ (rpow_pos_of_pos hc _).ne', one_mul]

end SinkhornGradientFlow
