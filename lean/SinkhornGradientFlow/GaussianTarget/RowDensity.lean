module
public import SinkhornGradientFlow.Defs.Basic
import SinkhornGradientFlow.Plans.GaussianKernel
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-! # Gaussian transitions and their densities

The one-parameter family of Gaussian transitions behind `P` and `R` in Section 4.1 of the manuscript (lines 3858-3877
and 4095-4105): for `0 < s_i < 1` the law `N(s x, diag(β_i (1 - s_i²)))` has the density `gaussRowDensity β s x` with
respect to `N(0, diag β)`; the density is symmetric, and composing two transitions multiplies the coefficients. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ}

/-- the exponent of the density on one axis -/
def lineExponent (b s x y : ℝ) : ℝ :=
  (2 * s * x * y - s ^ 2 * x ^ 2 - s ^ 2 * y ^ 2) / (2 * b * (1 - s ^ 2)) - Real.log (1 - s ^ 2) / 2

/-- the density of `N(s x, diag(β_i (1 - s_i²)))` with respect to `N(0, diag β)` -/
def gaussRowDensity (β s : Fin d → ℝ) (x y : E d) : ℝ := Real.exp (∑ i, lineExponent (β i) (s i) (x i) (y i))

/-- the point with coordinates `s_i x_i` -/
def scalePoint (s : Fin d → ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => s i * x i

theorem lineExponent_comm (b s x y : ℝ) : lineExponent b s x y = lineExponent b s y x := by
  unfold lineExponent; ring

theorem gaussRowDensity_comm (β s : Fin d → ℝ) (x y : E d) :
    gaussRowDensity β s x y = gaussRowDensity β s y x := by
  unfold gaussRowDensity; congr 1; exact Finset.sum_congr rfl fun i _ => lineExponent_comm _ _ _ _

theorem gaussRowDensity_pos (β s : Fin d → ℝ) (x y : E d) : 0 < gaussRowDensity β s x y := Real.exp_pos _

@[fun_prop]
theorem measurable_gaussRowDensity (β s : Fin d → ℝ) :
    Measurable fun z : E d × E d => gaussRowDensity β s z.1 z.2 := by
  unfold gaussRowDensity lineExponent; fun_prop

theorem exp_half_log {u : ℝ} (hu : 0 < u) : Real.exp (-(Real.log u / 2)) = (√u)⁻¹ := by
  rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu]; congr 2; ring

/-- the density on one axis -/
theorem gaussianReal_eq_withDensity_lineExponent {b s : ℝ} (hb : 0 < b) (hs : s ^ 2 < 1) (x : ℝ) :
    gaussianReal (s * x) (b * (1 - s ^ 2)).toNNReal =
      (gaussianReal 0 b.toNNReal).withDensity fun y => ENNReal.ofReal (Real.exp (lineExponent b s x y)) := by
  have hu : 0 < 1 - s ^ 2 := by linarith
  have hv : 0 < b * (1 - s ^ 2) := mul_pos hb hu
  rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 hv).ne',
    gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 hb).ne',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold lineExponent; fun_prop)]
  congr 1
  funext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hb.le, lineExponent,
    sub_eq_add_neg (_ / _) (_ / 2), Real.exp_add, exp_half_log hu, ← mul_assoc (2 * Real.pi),
    Real.sqrt_mul (by positivity), mul_inv]
  have : Real.exp (-(y - s * x) ^ 2 / (2 * (b * (1 - s ^ 2)))) = Real.exp (-(y - 0) ^ 2 / (2 * b)) *
      Real.exp ((2 * s * x * y - s ^ 2 * x ^ 2 - s ^ 2 * y ^ 2) / (2 * b * (1 - s ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [this]
  ring

/-- composition of two transitions on one axis -/
theorem lintegral_exp_lineExponent_mul {b s t : ℝ} (hb : 0 < b) (hs : s ^ 2 < 1) (ht : t ^ 2 < 1) (x y : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lineExponent b s x z)) * ENNReal.ofReal (Real.exp (lineExponent b t z y))
      ∂gaussianReal 0 b.toNNReal = ENNReal.ofReal (Real.exp (lineExponent b (s * t) x y)) := by
  have hu : 0 < 1 - s ^ 2 := by linarith
  have hw : 0 < 1 - t ^ 2 := by linarith
  have hst : 0 < 1 - (s * t) ^ 2 := by nlinarith [mul_pos hu hw, sq_nonneg s, sq_nonneg t]
  set B := (1 - (s * t) ^ 2) / (2 * b * (1 - s ^ 2) * (1 - t ^ 2)) with hB
  have hB0 : 0 < B := by positivity
  set w := s * x / (b * (1 - s ^ 2)) + t * y / (b * (1 - t ^ 2)) with hw'
  set c := -(s ^ 2 * x ^ 2) / (2 * b * (1 - s ^ 2)) - t ^ 2 * y ^ 2 / (2 * b * (1 - t ^ 2)) with hc
  have hsum : B = 1 / (2 * b) + s ^ 2 / (2 * b * (1 - s ^ 2)) + t ^ 2 / (2 * b * (1 - t ^ 2)) := by
    rw [hB]; field_simp; ring
  have key (z : ℝ) : gaussianPDF 0 b.toNNReal z * (ENNReal.ofReal (Real.exp (lineExponent b s x z)) *
      ENNReal.ofReal (Real.exp (lineExponent b t z y))) =
      ENNReal.ofReal ((√(2 * Real.pi * b))⁻¹ * (√(1 - s ^ 2))⁻¹ * (√(1 - t ^ 2))⁻¹ * Real.exp c) *
        ENNReal.ofReal (Real.exp (-B * ‖z‖ ^ 2 + ⟪w, z⟫)) := by
    rw [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ hb.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [lineExponent, lineExponent, sub_eq_add_neg (_ / _) (_ / 2), sub_eq_add_neg (_ / _) (_ / 2), Real.exp_add,
      Real.exp_add, exp_half_log hu, exp_half_log hw]
    have : Real.exp (-(z - 0) ^ 2 / (2 * b)) *
        (Real.exp ((2 * s * x * z - s ^ 2 * x ^ 2 - s ^ 2 * z ^ 2) / (2 * b * (1 - s ^ 2))) *
          Real.exp ((2 * t * z * y - t ^ 2 * z ^ 2 - t ^ 2 * y ^ 2) / (2 * b * (1 - t ^ 2)))) =
        Real.exp c * Real.exp (-B * ‖z‖ ^ 2 + ⟪w, z⟫) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [Real.norm_eq_abs, sq_abs, hsum, hw', hc]
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp
      ring
    linear_combination (√(2 * Real.pi * b))⁻¹ * (√(1 - s ^ 2))⁻¹ * (√(1 - t ^ 2))⁻¹ * this
  rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 hb).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by unfold lineExponent; fun_prop)]
  simp only [Pi.mul_apply, key]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_sq_add_inner hB0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [lineExponent, sub_eq_add_neg (_ / _) (_ / 2), Real.exp_add, exp_half_log hst, Module.finrank_self,
    Nat.cast_one, ← Real.sqrt_eq_rpow]
  have e1 : (√(2 * Real.pi * b))⁻¹ * (√(1 - s ^ 2))⁻¹ * (√(1 - t ^ 2))⁻¹ * √(Real.pi / B) =
      (√(1 - (s * t) ^ 2))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hB]
    have := Real.pi_pos
    field_simp
  have e2 : Real.exp c * Real.exp (‖w‖ ^ 2 / (4 * B)) = Real.exp ((2 * (s * t) * x * y - (s * t) ^ 2 * x ^ 2 -
      (s * t) ^ 2 * y ^ 2) / (2 * b * (1 - (s * t) ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    have hst' : 1 - s ^ 2 * t ^ 2 ≠ 0 := by rw [← mul_pow]; exact hst.ne'
    rw [Real.norm_eq_abs, sq_abs, hB, hw', hc, mul_pow s t]
    field_simp
    ring
  rw [← e1, ← e2]
  ring

theorem multivariateGaussian_diagonal_eq (m : E d) {b : Fin d → ℝ} (hb : ∀ i, 0 < b i) :
    multivariateGaussian m (Matrix.diagonal b) =
      (Measure.pi fun i => gaussianReal (m i) (b i).toNNReal).map (WithLp.toLp 2) := by
  rw [← Probability.multivariateGaussian_diagonal_eq_map_pi]
  congr 2
  funext i
  rw [Real.coe_toNNReal _ (hb i).le]

theorem ofReal_gaussRowDensity (β s : Fin d → ℝ) (x y : E d) : ENNReal.ofReal (gaussRowDensity β s x y) =
    ∏ i, ENNReal.ofReal (Real.exp (lineExponent (β i) (s i) (x i) (y i))) := by
  rw [gaussRowDensity, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]

/-- the transition has the density `gaussRowDensity` with respect to `N(0, diag β)` -/
theorem gaussRow_eq_withDensity {β s : Fin d → ℝ} (hβ : ∀ i, 0 < β i) (hs : ∀ i, s i ^ 2 < 1) (x : E d) :
    multivariateGaussian (scalePoint s x) (Matrix.diagonal fun i => β i * (1 - s i ^ 2)) =
      (multivariateGaussian 0 (Matrix.diagonal β)).withDensity fun y => ENNReal.ofReal (gaussRowDensity β s x y) := by
  rw [multivariateGaussian_diagonal_eq _ fun i => mul_pos (hβ i) (by linarith [hs i]),
    multivariateGaussian_diagonal_eq _ hβ]
  have h1 : (fun i => gaussianReal (scalePoint s x i) (β i * (1 - s i ^ 2)).toNNReal) = fun i =>
      (gaussianReal 0 (β i).toNNReal).withDensity fun y =>
        ENNReal.ofReal (Real.exp (lineExponent (β i) (s i) (x i) y)) :=
    funext fun i => gaussianReal_eq_withDensity_lineExponent (hβ i) (hs i) (x i)
  have h2 (i) : SigmaFinite ((gaussianReal 0 (β i).toNNReal).withDensity fun y =>
      ENNReal.ofReal (Real.exp (lineExponent (β i) (s i) (x i) y))) := by
    rw [← gaussianReal_eq_withDensity_lineExponent (hβ i) (hs i) (x i)]; infer_instance
  rw [h1, pi_withDensity _ fun i => by unfold lineExponent; fun_prop]
  ext A hA
  have hT : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) := by fun_prop
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA,
    setLIntegral_map hA (by fun_prop) hT]
  simp only [ofReal_gaussRowDensity]
  rfl

/-- **composition of the transitions at the level of densities**, for every `x`, `y` -/
theorem lintegral_gaussRowDensity_mul {β s t : Fin d → ℝ} (hβ : ∀ i, 0 < β i) (hs : ∀ i, s i ^ 2 < 1)
    (ht : ∀ i, t i ^ 2 < 1) (x y : E d) :
    ∫⁻ z, ENNReal.ofReal (gaussRowDensity β s x z) * ENNReal.ofReal (gaussRowDensity β t z y)
      ∂multivariateGaussian 0 (Matrix.diagonal β) =
      ENNReal.ofReal (gaussRowDensity β (fun i => s i * t i) x y) := by
  rw [multivariateGaussian_diagonal_eq _ hβ, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [ofReal_gaussRowDensity, ← Finset.prod_mul_distrib]
  rw [lintegral_fintype_prod_eq_prod (μ := fun i => gaussianReal ((0 : E d) i) (β i).toNNReal)
    (f := fun i z => ENNReal.ofReal (Real.exp (lineExponent (β i) (s i) (x i) z)) *
      ENNReal.ofReal (Real.exp (lineExponent (β i) (t i) z (y i))))
    (fun i => by unfold lineExponent; fun_prop)]
  exact Finset.prod_congr rfl fun i _ => lintegral_exp_lineExponent_mul (hβ i) (hs i) (ht i) _ _

end SGF
