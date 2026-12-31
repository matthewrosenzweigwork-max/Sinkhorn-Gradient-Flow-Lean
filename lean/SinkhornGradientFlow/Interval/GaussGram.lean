module
public import SinkhornGradientFlow.Interval.TupleDet
public import SinkhornGradientFlow.Interval.ExpIntegral
import SinkhornGradientFlow.Interval.KernelSmooth
import Mathlib.Tactic

/-! # The Gaussian kernel as a Gram matrix

Manuscript lines 11781-11806: `k(x,y) = g_1(x - y)` and its first derivatives are inner products, so that the matrices
`k(X,X)` are positive semidefinite. The inner products are taken in `L²` of the standard Gaussian measure instead of `L²(ℝ)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Matrix
noncomputable section
namespace SGF

/-- `f_x` for `r = 0` and `∂_x f_x` for `r = 1` -/
def feature (a : ℝ × ℕ) (z : ℝ) : ℝ := (if a.2 = 0 then 1 else z - 2 * a.1) * Real.exp (a.1 * z - a.1 ^ 2)

theorem allExp_gauss : AllExp (gaussianReal 0 1) := fun x => integrable_exp_mul_gaussianReal x

theorem expInt_gauss (u : ℝ) : expInt (gaussianReal 0 1) (fun _ => 1) 0 u = Real.exp (u ^ 2 / 2) ∧
    expInt (gaussianReal 0 1) (fun _ => 1) 1 u = u * Real.exp (u ^ 2 / 2) ∧
    expInt (gaussianReal 0 1) (fun _ => 1) 2 u = (1 + u ^ 2) * Real.exp (u ^ 2 / 2) := by
  have hd (n : ℕ) (u : ℝ) := allExp_gauss.hasDerivAt (φ := fun _ => 1) aestronglyMeasurable_const (M := 1) (by simp) n u
  have h0 (u : ℝ) : expInt (gaussianReal 0 1) (fun _ => 1) 0 u = Real.exp (u ^ 2 / 2) := by
    have := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1) (by simp) u
    simp only [mgf, id, zero_mul, zero_add, NNReal.coe_one, one_mul] at this
    simpa only [expInt, pow_zero, one_mul, mul_comm u] using this
  have e (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2)) (u * Real.exp (u ^ 2 / 2)) u := by
    refine ((((hasDerivAt_id u).fun_pow 2).div_const 2).exp).congr_deriv ?_
    simp only [id]; push_cast; ring
  have h1 (u : ℝ) : expInt (gaussianReal 0 1) (fun _ => 1) 1 u = u * Real.exp (u ^ 2 / 2) := by
    have := hd 0 u
    rw [show expInt (gaussianReal 0 1) (fun _ => 1) 0 = _ from funext h0] at this
    exact this.unique (e u)
  refine ⟨h0 u, h1 u, ?_⟩
  have := hd 1 u
  rw [show expInt (gaussianReal 0 1) (fun _ => 1) 1 = _ from funext h1] at this
  refine this.unique (((hasDerivAt_id u).fun_mul (e u)).congr_deriv ?_)
  simp only [id]; ring

theorem mixedDeriv_heat (x y : ℝ) : mixedDeriv (heatPair 1) 0 0 x y = heatKernel 1 (x - y) ∧
    mixedDeriv (heatPair 1) 0 1 x y = (x - y) * heatKernel 1 (x - y) ∧
    mixedDeriv (heatPair 1) 1 0 x y = (y - x) * heatKernel 1 (x - y) ∧
    mixedDeriv (heatPair 1) 1 1 x y = (1 - (x - y) ^ 2) * heatKernel 1 (x - y) := by
  have e (x y : ℝ) : deriv (heatPair 1 x) y = (x - y) * heatKernel 1 (x - y) := (hasDerivAt_heatKernel_sub_right x y).deriv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mixedDeriv, iteratedDeriv_zero, iteratedDeriv_one]
  · rfl
  · exact e x y
  · exact (hasDerivAt_heatKernel_sub_left x y).deriv
  · simp only [e]
    refine ((((hasDerivAt_id x).sub_const y).fun_mul (hasDerivAt_heatKernel_sub_left x y)).congr_deriv ?_).deriv
    simp only [id]; ring

theorem feature_mul (a b : ℝ × ℕ) (z : ℝ) : feature a z * feature b z =
    Real.exp (-a.1 ^ 2 - b.1 ^ 2) * (((if a.2 = 0 then 1 else z - 2 * a.1) * (if b.2 = 0 then 1 else z - 2 * b.1)) *
      Real.exp ((a.1 + b.1) * z)) := by
  have : Real.exp (a.1 * z - a.1 ^ 2) * Real.exp (b.1 * z - b.1 ^ 2) =
      Real.exp (-a.1 ^ 2 - b.1 ^ 2) * Real.exp ((a.1 + b.1) * z) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only [feature]
  linear_combination ((if a.2 = 0 then 1 else z - 2 * a.1) * (if b.2 = 0 then 1 else z - 2 * b.1)) * this

/-- the representation as an inner product -/
theorem integral_feature {a b : ℝ × ℕ} (ha : a.2 ≤ 1) (hb : b.2 ≤ 1) :
    Integrable (fun z => feature a z * feature b z) (gaussianReal 0 1) ∧
      mixedDeriv (heatPair 1) a.2 b.2 a.1 b.1 = (√(2 * Real.pi * 1))⁻¹ * ∫ z, feature a z * feature b z ∂gaussianReal 0 1 := by
  obtain ⟨x, r⟩ := a
  obtain ⟨y, c⟩ := b
  have hi (n : ℕ) := allExp_gauss.integrable (φ := fun _ => 1) aestronglyMeasurable_const (M := 1) (by simp) n (x + y)
  obtain ⟨e0, e1, e2⟩ := expInt_gauss (x + y)
  have key (p q w : ℝ) : Integrable (fun z => (p * z ^ 2 + q * z + w) * Real.exp ((x + y) * z)) (gaussianReal 0 1) ∧
      ∫ z, (p * z ^ 2 + q * z + w) * Real.exp ((x + y) * z) ∂gaussianReal 0 1 =
        (p * (1 + (x + y) ^ 2) + q * (x + y) + w) * Real.exp ((x + y) ^ 2 / 2) := by
    have e : (fun z => (p * z ^ 2 + q * z + w) * Real.exp ((x + y) * z)) = fun z => p * (z ^ 2 * 1 * Real.exp ((x + y) * z)) +
        q * (z ^ 1 * 1 * Real.exp ((x + y) * z)) + w * (z ^ 0 * 1 * Real.exp ((x + y) * z)) := by funext z; ring
    have i1 := ((hi 2).const_mul p).fun_add ((hi 1).const_mul q)
    have i2 := (hi 0).const_mul w
    rw [e]
    refine ⟨i1.fun_add i2, ?_⟩
    rw [integral_add i1 i2, integral_add ((hi 2).const_mul p) ((hi 1).const_mul q), integral_const_mul, integral_const_mul,
      integral_const_mul]
    change p * expInt _ _ 2 _ + q * expInt _ _ 1 _ + w * expInt _ _ 0 _ = _
    rw [e0, e1, e2]; ring
  have hx : Real.exp (-x ^ 2 - y ^ 2) * Real.exp ((x + y) ^ 2 / 2) = Real.exp (-(x - y) ^ 2 / (2 * 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  obtain ⟨h1, h2, h3, h4⟩ := mixedDeriv_heat x y
  have fin (p q w : ℝ) (φ : ℝ → ℝ) (hφ : ∀ z, φ z = p * z ^ 2 + q * z + w) (hF : (fun z => feature (x, r) z * feature (y, c) z) =
      fun z => Real.exp (-x ^ 2 - y ^ 2) * (φ z * Real.exp ((x + y) * z)))
      (hm : mixedDeriv (heatPair 1) r c x y = (p * (1 + (x + y) ^ 2) + q * (x + y) + w) * heatKernel 1 (x - y)) :
      Integrable (fun z => feature (x, r) z * feature (y, c) z) (gaussianReal 0 1) ∧
        mixedDeriv (heatPair 1) r c x y = (√(2 * Real.pi * 1))⁻¹ * ∫ z, feature (x, r) z * feature (y, c) z ∂gaussianReal 0 1 := by
    simp only [hφ] at hF
    rw [hF]
    refine ⟨(key p q w).1.const_mul _, ?_⟩
    rw [integral_const_mul, (key p q w).2, hm, heatKernel, ← hx]; ring
  have hr : r = 0 ∨ r = 1 := by simp only at ha; lia
  have hc : c = 0 ∨ c = 1 := by simp only at hb; lia
  have hF := funext (feature_mul (x, r) (y, c))
  rcases hr with rfl | rfl <;> rcases hc with rfl | rfl
  · exact fin 0 0 1 _ (fun z => by simp) hF (by rw [h1]; ring)
  · exact fin 0 1 (-2 * y) _ (fun z => by simp; ring) hF (by rw [h2]; ring)
  · exact fin 0 1 (-2 * x) _ (fun z => by simp; ring) hF (by rw [h3]; ring)
  · exact fin 1 (-2 * x - 2 * y) (4 * x * y) _ (fun z => by simp; ring) hF (by rw [h4]; ring)

theorem posSemidef_tupMat_heat {ι : Type*} [Fintype ι] {t : ι → ℝ × ℕ} (ht : ∀ i, (t i).2 ≤ 1) :
    (tupMat (heatPair 1) t t).PosSemidef := by
  have hc : 0 ≤ (√(2 * Real.pi * 1))⁻¹ := by positivity
  have he (i j : ι) := integral_feature (ht i) (ht j)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (.ext fun i j => ?_) fun v => ?_
  · simp only [tupMat, of_apply, star_trivial]
    rw [(he j i).2, (he i j).2]
    simp only [mul_comm]
  · have e : star v ⬝ᵥ tupMat (heatPair 1) t t *ᵥ v =
        (√(2 * Real.pi * 1))⁻¹ * ∫ z, (∑ i, v i * feature (t i) z) ^ 2 ∂gaussianReal 0 1 := by
      have e1 (z : ℝ) : (∑ i, v i * feature (t i) z) ^ 2 = ∑ i, ∑ j, v i * v j * (feature (t i) z * feature (t j) z) := by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [e1]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (he i j).1.const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (he i j).1.const_mul _, Finset.mul_sum, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      simp only [tupMat, of_apply, star_trivial]
      rw [(he i j).2]; ring
    rw [e]
    exact mul_nonneg hc (integral_nonneg fun z => sq_nonneg _)

end SGF
