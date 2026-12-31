module
public import SinkhornGradientFlow.Interval.KernelBound
public import SinkhornGradientFlow.Interval.KernelSmooth
import SinkhornGradientFlow.Interval.ExpPolyBound
import Mathlib.Tactic

/-! # The interpolation identities and the exponential polynomials

Manuscript lines 11711-11735 and 11845-11880: `(∂_y + b_0)` applied to combinations of `K(x_j, ·)`, `∂_x K(x_j, ·)`; its values
at the sites; the derivative estimate for such combinations. -/

@[expose] public section
open Set Matrix Polynomial
noncomputable section
namespace SGF

/-- `(∂_y + b_0) ∂_x^r K(x, ·)`, `a = (x, r)` -/
def srcAt (W : ℝ → ℝ) (a : ℝ × ℕ) (y : ℝ) : ℝ :=
  if a.2 = 0 then (a.1 + weightB W 1 a.1 - y) * heatKernel 1 (a.1 - y) else sourceX W a.1 y

/-- the polynomial factor of `e^{y²/2} (∂_y + b_0) ∂_x^r K(x, y)` -/
def srcPoly (W : ℝ → ℝ) (a : ℝ × ℕ) : ℝ[X] :=
  if a.2 = 0 then C (heatKernel 1 a.1) * (C (a.1 + weightB W 1 a.1) - X)
  else C (heatKernel 1 a.1) * (C (slopeB W a.1) + (X - C a.1) * (C (a.1 + weightB W 1 a.1) - X))

theorem natDegree_srcPoly_le (W : ℝ → ℝ) (a : ℝ × ℕ) : (srcPoly W a).natDegree ≤ 2 := by
  unfold srcPoly
  split_ifs <;> compute_degree!

theorem exp_mul_srcAt (W : ℝ → ℝ) (a : ℝ × ℕ) (y : ℝ) :
    Real.exp (y ^ 2 / 2) * srcAt W a y = (srcPoly W a).eval y * Real.exp (a.1 * y) := by
  have e : Real.exp (y ^ 2 / 2) * heatKernel 1 (a.1 - y) = heatKernel 1 a.1 * Real.exp (a.1 * y) := by
    have : Real.exp (y ^ 2 / 2) * Real.exp (-(a.1 - y) ^ 2 / (2 * 1)) = Real.exp (-a.1 ^ 2 / (2 * 1)) * Real.exp (a.1 * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [heatKernel]
    linear_combination (√(2 * Real.pi * 1))⁻¹ * this
  unfold srcAt srcPoly sourceX
  split_ifs
  · simp only [eval_mul, eval_sub, eval_C, eval_X]
    linear_combination (a.1 + weightB W 1 a.1 - y) * e
  · simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X]
    linear_combination (slopeB W a.1 + (y - a.1) * (a.1 + weightB W 1 a.1 - y)) * e

theorem continuous_srcAt (W : ℝ → ℝ) (a : ℝ × ℕ) : Continuous (srcAt W a) := by
  unfold srcAt sourceX heatKernel
  split_ifs <;> fun_prop

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C)
include h

theorem mixedDeriv_one_eq {a : ℝ × ℕ} (ha : a.2 ≤ 1) (y : ℝ) : mixedDeriv (bridgeKernel (weightV W)) a.2 1 a.1 y =
    srcAt W a y - weightB W 0 y * mixedDeriv (bridgeKernel (weightV W)) a.2 0 a.1 y := by
  obtain ⟨x, r⟩ := a
  obtain ⟨e00, e01, e10, e11⟩ := h.mixedDeriv_kernel
  obtain rfl | rfl : r = 0 ∨ r = 1 := by simp only at ha; lia
  · simp only [e00, e01, srcAt, kernelY, ite_true]
  · simp only [e10, e11, srcAt, kernelXY, one_ne_zero, ite_false]

theorem hasDerivAt_mixedDeriv {a : ℝ × ℕ} (ha : a.2 ≤ 1) (y : ℝ) :
    HasDerivAt (fun y => mixedDeriv (bridgeKernel (weightV W)) a.2 0 a.1 y) (mixedDeriv (bridgeKernel (weightV W)) a.2 1 a.1 y) y := by
  obtain ⟨x, r⟩ := a
  obtain ⟨e00, e01, e10, e11⟩ := h.mixedDeriv_kernel
  obtain rfl | rfl : r = 0 ∨ r = 1 := by simp only at ha; lia
  · simp only [e00, e01]; exact h.hasDerivAt_bridgeKernel x y
  · simp only [e10, e11]; exact h.hasDerivAt_kernelX_right x y

/-- the derivative estimate for combinations of the columns -/
theorem abs_sum_srcAt_le {K : ℝ} (hK : ∀ y, |weightB W 0 y| ≤ K * (1 + |y|)) {n : ℕ} (u : Fin n → ℝ × ℕ) (hu : ∀ i, (u i).2 ≤ 1) (c : Fin n → ℝ)
    {L : ℝ} (hL : 2 ≤ L) {y₀ : ℝ} (hy₀ : |y₀| ≤ L - 1) {S : ℝ}
    (hS : ∀ y, |y - y₀| ≤ 1 / L → |∑ i, c i * mixedDeriv (bridgeKernel (weightV W)) (u i).2 0 (u i).1 y| ≤ S) :
    |∑ i, c i * srcAt W (u i) y₀| ≤ Real.exp 1 * (2 + 3 * K) * L * (3 * n : ℕ) ^ 2 * S := by
  classical
  set H : ℝ → ℝ := fun y => ∑ i, c i * mixedDeriv (bridgeKernel (weightV W)) (u i).2 0 (u i).1 y with hH
  set H' : ℝ → ℝ := fun y => ∑ i, c i * mixedDeriv (bridgeKernel (weightV W)) (u i).2 1 (u i).1 y with hH'
  have hd (y : ℝ) : HasDerivAt H (H' y) y := HasDerivAt.fun_sum fun i _ => (h.hasDerivAt_mixedDeriv (hu i) y).const_mul _
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have e (y : ℝ) : H' y + weightB W 0 y * H y = ∑ i, c i * srcAt W (u i) y := by
    rw [hH, hH', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.mixedDeriv_one_eq (hu i)]; ring
  have hHc' : Continuous H' := by
    rw [show H' = fun y => ∑ i, c i * srcAt W (u i) y - weightB W 0 y * H y from funext fun y => by rw [← e]; ring]
    exact (continuous_finsetSum _ fun i _ => (continuous_srcAt W (u i)).const_mul _).sub (h.continuous_weightB_zero.mul hHc)
  let s : Finset ℝ := Finset.univ.image fun i => (u i).1
  let p : ℝ → ℝ[X] := fun x => ∑ i ∈ Finset.univ.filter fun i => (u i).1 = x, Polynomial.C (c i) * srcPoly W (u i)
  have hP (y : ℝ) : Real.exp (y ^ 2 / 2) * (H' y + weightB W 0 y * H y) = ∑ x ∈ s, (p x).eval y * Real.exp (x * y) := by
    rw [e, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun i => (u i).1) (t := s) fun i hi => Finset.mem_image_of_mem _ hi]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.1 hi).2, eval_mul, eval_C]
    linear_combination c i * exp_mul_srcAt W (u i) y
  have hdeg : ∀ x ∈ s, p x = 0 ∨ (p x).natDegree < 3 := fun x _ => .inr (Nat.lt_succ_of_le
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (natDegree_srcPoly_le W _)))
  have hn : ∑ _x ∈ s, 3 ≤ 3 * n := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq (by simp))
  rw [← e]
  exact abs_deriv_add_le (l := fun x => x) (d := fun _ => 3) (fun _ _ _ _ h => h) hdeg hn hd hHc' h.continuous_weightB_zero hK hP hL hy₀ hS

section
variable {n : ℕ} {t : Fin n → ℝ × ℕ} (ht : ∀ i, (t i).2 ≤ 1) (hdet : (tupMat (bridgeKernel (weightV W)) t t).det ≠ 0)

/-- values of the columns at a site -/
theorem srcAt_site {a : ℝ × ℕ} (ha : a.2 ≤ 1) {x : ℝ} {l₀ l₁ : Fin n} (h₀ : t l₀ = (x, 0)) (h₁ : t l₁ = (x, 1)) :
    srcAt W a x = mixedDeriv (bridgeKernel (weightV W)) a.2 (t l₁).2 a.1 (t l₁).1 +
      weightB W 0 x * mixedDeriv (bridgeKernel (weightV W)) a.2 (t l₀).2 a.1 (t l₀).1 := by
  rw [h₀, h₁, h.mixedDeriv_one_eq ha]; ring

omit h in
include hdet in
theorem sum_inv_mul (k l : Fin n) : ∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j *
    mixedDeriv (bridgeKernel (weightV W)) (t j).2 (t l).2 (t j).1 (t l).1 = if k = l then 1 else 0 := by
  have := congrFun (congrFun (nonsing_inv_mul (tupMat (bridgeKernel (weightV W)) t t) (isUnit_iff_ne_zero.2 hdet)) k) l
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

omit h in
include hdet in
theorem sum_interpP_mul (x : ℝ) (l : Fin n) : ∑ j, interpP (bridgeKernel (weightV W)) t x j *
    mixedDeriv (bridgeKernel (weightV W)) (t j).2 (t l).2 (t j).1 (t l).1 = mixedDeriv (bridgeKernel (weightV W)) 0 (t l).2 x (t l).1 := by
  have h1 : interpP (bridgeKernel (weightV W)) t x ᵥ* tupMat (bridgeKernel (weightV W)) t t = rowAt (bridgeKernel (weightV W)) t x := by
    rw [interpP, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), vecMul_one]
  exact congrFun h1 l

omit h in
include hdet in
/-- `L_i(x_j) = 0` -/
theorem interpL_site {k l : Fin n} (hk : (t k).2 = 1) (hl : (t l).2 = 0) : interpL (bridgeKernel (weightV W)) t (t l).1 k = 0 := by
  have h1 := sum_inv_mul hdet k l
  rw [hl, ite_eq_right (fun hkl => by rw [hkl, hl] at hk; exact zero_ne_one hk)] at h1
  exact h1

omit h in
include hdet in
/-- `H_x(x_j) = 0` -/
theorem interpH_site (x : ℝ) {l : Fin n} (hl : (t l).2 = 0) : interpH (bridgeKernel (weightV W)) t x (t l).1 = 0 := by
  have h1 := sum_interpP_mul (W := W) hdet x l
  rw [hl] at h1
  rw [interpH, interpL, dotProduct_mulVec]
  change _ - ∑ j, interpP (bridgeKernel (weightV W)) t x j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 0 (t j).1 (t l).1 = 0
  rw [h1]; simp [mixedDeriv]

include h hdet ht in
/-- `(∂_y + b_0) L_i (x_j) = 1_{i = j}` -/
theorem srcL_site {k l₀ l₁ : Fin n} (hk : (t k).2 = 1) {x : ℝ} (h₀ : t l₀ = (x, 0)) (h₁ : t l₁ = (x, 1)) :
    ∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * srcAt W (t j) x = if k = l₁ then 1 else 0 := by
  have hne : k ≠ l₀ := fun hkl => by rw [hkl, h₀] at hk; exact zero_ne_one hk
  have e : ∀ j ∈ Finset.univ, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * srcAt W (t j) x =
      (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 (t l₁).2 (t j).1 (t l₁).1 +
      weightB W 0 x * ((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 (t l₀).2 (t j).1 (t l₀).1) :=
    fun j _ => by rw [h.srcAt_site (ht j) h₀ h₁]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_inv_mul hdet, sum_inv_mul hdet, ite_eq_right hne]
  ring

include h hdet ht in
/-- `(∂_y + b_0) H_x (x_j) = 0` -/
theorem srcH_site (x' : ℝ) {l₀ l₁ : Fin n} {x : ℝ} (h₀ : t l₀ = (x, 0)) (h₁ : t l₁ = (x, 1)) :
    srcAt W (x', 0) x - ∑ j, interpP (bridgeKernel (weightV W)) t x' j * srcAt W (t j) x = 0 := by
  have e : ∀ j ∈ Finset.univ, interpP (bridgeKernel (weightV W)) t x' j * srcAt W (t j) x =
      interpP (bridgeKernel (weightV W)) t x' j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 (t l₁).2 (t j).1 (t l₁).1 +
      weightB W 0 x * (interpP (bridgeKernel (weightV W)) t x' j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 (t l₀).2 (t j).1 (t l₀).1) :=
    fun j _ => by rw [h.srcAt_site (ht j) h₀ h₁]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_interpP_mul hdet, sum_interpP_mul hdet,
    h.srcAt_site (a := (x', 0)) zero_le_one h₀ h₁]
  ring

end
end IsHeatWeight
end SGF
