module
public import SinkhornGradientFlow.Interval.GaussGram
import Mathlib.Tactic

/-! # Interpolation at the sites

Manuscript lines 11711-11732 and 11781-11830: the functions `L_i`, `P_i`, `H_x`, their determinant formulas, and the bounds
for the Gaussian kernel. -/

@[expose] public section
open Set Matrix
noncomputable section
namespace SGF

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ → ℝ → ℝ) (t : ι → ℝ × ℕ)

/-- the column `K(X, y)` -/
def colAt (y : ℝ) : ι → ℝ := fun j => mixedDeriv K (t j).2 0 (t j).1 y

/-- the row `K(x, X)` -/
def rowAt (x : ℝ) : ι → ℝ := fun j => mixedDeriv K 0 (t j).2 x (t j).1

/-- `L(y) = M⁻¹ K(X, y)` -/
def interpL (y : ℝ) : ι → ℝ := (tupMat K t t)⁻¹ *ᵥ colAt K t y

/-- `P(x) = K(x, X) M⁻¹` -/
def interpP (x : ℝ) : ι → ℝ := rowAt K t x ᵥ* (tupMat K t t)⁻¹

/-- `H_x(y) = K(x, y) - K(x, X) M⁻¹ K(X, y)` -/
def interpH (x y : ℝ) : ℝ := K x y - rowAt K t x ⬝ᵥ interpL K t y

variable {K t}

theorem interpL_eq (h : (tupMat K t t).det ≠ 0) (k : ι) (y : ℝ) :
    interpL K t y k = (tupMat K t (Function.update t k (y, 0))).det / (tupMat K t t).det := by
  have h1 := congrFun (det_smul_inv_mulVec_eq_cramer (tupMat K t t) (colAt K t y) (isUnit_iff_ne_zero.2 h)) k
  rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [eq_div_iff h, mul_comm]
  refine h1.trans (congrArg det ?_)
  ext i j
  rcases eq_or_ne j k with rfl | hj
  · simp [tupMat, colAt]
  · simp [tupMat, updateCol_ne hj, Function.update_of_ne hj]

theorem interpP_eq (h : (tupMat K t t).det ≠ 0) (k : ι) (x : ℝ) :
    interpP K t x k = (tupMat K (Function.update t k (x, 0)) t).det / (tupMat K t t).det := by
  have h1 := congrFun (det_smul_inv_vecMul_eq_cramer_transpose (tupMat K t t) (rowAt K t x) (isUnit_iff_ne_zero.2 h)) k
  rw [cramer_transpose_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [eq_div_iff h, mul_comm]
  refine h1.trans (congrArg det ?_)
  ext i j
  rcases eq_or_ne i k with rfl | hj
  · simp [tupMat, rowAt]
  · simp [tupMat, updateRow_ne hj, Function.update_of_ne hj]

theorem interpH_eq (h : (tupMat K t t).det ≠ 0) (x y : ℝ) :
    interpH K t x y = (tupMat K (Sum.elim t fun _ : Unit => (x, 0)) (Sum.elim t fun _ : Unit => (y, 0))).det / (tupMat K t t).det := by
  have : Invertible (tupMat K t t) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h)
  have e : tupMat K (Sum.elim t fun _ : Unit => (x, 0)) (Sum.elim t fun _ : Unit => (y, 0)) =
      fromBlocks (tupMat K t t) (.of fun i _ => colAt K t y i) (.of fun _ i => rowAt K t x i) (.of fun _ _ => K x y) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [tupMat, colAt, rowAt, mixedDeriv]
  rw [e, det_fromBlocks₁₁, mul_div_cancel_left₀ _ h, det_unique, invOf_eq_nonsing_inv, Matrix.sub_apply, Matrix.mul_assoc]
  rfl

end

/-- the diagonal entries of the inverse -/
theorem inv_apply_eq {m : ℕ} {K : ℝ → ℝ → ℝ} {t : Fin (m + 1) → ℝ × ℕ} (k l : Fin (m + 1)) :
    (tupMat K t t)⁻¹ k l = (-1) ^ (l + k : ℕ) * (tupMat K (t ∘ l.succAbove) (t ∘ k.succAbove)).det / (tupMat K t t).det := by
  rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  rfl

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℝ × ℕ} (ht : ∀ i, (t i).2 ≤ 1) (h : (tupMat (heatPair 1) t t).det ≠ 0)
include ht h

theorem posDef_heat : (tupMat (heatPair 1) t t).PosDef :=
  ((posSemidef_tupMat_heat ht).posDef_iff_isUnit).2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))

omit [Fintype ι] [DecidableEq ι] h in
theorem rowAt_heat (x : ℝ) : rowAt (heatPair 1) t x = colAt (heatPair 1) t x := by
  funext j
  have h1 := integral_feature (a := (x, 0)) (b := t j) zero_le_one (ht j)
  have h2 := integral_feature (a := t j) (b := (x, 0)) (ht j) zero_le_one
  rw [rowAt, colAt, h1.2, h2.2]
  simp only [mul_comm]

/-- the Schur complement of the Gram matrix of the sites and two more points -/
theorem posSemidef_interpH (z : Fin 2 → ℝ) : (Matrix.of fun i j => interpH (heatPair 1) t (z i) (z j)).PosSemidef := by
  have hP := posDef_heat ht h
  have : Invertible (tupMat (heatPair 1) t t) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h)
  let B : Matrix ι (Fin 2) ℝ := .of fun i j => colAt (heatPair 1) t (z j) i
  have e : tupMat (heatPair 1) (Sum.elim t fun i => (z i, 0)) (Sum.elim t fun i => (z i, 0)) =
      fromBlocks (tupMat (heatPair 1) t t) B Bᴴ (.of fun i j => heatPair 1 (z i) (z j)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [tupMat]
    · simp [tupMat, B, colAt]
    · have := congrFun (rowAt_heat ht (z i)) j
      simpa [tupMat, B, rowAt, conjTranspose_apply] using this
    · simp [tupMat, mixedDeriv]
  have h1 : (tupMat (heatPair 1) (Sum.elim t fun i => (z i, 0)) (Sum.elim t fun i => (z i, 0))).PosSemidef :=
    posSemidef_tupMat_heat fun i => by rcases i with i | i; exacts [ht i, zero_le_one]
  rw [e, PosDef.fromBlocks₁₁ _ _ hP] at h1
  convert h1 using 1
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_assoc, of_apply, of_apply, interpH, rowAt_heat ht]
  congr 1

theorem interpD_heat_pos (k : ι) : 0 < (tupMat (heatPair 1) t t)⁻¹ k k := (posDef_heat ht h).inv.diag_pos

theorem dotProduct_interpL_heat_le (y : ℝ) : colAt (heatPair 1) t y ⬝ᵥ interpL (heatPair 1) t y ≤ heatKernel 1 0 := by
  have h1 := (posSemidef_interpH ht h fun _ => y).diag_nonneg (i := 0)
  rw [of_apply, interpH, rowAt_heat ht, heatPair, sub_self] at h1
  linarith

/-- `|H_x| ≤ k(0,0)` for the Gaussian kernel -/
theorem abs_interpH_heat_le (x y : ℝ) : |interpH (heatPair 1) t x y| ≤ heatKernel 1 0 := by
  have hS := posSemidef_interpH ht h ![x, y]
  have hd (z : ℝ) : interpH (heatPair 1) t z z ≤ heatKernel 1 0 := by
    have h1 := (posDef_heat ht h).inv.posSemidef.dotProduct_mulVec_nonneg (colAt (heatPair 1) t z)
    rw [interpH, rowAt_heat ht, heatPair, sub_self]
    rw [star_trivial] at h1
    have : 0 ≤ colAt (heatPair 1) t z ⬝ᵥ interpL (heatPair 1) t z := h1
    linarith
  have hsym : interpH (heatPair 1) t x y = interpH (heatPair 1) t y x := by
    have := hS.1.apply 0 1
    simpa using this.symm
  have hv (c : ℝ) : 0 ≤ interpH (heatPair 1) t x x + 2 * c * interpH (heatPair 1) t x y + c ^ 2 * interpH (heatPair 1) t y y := by
    have h1 := hS.dotProduct_mulVec_nonneg ![1, c]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one] at h1
    rw [← hsym] at h1
    linarith
  have h1 := hv 1
  have h2 := hv (-1)
  have h3 := hd x
  have h4 := hd y
  rw [abs_le]; constructor <;> linarith

/-- `|L_i| ≤ √(d_i k(0,0))` for the Gaussian kernel -/
theorem abs_interpL_heat_le (k : ι) (y : ℝ) :
    |interpL (heatPair 1) t y k| ≤ √((tupMat (heatPair 1) t t)⁻¹ k k) * √(heatKernel 1 0) := by
  set A := (tupMat (heatPair 1) t t)⁻¹ with hA
  have hP : A.PosDef := (posDef_heat ht h).inv
  set v := colAt (heatPair 1) t y with hv
  have hd : 0 < A k k := hP.diag_pos
  have hk := dotProduct_interpL_heat_le ht h y
  have hsym : v ᵥ* A = A *ᵥ v := by
    have : Aᵀ = A := by have := hP.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [← mulVec_transpose, this]
  have key (c : ℝ) : 0 ≤ v ⬝ᵥ A *ᵥ v + 2 * c * (A *ᵥ v) k + c ^ 2 * A k k := by
    have h1 := hP.posSemidef.dotProduct_mulVec_nonneg (v + c • Pi.single k 1)
    have h2 : (Pi.single k (1 : ℝ) : ι → ℝ) ⬝ᵥ A *ᵥ v = (A *ᵥ v) k := by rw [single_dotProduct, one_mul]
    have h3 : v ⬝ᵥ A *ᵥ (Pi.single k (1 : ℝ)) = (A *ᵥ v) k := by
      rw [dotProduct_mulVec, hsym, dotProduct_single, mul_one]
    have h4 : (Pi.single k (1 : ℝ) : ι → ℝ) ⬝ᵥ A *ᵥ (Pi.single k (1 : ℝ)) = A k k := by
      rw [single_dotProduct, one_mul, mulVec_single_one]; rfl
    rw [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, h2, h3, h4] at h1
    simp only [smul_eq_mul] at h1
    linarith
  have h5 := key (-((A *ᵥ v) k) / A k k)
  have h6 : ((A *ᵥ v) k) ^ 2 ≤ A k k * heatKernel 1 0 := by
    have e : v ⬝ᵥ A *ᵥ v + 2 * (-((A *ᵥ v) k) / A k k) * (A *ᵥ v) k + (-((A *ᵥ v) k) / A k k) ^ 2 * A k k =
        v ⬝ᵥ A *ᵥ v - ((A *ᵥ v) k) ^ 2 / A k k := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hd] at h5
    calc _ ≤ (v ⬝ᵥ A *ᵥ v) * A k k := h5
      _ ≤ heatKernel 1 0 * A k k := mul_le_mul_of_nonneg_right hk hd.le
      _ = _ := mul_comm _ _
  rw [← Real.sqrt_mul hd.le]
  exact Real.abs_le_sqrt h6

theorem interpP_heat (x : ℝ) : interpP (heatPair 1) t x = interpL (heatPair 1) t x := by
  have hP := (posDef_heat ht h).inv
  have : ((tupMat (heatPair 1) t t)⁻¹)ᵀ = (tupMat (heatPair 1) t t)⁻¹ := by
    have := hP.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [interpP, interpL, rowAt_heat ht, ← mulVec_transpose, this]

end
end SGF
