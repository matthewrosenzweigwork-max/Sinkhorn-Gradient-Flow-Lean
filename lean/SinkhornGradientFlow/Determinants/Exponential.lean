module
public import SinkhornGradientFlow.Determinants.StrictTotalPositivity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Strict total positivity of the exponential and Gaussian kernels

The determinants `det [exp (x i * y j)]` and `det [exp (-(x i - y j)^2 / (2 t))]` are positive on
strictly increasing lists; compare l. 11640 of the manuscript. The proof is by induction on the
size: after division by the first column, the differences of consecutive rows are derivatives at
intermediate points.
-/

open Matrix Set

namespace SGF

/-- Mean value theorem for a determinant whose rows are increments of functions of separate
variables. -/
theorem exists_det_increment {n : ℕ} {F F' : Fin n → Fin n → ℝ → ℝ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (hF : ∀ i j t, HasDerivAt (F i j) (F' i j t) t) :
    ∃ ξ : Fin n → ℝ, (∀ i, ξ i ∈ Ioo (a i) (b i)) ∧
      (Matrix.of fun i j => F i j (b i) - F i j (a i)).det =
        (∏ i, (b i - a i)) * (Matrix.of fun i j => F' i j (ξ i)).det := by
  have key : ∀ s : Finset (Fin n), ∃ ξ : Fin n → ℝ, (∀ i, ξ i ∈ Ioo (a i) (b i)) ∧
      (Matrix.of fun i j => F i j (b i) - F i j (a i)).det = (∏ i ∈ s, (b i - a i)) *
        (Matrix.of fun i j => if i ∈ s then F' i j (ξ i) else F i j (b i) - F i j (a i)).det := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (a i + b i) / 2, fun i =>
        ⟨by linarith [hab i], by linarith [hab i]⟩, by simp⟩
    | insert i s his ih =>
      obtain ⟨ξ, hξ, h⟩ := ih
      set N : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => if i ∈ s then F' i j (ξ i) else F i j (b i) - F i j (a i) with hN
      let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap.toLinearMap N i
      have hL (v : Fin n → ℝ) : L v = (N.updateRow i v).det := rfl
      have hd (t : ℝ) : HasDerivAt (fun t => L fun j => F i j t) (L fun j => F' i j t) t :=
        L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_pi.2 fun j => hF i j t)
      obtain ⟨η, hη, hη'⟩ := exists_hasDerivAt_eq_slope _ _ (hab i)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
      refine ⟨Function.update ξ i η, fun l => ?_, ?_⟩
      · rcases eq_or_ne l i with rfl | hl
        · simpa using hη
        · simpa [hl] using hξ l
      · have h1 : N = N.updateRow i fun j => F i j (b i) - F i j (a i) := by
          ext l j
          rcases eq_or_ne l i with rfl | hl
          · simp [hN, his]
          · simp [hl]
        have h2 : (Matrix.of fun l j => if l ∈ insert i s then F' l j (Function.update ξ i η l)
            else F l j (b l) - F l j (a l)) = N.updateRow i fun j => F' i j η := by
          ext l j
          rcases eq_or_ne l i with rfl | hl
          · simp
          · simp [hl, hN]
        rw [h, h2, Finset.prod_insert his, ← hL, hη', h1, ← hL]
        have h3 : (L fun j => F i j (b i) - F i j (a i)) =
            (L fun j => F i j (b i)) - L fun j => F i j (a i) := by rw [← map_sub]; rfl
        rw [h3]
        field_simp [(sub_pos.2 (hab i)).ne']
  obtain ⟨ξ, hξ, h⟩ := key Finset.univ
  exact ⟨ξ, hξ, by simpa using h⟩

public section

/-- Multiplication by positive functions of one variable and increasing changes of the variables
preserve strict total positivity. -/
theorem StrictTotPos.scale {k : ℝ → ℝ → ℝ} (hk : StrictTotPos k) {f g φ ψ : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    StrictTotPos fun x y => f x * k (φ x) (ψ y) * g y := by
  intro n X Y hX hY
  have : (Matrix.of fun i j => f (X i) * k (φ (X i)) (ψ (Y j)) * g (Y j)) =
      Matrix.diagonal (f ∘ X) * (Matrix.of fun i j => k (φ (X i)) (ψ (Y j))) *
        Matrix.diagonal (g ∘ Y) := by
    ext i j; simp
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun i _ => hf _)
    (hk n (φ ∘ X) (ψ ∘ Y) (hφ.comp hX) (hψ.comp hY))) (Finset.prod_pos fun i _ => hg _)

/-- **The exponential kernel is strictly totally positive.** -/
theorem strictTotPos_exp_mul : StrictTotPos fun x y => Real.exp (x * y) := by
  intro n
  induction n with
  | zero => intro X Y _ _; simp
  | succ n ih =>
    intro X Y hX hY
    set z : Fin n → ℝ := fun j => Y j.succ - Y 0 with hz
    have hz0 (j : Fin n) : 0 < z j := sub_pos.2 (hY (Fin.succ_pos j))
    obtain ⟨ξ, hξ, hdet⟩ := exists_det_increment (n := n)
      (F := fun _ j t => Real.exp (t * z j)) (F' := fun _ j t => z j * Real.exp (t * z j))
      (a := fun i => X i.castSucc) (b := fun i => X i.succ)
      (fun i => hX i.castSucc_lt_succ) fun _ j t => by
        simpa [mul_comm] using ((hasDerivAt_id t).mul_const (z j)).exp
    have hξm : StrictMono ξ := fun i j hij => by
      refine (hξ i).2.trans_le (le_trans ?_ (hξ j).1.le)
      exact hX.monotone (Fin.succ_le_castSucc_iff.2 hij)
    have h1 := ih ξ z hξm fun i j hij => by simpa [hz] using hY (Fin.succ_lt_succ_iff.2 hij)
    have h2 : (Matrix.of fun i j => z j * Real.exp (ξ i * z j)).det =
        (∏ j, z j) * (Matrix.of fun i j => Real.exp (ξ i * z j)).det :=
      Matrix.det_mul_row z (Matrix.of fun i j => Real.exp (ξ i * z j))
    have h3 : (Matrix.of fun i j => Real.exp (X i * Y j)).det = (∏ i, Real.exp (X i * Y 0)) *
        (Matrix.of fun i j => Real.exp (X i * (Y j - Y 0))).det := by
      rw [← Matrix.det_mul_column]
      congr 1
      ext i j
      simp only [Matrix.of_apply, ← Real.exp_add]
      congr 1; ring
    have h4 : (Matrix.of fun i j => Real.exp (X i * (Y j - Y 0))).det =
        (Matrix.of fun i j : Fin n =>
          Real.exp (X i.succ * z j) - Real.exp (X i.castSucc * z j)).det := by
      rw [Matrix.det_eq_of_forall_row_eq_smul_add_pred
        (B := Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ) (Real.exp (X 0 * (Y j - Y 0)))
          (fun i => Real.exp (X i.succ * (Y j - Y 0)) - Real.exp (X i.castSucc * (Y j - Y 0))) i)
        (c := fun _ => 1) (fun j => by simp) (fun i j => by simp)]
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.cases_succ, sub_self, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.cases_zero, Real.exp_zero, Fin.val_zero, pow_zero,
        one_mul, Fin.succAbove_zero]
      rfl
    rw [h3, h4]
    refine mul_pos (Finset.prod_pos fun i _ => Real.exp_pos _) ?_
    rw [show (Matrix.of fun i j : Fin n => Real.exp (X i.succ * z j) -
      Real.exp (X i.castSucc * z j)).det = _ from hdet, h2]
    exact mul_pos (Finset.prod_pos fun i _ => sub_pos.2 (hX i.castSucc_lt_succ))
      (mul_pos (Finset.prod_pos fun j _ => hz0 j) h1)

/-- **The Gaussian kernel is strictly totally positive.** -/
theorem strictTotPos_gaussian {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    StrictTotPos fun x y => c * Real.exp (-(x - y) ^ 2 / (2 * t)) := by
  have := strictTotPos_exp_mul.scale (f := fun x => c * Real.exp (-x ^ 2 / (2 * t)))
    (g := fun y => Real.exp (-y ^ 2 / (2 * t))) (φ := fun x => x / t) (ψ := id)
    (fun x => mul_pos hc (Real.exp_pos _)) (fun x => Real.exp_pos _)
    (fun x y h => div_lt_div_of_pos_right h ht) strictMono_id
  convert this using 3 with x y
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [id]
  field_simp
  ring

end

end SGF
