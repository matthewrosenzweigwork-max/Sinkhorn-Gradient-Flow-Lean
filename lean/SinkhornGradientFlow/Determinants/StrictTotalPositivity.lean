module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Strictly totally positive kernels: compression to order two

A general supporting lemma for the determinants of Appendix A.2 of the manuscript (l. 11117 ff.).
For a kernel all of whose determinants on increasing lists are positive, the determinants
containing a fixed common part of the two lists are, up to a constant, the values and the `2 × 2`
minors of another kernel that is strictly totally positive of order two (`exists_compression`).
This is Sylvester's identity together with a count of signs.
-/

open Matrix

namespace SGF

@[expose] public section

/-- All determinants of `k` on strictly increasing lists are positive. -/
def StrictTotPos (k : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (X Y : Fin n → ℝ), StrictMono X → StrictMono Y →
    0 < (Matrix.of fun i j => k (X i) (Y j)).det

/-- The absolute value of the determinant of `k` on two lists; it does not depend on the order of
the entries. -/
noncomputable def absDet {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℝ → ℝ → ℝ)
    (X Y : ι → ℝ) : ℝ :=
  |(Matrix.of fun i j => k (X i) (Y j)).det|

end

public section

theorem StrictTotPos.absDet_eq {k : ℝ → ℝ → ℝ} (hk : StrictTotPos k) {n : ℕ} {X Y : Fin n → ℝ}
    (hX : StrictMono X) (hY : StrictMono Y) :
    absDet k X Y = (Matrix.of fun i j => k (X i) (Y j)).det := abs_of_pos (hk n X Y hX hY)

theorem StrictTotPos.flip {k : ℝ → ℝ → ℝ} (hk : StrictTotPos k) :
    StrictTotPos fun x y => k y x := fun n X Y hX hY => by
  have := hk n Y X hY hX
  rwa [← Matrix.det_transpose] at this

theorem absDet_flip {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℝ → ℝ → ℝ) (X Y : ι → ℝ) :
    absDet (fun x y => k y x) X Y = absDet k Y X := by
  rw [absDet, absDet, ← Matrix.det_transpose]; rfl

theorem absDet_comp_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (k : ℝ → ℝ → ℝ) (X Y : ι → ℝ) (e e' : κ ≃ ι) :
    absDet k (X ∘ e) (Y ∘ e') = absDet k X Y := by
  have h : (Matrix.of fun i j => k ((X ∘ e) i) ((Y ∘ e') j)) =
      ((Matrix.of fun i j => k (X i) (Y j)).submatrix id (e.symm.trans e')).submatrix e e := by
    ext i j; simp
  rw [absDet, absDet, h, Matrix.det_submatrix_equiv_self, Matrix.det_permute', abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans e')) with h | h <;> simp [h]

end

variable {k : ℝ → ℝ → ℝ} {n : ℕ}

/-- The sign of a determinant on lists in any order is that of the Vandermonde determinants. -/
theorem StrictTotPos.det_mul_vandermonde_pos (hk : StrictTotPos k) {X Y : Fin n → ℝ}
    (hX : Function.Injective X) (hY : Function.Injective Y) :
    0 < (Matrix.of fun i j => k (X i) (Y j)).det * (vandermonde X).det * (vandermonde Y).det := by
  have hs {Z : Fin n → ℝ} (hZ : Function.Injective Z) : StrictMono (Z ∘ Tuple.sort Z) :=
    (Tuple.monotone_sort Z).strictMono_of_injective (hZ.comp (Tuple.sort Z).injective)
  have hv {Z : Fin n → ℝ} (hZ : StrictMono Z) : 0 < (vandermonde Z).det := by
    rw [det_vandermonde]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      sub_pos.2 (hZ (Finset.mem_Ioi.1 hj))
  have h1 := hk n _ _ (hs hX) (hs hY)
  have h2 := hv (hs hX)
  have h3 := hv (hs hY)
  have e1 : (Matrix.of fun i j => k ((X ∘ Tuple.sort X) i) ((Y ∘ Tuple.sort Y) j)) =
      ((Matrix.of fun i j => k (X i) (Y j)).submatrix (Tuple.sort X) id).submatrix id
        (Tuple.sort Y) := rfl
  have e2 (Z : Fin n → ℝ) : vandermonde (Z ∘ Tuple.sort Z) =
      (vandermonde Z).submatrix (Tuple.sort Z) id := rfl
  rw [e1, Matrix.det_permute', Matrix.det_permute] at h1
  rw [e2, Matrix.det_permute] at h2 h3
  have h4 := mul_pos (mul_pos h1 h2) h3
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort X)) with h | h <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort Y)) with h' | h' <;>
  · simp only [h, h', Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h4
    linarith

theorem det_vandermonde_cons (u : ℝ) (C : Fin n → ℝ) :
    (vandermonde (Fin.cons u C : Fin (n + 1) → ℝ)).det =
      (∏ i, (C i - u)) * (vandermonde C).det := by
  rw [det_vandermonde, det_vandermonde, Fin.prod_univ_succ]
  simp [Fin.prod_Ioi_succ]

/-- Schur complements of a common minor. -/
theorem exists_schur (k : ℝ → ℝ → ℝ) (C D : Fin n → ℝ)
    (h : (Matrix.of fun i j => k (C i) (D j)).det ≠ 0) :
    ∃ s : ℝ → ℝ → ℝ,
      (∀ u w, (Matrix.of fun i j => k ((Fin.cons u C : Fin (n + 1) → ℝ) i)
        ((Fin.cons w D : Fin (n + 1) → ℝ) j)).det =
          (Matrix.of fun i j => k (C i) (D j)).det * s u w) ∧
      ∀ u v w z, (Matrix.of fun i j =>
        k ((Fin.cons u (Fin.cons v C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) i)
          ((Fin.cons w (Fin.cons z D : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) j)).det =
          (Matrix.of fun i j => k (C i) (D j)).det * (s u w * s v z - s u z * s v w) := by
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => k (C i) (D j) with hM
  have : Invertible M := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 h)
  refine ⟨fun u w => k u w - ∑ i, (∑ j, k u (D j) * (⅟M) j i) * k (C i) w, fun u w => ?_,
    fun u v w z => ?_⟩
  · let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    have he0 (i : Fin 1) : e (.inl i) = 0 := by ext; simp [e]
    have he1 (i : Fin n) : e (.inr i) = i.succ := by ext; simp [e]
    rw [← Matrix.det_submatrix_equiv_self e]
    have : (Matrix.of fun i j => k ((Fin.cons u C : Fin (n + 1) → ℝ) i)
        ((Fin.cons w D : Fin (n + 1) → ℝ) j)).submatrix e e =
        fromBlocks (Matrix.of fun _ _ => k u w) (Matrix.of fun _ j => k u (D j))
          (Matrix.of fun i _ => k (C i) w) M := by
      ext (i | i) (j | j) <;> simp [he0, he1, hM]
    rw [this, det_fromBlocks₂₂]
    simp [Matrix.mul_apply]
  · let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
    have he0 : e (.inl 0) = 0 := by ext; simp [e]
    have he0' : e (.inl 1) = Fin.succ 0 := by ext; simp [e]
    have he1 (i : Fin n) : e (.inr i) = i.succ.succ := by ext; simp [e]
    rw [← Matrix.det_submatrix_equiv_self e]
    have : (Matrix.of fun i j =>
        k ((Fin.cons u (Fin.cons v C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) i)
          ((Fin.cons w (Fin.cons z D : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) j)).submatrix e e =
        fromBlocks (Matrix.of fun i j => k (![u, v] i) (![w, z] j))
          (Matrix.of fun i j => k (![u, v] i) (D j))
          (Matrix.of fun i j => k (C i) (![w, z] j)) M := by
      ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;> simp [he0, he0']
      · fin_cases i <;> simp [he0, he0', he1]
      · fin_cases j <;> simp [he0, he0', he1]
      · simp [he1, hM]
    rw [this, det_fromBlocks₂₂, Matrix.det_fin_two]
    simp [Matrix.mul_apply]

public section

/-- **Compression.** The determinants of a strictly totally positive kernel on lists with the
common parts `C`, `D` are `M * t u w` and `M * (t u w * t v z - t u z * t v w)`, where `t` is
positive with positive `2 × 2` minors off the entries of `C`, `D`. -/
theorem StrictTotPos.exists_compression (hk : StrictTotPos k) {C D : Fin n → ℝ}
    (hC : Function.Injective C) (hD : Function.Injective D) :
    ∃ M > 0, ∃ t : ℝ → ℝ → ℝ,
      (∀ u w, (∀ i, C i ≠ u) → (∀ i, D i ≠ w) → 0 < t u w ∧
        absDet k (Fin.cons u C : Fin (n + 1) → ℝ) (Fin.cons w D : Fin (n + 1) → ℝ) = M * t u w) ∧
      ∀ u v w z, (∀ i, C i ≠ u) → (∀ i, C i ≠ v) → (∀ i, D i ≠ w) → (∀ i, D i ≠ z) →
        u < v → w < z → 0 < t u w * t v z - t u z * t v w ∧
        absDet k (Fin.cons u (Fin.cons v C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ)
          (Fin.cons w (Fin.cons z D : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) =
            M * (t u w * t v z - t u z * t v w) := by
  have h0 := hk.det_mul_vandermonde_pos hC hD
  set m := (Matrix.of fun i j => k (C i) (D j)).det with hm
  have hm0 : m ≠ 0 := by rintro h; simp [h] at h0
  obtain ⟨s, hs1, hs2⟩ := exists_schur k C D hm0
  rw [← hm] at hs1 hs2
  set σ := (vandermonde C).det
  set τ := (vandermonde D).det
  set q : ℝ → ℝ := fun u => ∏ i, (C i - u) with hq
  set r : ℝ → ℝ := fun u => ∏ i, (D i - u) with hr
  have hq0 {u : ℝ} (hu : ∀ i, C i ≠ u) : q u ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hu i)
  have hr0 {u : ℝ} (hu : ∀ i, D i ≠ u) : r u ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hu i)
  have hinj {C : Fin n → ℝ} (hC : Function.Injective C) {u : ℝ} (hu : ∀ i, C i ≠ u) :
      Function.Injective (Fin.cons u C : Fin (n + 1) → ℝ) :=
    Fin.cons_injective_iff.2 ⟨by rintro ⟨i, hi⟩; exact hu i hi, hC⟩
  have hinj2 {C : Fin n → ℝ} (hC : Function.Injective C) {u v : ℝ} (hu : ∀ i, C i ≠ u)
      (hv : ∀ i, C i ≠ v) (huv : u < v) :
      Function.Injective (Fin.cons u (Fin.cons v C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) := by
    refine Fin.cons_injective_iff.2 ⟨?_, hinj hC hv⟩
    rintro ⟨i, hi⟩
    refine Fin.cases (fun h => huv.ne' h) (fun i h => hu i h) i hi
  -- the signed kernel
  have h1 {u w : ℝ} (hu : ∀ i, C i ≠ u) (hw : ∀ i, D i ≠ w) : 0 < s u w * (q u * r w) := by
    have := hk.det_mul_vandermonde_pos (hinj hC hu) (hinj hD hw)
    rw [hs1, det_vandermonde_cons, det_vandermonde_cons] at this
    refine pos_of_mul_pos_right (a := m * σ * τ) ?_ h0.le
    calc 0 < _ := this
      _ = _ := by ring
  have h2 {u v w z : ℝ} (hu : ∀ i, C i ≠ u) (hv : ∀ i, C i ≠ v) (hw : ∀ i, D i ≠ w)
      (hz : ∀ i, D i ≠ z) (huv : u < v) (hwz : w < z) :
      0 < (s u w * s v z - s u z * s v w) * (q u * q v * (r w * r z)) := by
    have := hk.det_mul_vandermonde_pos (hinj2 hC hu hv huv) (hinj2 hD hw hz hwz)
    rw [hs2, det_vandermonde_cons, det_vandermonde_cons, det_vandermonde_cons,
      det_vandermonde_cons, Fin.prod_univ_succ, Fin.prod_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ] at this
    refine pos_of_mul_pos_right (a := m * σ * τ * ((v - u) * (z - w))) ?_
      (mul_pos h0 (mul_pos (sub_pos.2 huv) (sub_pos.2 hwz))).le
    calc 0 < _ := this
      _ = _ := by ring
  refine ⟨|m|, abs_pos.2 hm0, fun u w => |s u w|, fun u w hu hw => ⟨?_, ?_⟩,
    fun u v w z hu hv hw hz huv hwz => ?_⟩
  · exact abs_pos.2 fun h => by simpa [h] using h1 hu hw
  · rw [absDet, hs1, abs_mul]
  · have key : |s u w| * |s v z| - |s u z| * |s v w| = |s u w * s v z - s u z * s v w| := by
      have hP : 0 < |q u * q v * (r w * r z)| := abs_pos.2
        (mul_ne_zero (mul_ne_zero (hq0 hu) (hq0 hv)) (mul_ne_zero (hr0 hw) (hr0 hz)))
      refine mul_right_cancel₀ hP.ne' ?_
      have a0 : |s u w * s v z - s u z * s v w| * |q u * q v * (r w * r z)| =
          (s u w * s v z - s u z * s v w) * (q u * q v * (r w * r z)) := by
        rw [← abs_mul, abs_of_pos (h2 hu hv hw hz huv hwz)]
      rw [a0, sub_mul]
      have a1 : |s u w| * |s v z| * |q u * q v * (r w * r z)| =
          (s u w * (q u * r w)) * (s v z * (q v * r z)) := by
        rw [← abs_of_pos (h1 hu hw), ← abs_of_pos (h1 hv hz)]; simp only [abs_mul]; ring
      have a2 : |s u z| * |s v w| * |q u * q v * (r w * r z)| =
          (s u z * (q u * r z)) * (s v w * (q v * r w)) := by
        rw [← abs_of_pos (h1 hu hz), ← abs_of_pos (h1 hv hw)]; simp only [abs_mul]; ring
      rw [a1, a2]; ring
    rw [absDet, hs2, abs_mul]
    refine ⟨?_, by rw [← key]⟩
    change 0 < |s u w| * |s v z| - |s u z| * |s v w|
    rw [key]
    exact abs_pos.2 fun h => by simpa [h] using h2 hu hv hw hz huv hwz

end

end SGF
