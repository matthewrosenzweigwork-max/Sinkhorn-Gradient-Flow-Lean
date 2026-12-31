module
public import SinkhornGradientFlow.Determinants.PathDensity
public import SinkhornGradientFlow.Determinants.Insertion
import SinkhornGradientFlow.Determinants.Supermodular
import SinkhornGradientFlow.Determinants.LatticeInduction
import all SinkhornGradientFlow.Determinants.StrictTotalPositivity
import all SinkhornGradientFlow.Determinants.Insertion
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # Lattice inequalities with one more row and column

Appendix A.2 (`sc:bridge`) of the manuscript, lines 11320–11360: the comparison of `l` paths with the lowest `l`
and the highest `l` of `l + 1` paths, at a single time. The two determinants of different size satisfy the hypothesis
of Holley's inequality. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {k : ℝ → ℝ → ℝ} {n : ℕ}

theorem snoc_inf_snoc (Z W : Fin n → ℝ) (a b : ℝ) :
    (Fin.snoc Z a : Fin (n + 1) → ℝ) ⊓ Fin.snoc W b = Fin.snoc (Z ⊓ W) (a ⊓ b) := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem snoc_sup_snoc (Z W : Fin n → ℝ) (a b : ℝ) :
    (Fin.snoc Z a : Fin (n + 1) → ℝ) ⊔ Fin.snoc W b = Fin.snoc (Z ⊔ W) (a ⊔ b) := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem cons_inf_cons (Z W : Fin n → ℝ) (a b : ℝ) :
    (Fin.cons a Z : Fin (n + 1) → ℝ) ⊓ Fin.cons b W = Fin.cons (a ⊓ b) (Z ⊓ W) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem cons_sup_cons (Z W : Fin n → ℝ) (a b : ℝ) :
    (Fin.cons a Z : Fin (n + 1) → ℝ) ⊔ Fin.cons b W = Fin.cons (a ⊔ b) (Z ⊔ W) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem strictMono_of_snoc {Z : Fin n → ℝ} {a : ℝ} (h : StrictMono (Fin.snoc Z a : Fin (n + 1) → ℝ)) :
    StrictMono Z ∧ ∀ i, Z i < a :=
  ⟨fun i j hij => by simpa using h (Fin.castSucc_lt_castSucc_iff.2 hij),
    fun i => by simpa using h (Fin.castSucc_lt_last i)⟩

theorem strictMono_of_cons {Z : Fin n → ℝ} {a : ℝ} (h : StrictMono (Fin.cons a Z : Fin (n + 1) → ℝ)) :
    StrictMono Z ∧ ∀ i, a < Z i :=
  ⟨fun i j hij => by simpa using h (Fin.succ_lt_succ_iff.2 hij), fun i => by simpa using h (Fin.succ_pos i)⟩

theorem exists_above (Z : Fin n → ℝ) (a : ℝ) : ∃ x, a ≤ x ∧ ∀ i, Z i < x := by
  obtain ⟨M, hM⟩ := (finite_range Z).bddAbove
  exact ⟨max a (M + 1), le_max_left _ _, fun i => (lt_of_le_of_lt (hM (mem_range_self i)) (lt_add_one M)).trans_le (le_max_right _ _)⟩

theorem exists_below (Z : Fin n → ℝ) (a : ℝ) : ∃ x, x ≤ a ∧ ∀ i, x < Z i := by
  obtain ⟨M, hM⟩ := (finite_range Z).bddBelow
  exact ⟨min a (M - 1), min_le_left _ _, fun i => (min_le_right _ _).trans_lt (by linarith [hM (mem_range_self i)])⟩

/-- the top row and column of the larger determinant are cut off -/
theorem StrictTotPos.ordDet_snoc_mul_le (hk : StrictTotPos k) {Y : Fin n → ℝ} {Y' : Fin (n + 1) → ℝ}
    (hYY : ∀ i : Fin n, Y' i.castSucc ≤ Y i) (Z W : Fin n → ℝ) (ζ : ℝ) :
    ordDet k (Fin.snoc Z ζ : Fin (n + 1) → ℝ) Y' * ordDet k W Y ≤
      ordDet k (Fin.snoc (Z ⊓ W) ζ : Fin (n + 1) → ℝ) Y' * ordDet k (Z ⊔ W) Y := by
  by_cases h1 : StrictMono (Fin.snoc Z ζ : Fin (n + 1) → ℝ) ∧ StrictMono Y'
  swap; · rw [ordDet_eq_zero _ h1, zero_mul]; exact zero_le
  by_cases h2 : StrictMono W ∧ StrictMono Y
  swap; · rw [ordDet_eq_zero _ h2, mul_zero]; exact zero_le
  obtain ⟨hZ, hZζ⟩ := strictMono_of_snoc h1.1
  obtain ⟨x, hx, hxW⟩ := exists_above W ζ
  obtain ⟨y, hy, hyY⟩ := exists_above Y (Y' (Fin.last n))
  have hU : StrictMono (Z ⊔ W) := strictMono_sup hZ h2.1
  have hI : StrictMono (Fin.snoc (Z ⊓ W) ζ : Fin (n + 1) → ℝ) :=
    strictMono_snoc (strictMono_inf hZ h2.1) fun l => (min_le_left _ _).trans_lt (hZζ l)
  have hUx (l) : (Z ⊔ W) l < x := max_lt ((hZζ l).trans_le hx) (hxW l)
  have sW := strictMono_snoc h2.1 hxW
  have sY := strictMono_snoc h2.2 hyY
  have sU := strictMono_snoc hU hUx
  have h3 := hk.det_mul_det_le h1.1 h1.2 sW sY
  rw [snoc_inf_snoc, snoc_sup_snoc, inf_eq_left.2 hx, sup_eq_right.2 hx] at h3
  have hle : Y' ≤ (Fin.snoc Y y : Fin (n + 1) → ℝ) := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hy
    · simpa using hYY i
  rw [inf_eq_left.2 hle, sup_eq_right.2 hle] at h3
  have h4 := hk.det_snoc_div_le h2.1 h2.2 hU h2.2 le_sup_right le_rfl hUx hyY
  have p1 := hk _ _ _ hU h2.2
  have p2 := hk _ _ _ h2.1 h2.2
  have p3 := hk _ _ _ hI h1.2
  have p4 := hk _ _ _ sW sY
  rw [div_le_div_iff₀ p1 p2] at h4
  rw [ordDet_of_strictMono _ h1.1 h1.2, ordDet_of_strictMono _ h2.1 h2.2, ordDet_of_strictMono _ hI h1.2,
    ordDet_of_strictMono _ hU h2.2, ← ENNReal.ofReal_mul (hk _ _ _ h1.1 h1.2).le, ← ENNReal.ofReal_mul p3.le]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right ?_ p4)
  have h5 := mul_le_mul_of_nonneg_right h3 p2.le
  have h6 := mul_le_mul_of_nonneg_left h4 p3.le
  linarith

/-- the bottom row and column of the larger determinant are cut off -/
theorem StrictTotPos.ordDet_cons_mul_le (hk : StrictTotPos k) {Y : Fin n → ℝ} {Y' : Fin (n + 1) → ℝ}
    (hYY : ∀ i : Fin n, Y i ≤ Y' i.succ) (Z W : Fin n → ℝ) (ζ : ℝ) :
    ordDet k W Y * ordDet k (Fin.cons ζ Z : Fin (n + 1) → ℝ) Y' ≤
      ordDet k (W ⊓ Z) Y * ordDet k (Fin.cons ζ (W ⊔ Z) : Fin (n + 1) → ℝ) Y' := by
  by_cases h1 : StrictMono (Fin.cons ζ Z : Fin (n + 1) → ℝ) ∧ StrictMono Y'
  swap; · rw [ordDet_eq_zero _ h1, mul_zero]; exact zero_le
  by_cases h2 : StrictMono W ∧ StrictMono Y
  swap; · rw [ordDet_eq_zero _ h2, zero_mul]; exact zero_le
  obtain ⟨hZ, hZζ⟩ := strictMono_of_cons h1.1
  obtain ⟨x, hx, hxW⟩ := exists_below W ζ
  obtain ⟨y, hy, hyY⟩ := exists_below Y (Y' 0)
  have hU : StrictMono (W ⊓ Z) := strictMono_inf h2.1 hZ
  have hI : StrictMono (Fin.cons ζ (W ⊔ Z) : Fin (n + 1) → ℝ) :=
    strictMono_cons (strictMono_sup h2.1 hZ) fun l => (hZζ l).trans_le (le_max_right _ _)
  have hUx (l) : x < (W ⊓ Z) l := lt_min (hxW l) (hx.trans_lt (hZζ l))
  have sW := strictMono_cons h2.1 hxW
  have sY := strictMono_cons h2.2 hyY
  have sU := strictMono_cons hU hUx
  have h3 := hk.det_mul_det_le sW sY h1.1 h1.2
  rw [cons_inf_cons, cons_sup_cons, inf_eq_left.2 hx, sup_eq_right.2 hx] at h3
  have hle : (Fin.cons y Y : Fin (n + 1) → ℝ) ≤ Y' := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hy
    · simpa using hYY i
  rw [inf_eq_left.2 hle, sup_eq_right.2 hle] at h3
  have h4 := hk.det_cons_div_le hU h2.2 h2.1 h2.2 inf_le_left le_rfl hUx hyY
  have p1 := hk _ _ _ hU h2.2
  have p2 := hk _ _ _ h2.1 h2.2
  have p3 := hk _ _ _ hI h1.2
  have p4 := hk _ _ _ sW sY
  rw [div_le_div_iff₀ p1 p2] at h4
  rw [ordDet_of_strictMono _ h1.1 h1.2, ordDet_of_strictMono _ h2.1 h2.2, ordDet_of_strictMono _ hI h1.2,
    ordDet_of_strictMono _ hU h2.2, ← ENNReal.ofReal_mul p2.le, ← ENNReal.ofReal_mul p1.le]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right ?_ p4)
  have h5 := mul_le_mul_of_nonneg_right h3 p2.le
  have h6 := mul_le_mul_of_nonneg_left h4 p3.le
  linarith

/-- the sign of the determinant with an entry below all others and one above all others -/
theorem prod_sub_mul_prod_sub_pos {C D : Fin n → ℝ} {x y : ℝ} (hx : ∀ l, C l < x) (hy : ∀ l, D l < y) :
    0 < (∏ i, (C i - x)) * ∏ i, (D i - y) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_pos fun i _ => mul_pos_of_neg_of_neg (sub_neg.2 (hx i)) (sub_neg.2 (hy i))

theorem vandermonde_pos {C : Fin n → ℝ} (h : StrictMono C) : 0 < (Matrix.vandermonde C).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.2 (h (Finset.mem_Ioi.1 hj))

/-- **Koteljanskii's inequality** for the last row and column: `det (X,x; Y,y) ≤ det (X;Y) k(x,y)` -/
theorem StrictTotPos.absDet_cons_le (hk : StrictTotPos k) : ∀ {n : ℕ} {X Y : Fin n → ℝ} {x y : ℝ},
    StrictMono X → StrictMono Y → (∀ l, X l < x) → (∀ l, Y l < y) →
    absDet k (Fin.cons x X : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) ≤ absDet k X Y * k x y := by
  intro n
  induction n with
  | zero =>
    intro X Y x y _ _ _ _
    have := hk 1 (fun _ => x) (fun _ => y) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    simp only [Matrix.det_fin_one, Matrix.of_apply] at this
    simp [absDet, abs_of_pos this]
  | succ n ih =>
    intro X Y x y hX hY hx hy
    obtain ⟨a, C, rfl⟩ : ∃ a C, X = (Fin.cons a C : Fin (n + 1) → ℝ) := ⟨X 0, Fin.tail X, (Fin.cons_self_tail X).symm⟩
    obtain ⟨b, D, rfl⟩ : ∃ b D, Y = (Fin.cons b D : Fin (n + 1) → ℝ) := ⟨Y 0, Fin.tail Y, (Fin.cons_self_tail Y).symm⟩
    obtain ⟨hC, haC⟩ := strictMono_of_cons hX
    obtain ⟨hD, hbD⟩ := strictMono_of_cons hY
    have hCx (l) : C l < x := by simpa using hx l.succ
    have hDy (l) : D l < y := by simpa using hy l.succ
    have hax : a < x := by simpa using hx 0
    have hby : b < y := by simpa using hy 0
    have hm := hk _ _ _ hC hD
    obtain ⟨s, hs1, hs2⟩ := exists_schur k C D hm.ne'
    have vC := vandermonde_pos hC
    have vD := vandermonde_pos hD
    have vX := vandermonde_pos hX
    have vY := vandermonde_pos hY
    have pp := prod_sub_mul_prod_sub_pos hCx hDy
    have inj {c : ℝ} {E : Fin n → ℝ} (hE : StrictMono E) (h : ∀ l, E l < c) :
        Function.Injective (Fin.cons c E : Fin (n + 1) → ℝ) := by
      rw [Fin.cons_injective_iff]
      exact ⟨fun ⟨l, hl⟩ => (h l).ne hl, hE.injective⟩
    have inj2 {c : ℝ} {E : Fin (n + 1) → ℝ} (hE : StrictMono E) (h : ∀ l, E l < c) :
        Function.Injective (Fin.cons c E : Fin (n + 2) → ℝ) := by
      rw [Fin.cons_injective_iff]
      exact ⟨fun ⟨l, hl⟩ => (h l).ne hl, hE.injective⟩
    set m := (Matrix.of fun i j => k (C i) (D j)).det with hmd
    have h00 : 0 < s a b := by
      have := hk _ _ _ hX hY
      rw [hs1] at this
      exact pos_of_mul_pos_right this hm.le
    have hxy : 0 < s x y := by
      have := hk.det_mul_vandermonde_pos (inj hC hCx) (inj hD hDy)
      rw [hs1, det_vandermonde_cons, det_vandermonde_cons] at this
      have e : m * s x y * ((∏ i, (C i - x)) * (Matrix.vandermonde C).det) * ((∏ i, (D i - y)) * (Matrix.vandermonde D).det)
        = s x y * (m * ((∏ i, (C i - x)) * ∏ i, (D i - y)) * (Matrix.vandermonde C).det * (Matrix.vandermonde D).det) := by ring
      rw [e] at this
      exact pos_of_mul_pos_left this (by positivity)
    have hoff : 0 < s x b * s a y := by
      have h1 := hk.det_mul_vandermonde_pos (inj hC hCx) hY.injective
      have h2 := hk.det_mul_vandermonde_pos hX.injective (inj hD hDy)
      rw [hs1, det_vandermonde_cons (u := x)] at h1
      rw [hs1, det_vandermonde_cons (u := y)] at h2
      have h3 := mul_pos h1 h2
      set VX := (Matrix.vandermonde (Fin.cons a C : Fin (n + 1) → ℝ)).det
      set VY := (Matrix.vandermonde (Fin.cons b D : Fin (n + 1) → ℝ)).det
      have e : m * s x b * ((∏ i, (C i - x)) * (Matrix.vandermonde C).det) * VY *
          (m * s a y * VX * ((∏ i, (D i - y)) * (Matrix.vandermonde D).det)) =
          (s x b * s a y) * (m * m * ((∏ i, (C i - x)) * ∏ i, (D i - y)) * (Matrix.vandermonde C).det *
            (Matrix.vandermonde D).det * VX * VY) := by ring
      rw [e] at h3
      exact pos_of_mul_pos_left h3 (by positivity)
    have hv : 0 < s x y * s a b - s x b * s a y := by
      have h1 := hk.det_mul_vandermonde_pos (inj2 hX hx) (inj2 hY hy)
      rw [hs2, det_vandermonde_cons (u := x), det_vandermonde_cons (u := y)] at h1
      have pp' := prod_sub_mul_prod_sub_pos hx hy
      set VX := (Matrix.vandermonde (Fin.cons a C : Fin (n + 1) → ℝ)).det
      set VY := (Matrix.vandermonde (Fin.cons b D : Fin (n + 1) → ℝ)).det
      set P := ∏ i, ((Fin.cons a C : Fin (n + 1) → ℝ) i - x)
      set Q := ∏ i, ((Fin.cons b D : Fin (n + 1) → ℝ) i - y)
      have e : m * (s x y * s a b - s x b * s a y) * (P * VX) * (Q * VY) =
          (s x y * s a b - s x b * s a y) * (m * (P * Q) * VX * VY) := by ring
      rw [e] at h1
      exact pos_of_mul_pos_left h1 (by positivity)
    have h1 := ih hC hD hCx hDy
    rw [absDet, hs1, abs_of_pos (mul_pos hm hxy), absDet, ← hmd, abs_of_pos hm] at h1
    have h2 : s x y ≤ k x y := le_of_mul_le_mul_left h1 hm
    rw [absDet, hs2, abs_of_pos (mul_pos hm hv), absDet, hs1, abs_of_pos (mul_pos hm h00)]
    calc m * (s x y * s a b - s x b * s a y) ≤ m * (s x y * s a b) := by gcongr; linarith
      _ ≤ m * (k x y * s a b) := by gcongr
      _ = _ := by ring

theorem StrictTotPos.ordDet_snoc_le (hk : StrictTotPos k) (X Y : Fin n → ℝ) (x y : ℝ) :
    ordDet k (Fin.snoc X x : Fin (n + 1) → ℝ) (Fin.snoc Y y : Fin (n + 1) → ℝ) ≤
      ordDet k X Y * ENNReal.ofReal (k x y) := by
  by_cases h : StrictMono (Fin.snoc X x : Fin (n + 1) → ℝ) ∧ StrictMono (Fin.snoc Y y : Fin (n + 1) → ℝ)
  swap; · rw [ordDet_eq_zero _ h]; exact zero_le
  obtain ⟨hX, hx⟩ := strictMono_of_snoc h.1
  obtain ⟨hY, hy⟩ := strictMono_of_snoc h.2
  rw [ordDet_of_strictMono _ h.1 h.2, ordDet_of_strictMono _ hX hY, ← ENNReal.ofReal_mul (hk _ _ _ hX hY).le,
    ← hk.absDet_eq h.1 h.2, absDet_snoc, ← hk.absDet_eq hX hY]
  exact ENNReal.ofReal_le_ofReal (hk.absDet_cons_le hX hY hx hy)

end SGF
