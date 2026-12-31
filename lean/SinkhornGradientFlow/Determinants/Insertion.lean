module
public import SinkhornGradientFlow.Determinants.Supermodular
import SinkhornGradientFlow.Determinants.LatticeInduction
import Mathlib.Order.Sum.Order
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Insertion of an extreme entry

General supporting lemmas for the comparison of determinants in Appendix A.2 of the manuscript
(l. 11117 ff.). For a strictly totally positive kernel, inserting into the two increasing lists one
entry above all others multiplies the determinant by a factor that decreases in the lists;
inserting one entry below all others multiplies it by a factor that increases.
-/

open Matrix Function

namespace SGF

variable {k : ℝ → ℝ → ℝ} {n : ℕ}

theorem absDet_cons_perm (X Y : Fin n → ℝ) (x y : ℝ) (e : Equiv.Perm (Fin n)) :
    absDet k (Fin.cons x (X ∘ e) : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) =
      absDet k (Fin.cons x X : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) := by
  rw [← absDet_comp_left (Fin.cons x X) _ (Equiv.Perm.decomposeFin.symm (0, e))]
  congr 1
  funext l
  refine Fin.cases (by simp) (fun l => by simp) l

theorem absDet_cons_swap (C : Fin n → ℝ) (Y : Fin (n + 2) → ℝ) (a b : ℝ) :
    absDet k (Fin.cons a (Fin.cons b C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) Y =
      absDet k (Fin.cons b (Fin.cons a C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) Y := by
  rw [← absDet_comp_left (Fin.cons b (Fin.cons a C : Fin (n + 1) → ℝ)) Y
    (Equiv.swap 0 (Fin.succ 0))]
  congr 1
  funext l
  refine Fin.cases (by simp) (fun l => ?_) l
  refine Fin.cases ?_ (fun l => ?_) l
  · rw [Function.comp_apply, Equiv.swap_apply_right]; rfl
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)]; rfl

theorem absDet_cons_swap_right (X : Fin (n + 2) → ℝ) (C : Fin n → ℝ) (a b : ℝ) :
    absDet k X (Fin.cons a (Fin.cons b C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) =
      absDet k X (Fin.cons b (Fin.cons a C : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) := by
  rw [← absDet_flip k, ← absDet_flip k, absDet_cons_swap]

/-- One changed entry of the first list, with an extreme entry inserted in both lists. -/
theorem StrictTotPos.absDet_cons_update (hk : StrictTotPos k) {X Y : Fin n → ℝ} {i : Fin n}
    {s x y : ℝ} (hs : X i < s) (hX : StrictMono X) (hY : StrictMono Y)
    (hX' : StrictMono (update X i s)) :
    ((∀ l, X l < x) → (∀ l, update X i s l < x) → (∀ l, Y l < y) →
      absDet k (Fin.cons x (update X i s) : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) *
          absDet k X Y ≤
        absDet k (Fin.cons x X : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) *
          absDet k (update X i s) Y) ∧
    ((∀ l, x < X l) → (∀ l, x < update X i s l) → (∀ l, y < Y l) →
      absDet k (Fin.cons x X : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) *
          absDet k (update X i s) Y ≤
        absDet k (Fin.cons x (update X i s) : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) *
          absDet k X Y) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  obtain ⟨e, he⟩ := exists_perm_one i
  have hCi (l : Fin m) : e l.succ ≠ i := fun h' =>
    Fin.succ_ne_zero l (e.injective (h'.trans he.symm))
  set C : Fin m → ℝ := fun l => X (e l.succ) with hC
  set D : Fin m → ℝ := Fin.tail Y with hD
  have hYe : Y = (Fin.cons (Y 0) D : Fin (m + 1) → ℝ) := (Fin.cons_self_tail Y).symm
  obtain ⟨M, hM, τ, hτ1, hτ⟩ := hk.exists_compression (C := C) (D := D)
    (hX.injective.comp (e.injective.comp (Fin.succ_injective _)))
    (hY.injective.comp (Fin.succ_injective _))
  have ca (l : Fin m) : C l ≠ X i := fun h => hCi l (hX.injective h)
  have cs (l : Fin m) : C l ≠ s := fun h => hCi l (hX'.injective (by simpa [hCi l] using h))
  have dw (l : Fin m) : D l ≠ Y 0 := cons_ne hY.injective l
  have e1 (Z : Fin (m + 1) → ℝ) (hZ : ∀ l, l ≠ i → Z l = X l) (hi : ∀ l, C l ≠ Z i) :
      absDet k Z Y = M * τ (Z i) (Y 0) := by
    rw [← absDet_comp_left Z Y e, comp_eq_cons he hZ]
    conv_lhs => rw [hYe]
    exact (hτ1 _ _ hi dw).2
  have e2 (Z : Fin (m + 1) → ℝ) (hZ : ∀ l, l ≠ i → Z l = X l) :
      absDet k (Fin.cons x Z : Fin (m + 2) → ℝ) (Fin.cons y Y : Fin (m + 2) → ℝ) =
      absDet k (Fin.cons x (Fin.cons (Z i) C : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ)
        (Fin.cons y (Fin.cons (Y 0) D : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ) := by
    rw [← absDet_cons_perm Z Y x y e, comp_eq_cons he hZ, ← hYe]
  have hsi : update X i s i = s := update_self _ _ _
  have hu : ∀ l, l ≠ i → update X i s l = X l := fun l hl => update_of_ne hl _ _
  rw [e1 X (fun _ _ => rfl) ca, e1 _ hu (by rwa [hsi]), e2 X (fun _ _ => rfl), e2 _ hu, hsi]
  refine ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · have cx (l : Fin m) : C l ≠ x := (h1 _).ne
    have dy (l : Fin m) : D l ≠ y := (h3 _).ne
    have hsx : s < x := by simpa using h2 i
    rw [absDet_cons_swap, absDet_cons_swap_right, absDet_cons_swap (a := x) (b := X i),
      absDet_cons_swap_right (a := y),
      (hτ _ _ _ _ cs cx dw dy hsx (h3 0)).2, (hτ _ _ _ _ ca cx dw dy (h1 i) (h3 0)).2]
    have := mul_pos (mul_pos hM hM) (mul_pos (hτ1 x (Y 0) cx dw).1
      (hτ _ _ _ _ ca cs dw dy hs (h3 0)).1)
    linarith
  · have cx (l : Fin m) : C l ≠ x := (h1 _).ne'
    have dy (l : Fin m) : D l ≠ y := (h3 _).ne'
    have hsx : x < s := by simpa using h2 i
    rw [(hτ _ _ _ _ cx cs dy dw hsx (h3 0)).2, (hτ _ _ _ _ cx ca dy dw (h1 i) (h3 0)).2]
    have := mul_pos (mul_pos hM hM) (mul_pos (hτ1 x (Y 0) cx dw).1
      (hτ _ _ _ _ ca cs dy dw hs (h3 0)).1)
    linarith

theorem strictMono_cons {X : Fin n → ℝ} {x : ℝ} (hX : StrictMono X) (h : ∀ l, x < X l) :
    StrictMono (Fin.cons x X : Fin (n + 1) → ℝ) := by
  intro a b
  refine Fin.cases (fun hab => ?_) (fun a => ?_) a
  · obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 hab)
    simpa using h b
  · refine Fin.cases (fun hab => absurd hab (Fin.not_lt_zero _)) (fun b hab => ?_) b
    simpa using hX (Fin.succ_lt_succ_iff.1 hab)

theorem strictMono_snoc {X : Fin n → ℝ} {x : ℝ} (hX : StrictMono X) (h : ∀ l, X l < x) :
    StrictMono (Fin.snoc X x : Fin (n + 1) → ℝ) := by
  intro a b
  refine Fin.lastCases (fun hab => absurd hab (Fin.le_last _).not_gt) (fun a => ?_) a
  refine Fin.lastCases (fun _ => by simpa using h a) (fun b hab => ?_) b
  simpa using hX (Fin.castSucc_lt_castSucc_iff.1 hab)

theorem absDet_snoc (X Y : Fin n → ℝ) (x y : ℝ) :
    absDet k (Fin.snoc X x : Fin (n + 1) → ℝ) (Fin.snoc Y y : Fin (n + 1) → ℝ) =
      absDet k (Fin.cons x X : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) := by
  rw [Fin.snoc_eq_cons_rotate, Fin.snoc_eq_cons_rotate]
  exact absDet_comp_equiv k _ _ (finRotate _) (finRotate _)

theorem mul_le_of_div {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) : a * d ≤ c * b ↔ a / b ≤ c / d :=
  (div_le_div_iff₀ hb hd).symm

/-- The quotient of the two determinants increases with a lower extreme entry and decreases with an
upper one. -/
theorem StrictTotPos.cons_monotone (hk : StrictTotPos k) {X Y U V : Fin n → ℝ} {x y : ℝ}
    (hX : StrictMono X) (hY : StrictMono Y) (hU : StrictMono U) (hV : StrictMono V)
    (hXU : X ≤ U) (hYV : Y ≤ V) :
    ((∀ l, U l < x) → (∀ l, V l < y) →
      absDet k (Fin.cons x U : Fin (n + 1) → ℝ) (Fin.cons y V : Fin (n + 1) → ℝ) / absDet k U V ≤
      absDet k (Fin.cons x X : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) / absDet k X Y) ∧
    ((∀ l, x < X l) → (∀ l, y < Y l) →
      absDet k (Fin.cons x X : Fin (n + 1) → ℝ) (Fin.cons y Y : Fin (n + 1) → ℝ) / absDet k X Y ≤
      absDet k (Fin.cons x U : Fin (n + 1) → ℝ) (Fin.cons y V : Fin (n + 1) → ℝ) /
        absDet k U V) := by
  have hpos {Z W : Fin n → ℝ} (hZ : StrictMono Z) (hW : StrictMono W) : 0 < absDet k Z W := by
    rw [hk.absDet_eq hZ hW]; exact hk n _ _ hZ hW
  set r : (Fin n ⊕ Fin n → ℝ) → ℝ := fun z =>
    absDet k (Fin.cons x (z ∘ Sum.inl) : Fin (n + 1) → ℝ)
      (Fin.cons y (z ∘ Sum.inr) : Fin (n + 1) → ℝ) / absDet k (z ∘ Sum.inl) (z ∘ Sum.inr) with hr
  have hle : Sum.elim X Y ≤ Sum.elim U V := by
    rintro (i | i); exacts [hXU i, hYV i]
  refine ⟨fun hx hy => ?_, fun hx hy => ?_⟩
  · have := monotone_of_update (S := {z | (∀ l, z (Sum.inl l) < x) ∧ ∀ l, z (Sum.inr l) < y})
      ⟨fun p _ q hq z hz => ⟨fun l => (hz.2 _).trans_lt (hq.1 l), fun l =>
        (hz.2 _).trans_lt (hq.2 l)⟩⟩ (g := fun z => -r z) (fun z i s h0 h1 hs hz hz' => ?_)
      (p := Sum.elim X Y) (q := Sum.elim U V)
      (strictMono_sum_iff.2 ⟨hX, hY⟩) (strictMono_sum_iff.2 ⟨hU, hV⟩) hle
      ⟨fun l => (hXU l).trans_lt (hx l), fun l => (hYV l).trans_lt (hy l)⟩ ⟨hx, hy⟩
    · exact neg_le_neg_iff.1 this
    · rw [strictMono_sum_iff] at h0 h1
      rw [neg_le_neg_iff, hr]
      have z1 : ∀ l, (z ∘ Sum.inl) l < x := hz.1
      have z2 : ∀ l, (z ∘ Sum.inr) l < y := hz.2
      have z3 : ∀ l, (update z i s ∘ Sum.inl) l < x := hz'.1
      have z4 : ∀ l, (update z i s ∘ Sum.inr) l < y := hz'.2
      rcases i with i | i <;>
        simp only [update_inl_inl, update_inr_inr, update_inl_inr, update_inr_inl]
          at h0 h1 z3 z4 ⊢
      · rw [← mul_le_of_div (hpos h1.1 h0.2) (hpos h0.1 h0.2)]
        exact (hk.absDet_cons_update hs h0.1 h0.2 h1.1).1 z1 z3 z2
      · rw [← mul_le_of_div (hpos h0.1 h1.2) (hpos h0.1 h0.2)]
        simp only [← absDet_flip k]
        exact (hk.flip.absDet_cons_update hs h0.2 h0.1 h1.2).1 z2 z4 z1
  · refine monotone_of_update (S := {z | (∀ l, x < z (Sum.inl l)) ∧ ∀ l, y < z (Sum.inr l)})
      ⟨fun p hp q _ z hz => ⟨fun l => (hp.1 l).trans_le (hz.1 _), fun l =>
        (hp.2 l).trans_le (hz.1 _)⟩⟩ (g := r) (fun z i s h0 h1 hs hz hz' => ?_)
      (p := Sum.elim X Y) (q := Sum.elim U V)
      (strictMono_sum_iff.2 ⟨hX, hY⟩) (strictMono_sum_iff.2 ⟨hU, hV⟩) hle ⟨hx, hy⟩
      ⟨fun l => (hx l).trans_le (hXU l), fun l => (hy l).trans_le (hYV l)⟩
    rw [strictMono_sum_iff] at h0 h1
    rw [hr]
    have z1 : ∀ l, x < (z ∘ Sum.inl) l := hz.1
    have z2 : ∀ l, y < (z ∘ Sum.inr) l := hz.2
    have z3 : ∀ l, x < (update z i s ∘ Sum.inl) l := hz'.1
    have z4 : ∀ l, y < (update z i s ∘ Sum.inr) l := hz'.2
    rcases i with i | i <;>
      simp only [update_inl_inl, update_inr_inr, update_inl_inr, update_inr_inl] at h0 h1 z3 z4 ⊢
    · rw [← mul_le_of_div (hpos h0.1 h0.2) (hpos h1.1 h0.2)]
      exact (hk.absDet_cons_update hs h0.1 h0.2 h1.1).2 z1 z3 z2
    · rw [← mul_le_of_div (hpos h0.1 h0.2) (hpos h0.1 h1.2)]
      simp only [← absDet_flip k]
      exact (hk.flip.absDet_cons_update hs h0.2 h0.1 h1.2).2 z2 z4 z1

public section

/-- **Insertion of a top entry.** The factor by which the determinant changes when an entry above
all others is added to each list decreases in the two lists. -/
theorem StrictTotPos.det_snoc_div_le (hk : StrictTotPos k) {X Y U V : Fin n → ℝ} {x y : ℝ}
    (hX : StrictMono X) (hY : StrictMono Y) (hU : StrictMono U) (hV : StrictMono V)
    (hXU : X ≤ U) (hYV : Y ≤ V) (hx : ∀ l, U l < x) (hy : ∀ l, V l < y) :
    (Matrix.of fun i j => k ((Fin.snoc U x : Fin (n + 1) → ℝ) i)
        ((Fin.snoc V y : Fin (n + 1) → ℝ) j)).det / (Matrix.of fun i j => k (U i) (V j)).det ≤
      (Matrix.of fun i j => k ((Fin.snoc X x : Fin (n + 1) → ℝ) i)
        ((Fin.snoc Y y : Fin (n + 1) → ℝ) j)).det /
          (Matrix.of fun i j => k (X i) (Y j)).det := by
  have hx' := fun l => (hXU l).trans_lt (hx l)
  have hy' := fun l => (hYV l).trans_lt (hy l)
  rw [← hk.absDet_eq hX hY, ← hk.absDet_eq hU hV,
    ← hk.absDet_eq (strictMono_snoc hX hx') (strictMono_snoc hY hy'),
    ← hk.absDet_eq (strictMono_snoc hU hx) (strictMono_snoc hV hy), absDet_snoc, absDet_snoc]
  exact (hk.cons_monotone hX hY hU hV hXU hYV).1 hx hy

/-- **Insertion of a bottom entry.** The factor by which the determinant changes when an entry below
all others is added to each list increases in the two lists. -/
theorem StrictTotPos.det_cons_div_le (hk : StrictTotPos k) {X Y U V : Fin n → ℝ} {x y : ℝ}
    (hX : StrictMono X) (hY : StrictMono Y) (hU : StrictMono U) (hV : StrictMono V)
    (hXU : X ≤ U) (hYV : Y ≤ V) (hx : ∀ l, x < X l) (hy : ∀ l, y < Y l) :
    (Matrix.of fun i j => k ((Fin.cons x X : Fin (n + 1) → ℝ) i)
        ((Fin.cons y Y : Fin (n + 1) → ℝ) j)).det / (Matrix.of fun i j => k (X i) (Y j)).det ≤
      (Matrix.of fun i j => k ((Fin.cons x U : Fin (n + 1) → ℝ) i)
        ((Fin.cons y V : Fin (n + 1) → ℝ) j)).det /
          (Matrix.of fun i j => k (U i) (V j)).det := by
  have hx' := fun l => (hx l).trans_le (hXU l)
  have hy' := fun l => (hy l).trans_le (hYV l)
  rw [← hk.absDet_eq hX hY, ← hk.absDet_eq hU hV,
    ← hk.absDet_eq (strictMono_cons hX hx) (strictMono_cons hY hy),
    ← hk.absDet_eq (strictMono_cons hU hx') (strictMono_cons hV hy')]
  exact (hk.cons_monotone hX hY hU hV hXU hYV).2 hx hy

end

end SGF
