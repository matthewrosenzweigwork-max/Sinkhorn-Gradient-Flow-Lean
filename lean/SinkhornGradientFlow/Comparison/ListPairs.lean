module
public import SinkhornGradientFlow.Comparison.RepeatedLimit
import Mathlib.Tactic

/-! # Lists and functions on `Fin n`

Appendix A.2 (`sc:bridge`) of the manuscript: the determinants for lists with repeated entries in terms of functions on
`Fin n`, and interlacing of a list with the list obtained by inserting one entry. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- the entries of a list as a function on `Fin n` -/
@[expose] def entries (n : ℕ) (X : List ℝ) : Fin n → ℝ := fun i => X.getD i 0

theorem count_take_eq [DecidableEq ℝ] (X : List ℝ) (a : ℝ) {i : ℕ} (hi : i ≤ X.length) :
    (X.take i).count a = ((Finset.range i).filter fun h => X.getD h 0 = a).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < X.length := hi
    rw [List.take_add_one, List.count_append, ih hi'.le, Finset.range_add_one, Finset.filter_insert,
      List.getElem?_eq_getElem hi', List.getD_eq_getElem _ _ hi']
    by_cases h : X[i] = a
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]

theorem runIndex_eq {X : List ℝ} (hX : X.length = n) (i : Fin n) : runIndex X i = entryOrder (entries n X) i := by
  classical
  have h1 : runIndex X i = ((Finset.range i).filter fun h => X.getD h 0 = X.getD i 0).card := by
    rw [← count_take_eq X (X.getD i 0) (by rw [hX]; exact i.2.le), runIndex]
  rw [h1, entryOrder]
  symm
  refine Finset.card_nbij (fun h : Fin n => (h : ℕ)) (fun h hh => ?_) (fun a _ b _ hab => Fin.ext hab) fun h hh => ?_
  · have := (Finset.mem_filter.1 hh).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 this.1, this.2⟩)
  · have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hh)
    have h3 := Finset.mem_range.1 h2.1
    exact ⟨⟨h, h3.trans i.2⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h2.2⟩), rfl⟩

theorem det_listKernel {K : ℝ → ℝ → ℝ} {X Y : List ℝ} (hX : X.length = n) (hY : Y.length = n) :
    (listKernel K X Y).det = detMixed K (entries n X) (entries n Y) := by
  subst hX
  rw [detMixed]
  congr 1
  ext i j
  rw [listKernel, Matrix.of_apply, Matrix.of_apply, runIndex_eq rfl i, runIndex_eq hY j]
  rfl

theorem monotone_entries {X : List ℝ} (hX : X.length = n) (h : X.Pairwise (· ≤ ·)) : Monotone (entries n X) := by
  subst hX
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · simp only [entries, List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]
    exact List.pairwise_iff_getElem.1 h i j i.2 j.2 hlt

theorem abs_entries_le {X : List ℝ} (hX : X.length = n) {L : ℝ} (h : ∀ x ∈ X, x ∈ Icc (-L) L) (i : Fin n) :
    |entries n X i| ≤ L := by
  subst hX
  simp only [entries, List.getD_eq_getElem _ _ i.2]
  exact abs_le.2 (h _ (List.getElem_mem _))

theorem IsListPair.hasMixedDerivs {K : ℝ → ℝ → ℝ} {X Y : List ℝ} (h : IsListPair K X Y) (hX : X.length = n) (i j : Fin n) :
    HasMixedDerivs K (entryOrder (entries n X) i) (entryOrder (entries n Y) j) (entries n X i) (entries n Y j) := by
  have hY : Y.length = n := h.1.symm.trans hX
  have := h.2.2.2 i (by rw [hX]; exact i.2) j (by rw [hY]; exact j.2)
  rw [runIndex_eq hX, runIndex_eq hY] at this
  exact this

/-- insertion of one entry in an increasing list interlaces -/
theorem interlace {X X' : List ℝ} {a : ℝ} (hX : X.length = n) (sX : X.Pairwise (· ≤ ·)) (sX' : X'.Pairwise (· ≤ ·))
    (hp : X'.Perm (a :: X)) : (∀ i : Fin n, entries (n + 1) X' i.castSucc ≤ entries n X i) ∧
      ∀ i : Fin n, entries n X i ≤ entries (n + 1) X' i.succ := by
  classical
  subst hX
  have hl : X'.length = X.length + 1 := by rw [hp.length_eq]; rfl
  have he : X = X'.erase a := by
    have h1 : (X'.erase a).Perm X := by simpa using hp.erase a
    exact (h1.eq_of_pairwise (fun x y _ _ h1 h2 => le_antisymm h1 h2) (sX'.sublist (List.erase_sublist)) sX).symm
  rw [List.erase_eq_eraseIdx_of_idxOf rfl] at he
  set p := X'.idxOf a
  have key (i : Fin X.length) : entries X.length X i = X'.getD i 0 ∨ entries X.length X i = X'.getD (i + 1) 0 := by
    have hi := i.2
    simp only [entries]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by lia : (i : ℕ) < X'.length),
      List.getD_eq_getElem _ _ (by lia : (i : ℕ) + 1 < X'.length)]
    have h3 : X[(i : ℕ)] = (X'.eraseIdx p)[(i : ℕ)]'(by rw [← he]; exact hi) := List.getElem_of_eq he hi
    rw [h3, List.getElem_eraseIdx]
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  have hm := monotone_entries hl sX'
  have hs (i : Fin X.length) : X'.getD i 0 ≤ X'.getD (i + 1) 0 := hm (Fin.castSucc_lt_succ (i := i)).le
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change X'.getD i 0 ≤ _
    rcases key i with h | h <;> rw [h]
    exact hs i
  · change _ ≤ X'.getD (i + 1) 0
    rcases key i with h | h <;> rw [h]
    exact hs i

end SGF
