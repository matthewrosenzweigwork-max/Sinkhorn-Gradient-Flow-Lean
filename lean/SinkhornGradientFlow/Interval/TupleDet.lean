module
public import SinkhornGradientFlow.Comparison.DeterminantComparison
import Mathlib.Tactic

/-! # Determinants for unordered lists of points and orders

Manuscript lines 11795-11830 ("Reordering accounts for the absolute values"): a tuple of pairs (point, order of
differentiation) in which the lower orders at each point also occur is, after sorting, one of the lists of Section A.2. -/

@[expose] public section
open Set
namespace SGF
variable {n : ℕ}

/-- the pairs are different, and with `(x, r)` every `(x, r')`, `r' < r`, occurs -/
def IsRunTuple (t : Fin n → ℝ × ℕ) : Prop :=
  Function.Injective t ∧ ∀ i, ∀ r < (t i).2, ∃ j, t j = ((t i).1, r)

/-- the lexicographic order -/
def LexLT (a b : ℝ × ℕ) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

/-- `K(s, t)` for tuples of points and orders -/
noncomputable def tupMat {ι κ : Type*} (K : ℝ → ℝ → ℝ) (s : ι → ℝ × ℕ) (t : κ → ℝ × ℕ) : Matrix ι κ ℝ :=
  .of fun i j => mixedDeriv K (s i).2 (t j).2 (s i).1 (t j).1

/-- the points of a tuple -/
def pts (t : Fin n → ℝ × ℕ) : List ℝ := List.ofFn fun i => (t i).1

/-- the ratio of the determinants of two kernels -/
noncomputable def tupRatio (D : ℝ → ℝ → ℝ) (s t : Fin n → ℝ × ℕ) : ℝ :=
  |(tupMat (bridgeKernel D) s t).det| / |(tupMat (heatPair 1) s t).det|

theorem entryOrder_of_lex {t : Fin n → ℝ × ℕ} (ht : IsRunTuple t) (hs : ∀ i j, i < j → LexLT (t i) (t j)) (i : Fin n) :
    entryOrder (fun i => (t i).1) i = (t i).2 := by
  rw [entryOrder, ← Finset.card_range (t i).2]
  refine Finset.card_nbij (fun h : Fin n => (t h).2) (fun h hh => ?_) (fun a ha b hb hab => ht.1 (Prod.ext ?_ hab)) fun r hr => ?_
  · have h1 := (Finset.mem_filter.1 hh).2
    rcases hs h i h1.1 with h2 | h2
    · exact absurd h1.2 h2.ne
    · exact Finset.mem_coe.2 (Finset.mem_range.2 h2.2)
  · exact (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2.2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2.2.symm
  · have hr' := Finset.mem_range.1 (Finset.mem_coe.1 hr)
    obtain ⟨j, hj⟩ := ht.2 i r hr'
    refine ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, by rw [hj]⟩), by simp only [hj]⟩
    by_contra hlt
    rcases (not_lt.1 hlt).eq_or_lt with h | h
    · subst h; rw [hj] at hr'; exact lt_irrefl _ hr'
    · rcases hs i j h with h2 | h2 <;> rw [hj] at h2
      · exact lt_irrefl _ h2
      · exact lt_asymm h2.2 hr'

theorem monotone_of_lex {t : Fin n → ℝ × ℕ} (hs : ∀ i j, i < j → LexLT (t i) (t j)) : Monotone fun i => (t i).1 := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · rcases hs i j h with h | h
    · exact h.le
    · exact h.1.le

theorem IsRunTuple.comp {t : Fin n → ℝ × ℕ} (ht : IsRunTuple t) (e : Equiv.Perm (Fin n)) : IsRunTuple (t ∘ e) :=
  ⟨ht.1.comp e.injective, fun i r hr => by
    obtain ⟨j, hj⟩ := ht.2 (e i) r hr
    exact ⟨e.symm j, by simpa using hj⟩⟩

/-- sorting -/
theorem IsRunTuple.exists_sort {t : Fin n → ℝ × ℕ} (ht : IsRunTuple t) :
    ∃ e : Equiv.Perm (Fin n), ∀ i j, i < j → LexLT (t (e i)) (t (e j)) := by
  let f : Fin n → ℝ ×ₗ ℕ := fun i => toLex (t i)
  refine ⟨Tuple.sort f, fun i j hij => ?_⟩
  have h1 : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := Tuple.monotone_sort f hij.le
  have h2 : f (Tuple.sort f i) ≠ f (Tuple.sort f j) := fun h => hij.ne ((Tuple.sort f).injective (ht.1 h))
  exact Prod.Lex.toLex_lt_toLex.1 (h1.lt_of_ne h2)

theorem entries_ofFn (f : Fin n → ℝ) : entries n (List.ofFn f) = f := by
  funext i
  rw [entries, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem sorted_ofFn {f : Fin n → ℝ} (hf : Monotone f) : (List.ofFn f).Pairwise (· ≤ ·) :=
  List.pairwise_ofFn.2 fun _ _ h => hf h.le

theorem detMixed_eq {K : ℝ → ℝ → ℝ} {s t : Fin n → ℝ × ℕ} (hs : IsRunTuple s) (ht : IsRunTuple t)
    (ls : ∀ i j, i < j → LexLT (s i) (s j)) (lt : ∀ i j, i < j → LexLT (t i) (t j)) :
    detMixed K (fun i => (s i).1) (fun i => (t i).1) = (tupMat K s t).det := by
  rw [detMixed, tupMat]
  congr 1
  ext i j
  simp only [Matrix.of_apply, entryOrder_of_lex hs ls, entryOrder_of_lex ht lt]

section
variable {D : ℝ → ℝ → ℝ} (hK : ∀ r ≤ 1, ∀ c ≤ 1, ∀ x y, HasMixedDerivs (bridgeKernel D) r c x y)
include hK

theorem isListPair_of_lex {s t : Fin n → ℝ × ℕ} (hs : IsRunTuple s) (ht : IsRunTuple t)
    (ls : ∀ i j, i < j → LexLT (s i) (s j)) (lt : ∀ i j, i < j → LexLT (t i) (t j)) (os : ∀ i, (s i).2 ≤ 1) (ot : ∀ i, (t i).2 ≤ 1) :
    IsListPair (bridgeKernel D) (pts s) (pts t) := by
  have ls' : (pts s).length = n := by simp [pts]
  have lt' : (pts t).length = n := by simp [pts]
  refine ⟨ls'.trans lt'.symm, sorted_ofFn (monotone_of_lex ls), sorted_ofFn (monotone_of_lex lt), fun i hi j hj => ?_⟩
  rw [ls'] at hi; rw [lt'] at hj
  have e1 := runIndex_eq ls' ⟨i, hi⟩
  have e2 := runIndex_eq lt' ⟨j, hj⟩
  rw [pts, entries_ofFn, entryOrder_of_lex hs ls] at e1
  rw [pts, entries_ofFn, entryOrder_of_lex ht lt] at e2
  exact hK _ (e1.trans_le (os _)) _ (e2.trans_le (ot _)) _ _

theorem exists_listPair {s t : Fin n → ℝ × ℕ} (hs : IsRunTuple s) (ht : IsRunTuple t) (os : ∀ i, (s i).2 ≤ 1) (ot : ∀ i, (t i).2 ≤ 1) :
    ∃ X Y : List ℝ, IsListPair (bridgeKernel D) X Y ∧ X.Perm (pts s) ∧ Y.Perm (pts t) ∧
      ∀ K, |(tupMat K s t).det| = |(listKernel K X Y).det| := by
  obtain ⟨e, he⟩ := hs.exists_sort
  obtain ⟨e', he'⟩ := ht.exists_sort
  refine ⟨pts (s ∘ e), pts (t ∘ e'), isListPair_of_lex hK (hs.comp e) (ht.comp e') he he' (fun i => os _) (fun i => ot _),
    Equiv.Perm.ofFn_comp_perm e fun i => (s i).1, Equiv.Perm.ofFn_comp_perm e' fun i => (t i).1, fun K => ?_⟩
  rw [det_listKernel (n := n) (by simp [pts]) (by simp [pts]), pts, pts, entries_ofFn, entries_ofFn,
    detMixed_eq (hs.comp e) (ht.comp e') he he', ← Matrix.abs_det_submatrix_equiv_equiv e e']
  rfl

end

/-- the comparison of Section A.2 for unordered tuples -/
theorem exists_tupRatio_compare (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ D : ℝ → ℝ → ℝ, IsBridgePotential C D →
    (∀ r ≤ 1, ∀ c ≤ 1, ∀ x y, HasMixedDerivs (bridgeKernel D) r c x y) →
    (∀ (n : ℕ) (s t : Fin n → ℝ × ℕ), IsRunTuple s → IsRunTuple t → (∀ i, (s i).2 ≤ 1) → (∀ i, (t i).2 ≤ 1) →
      (tupMat (bridgeKernel D) s t).det ≠ 0 ∧ (tupMat (heatPair 1) s t).det ≠ 0 ∧
      ((∀ i j, i < j → LexLT (s i) (s j)) → (∀ i j, i < j → LexLT (t i) (t j)) → 0 < (tupMat (bridgeKernel D) s t).det)) ∧
    ∀ (L : ℝ) (N n n' : ℕ) (s t : Fin n → ℝ × ℕ) (s' t' : Fin n' → ℝ × ℕ), 2 ≤ L → n ≤ N → n' ≤ N →
      IsRunTuple s → IsRunTuple t → IsRunTuple s' → IsRunTuple t' →
      (∀ i, (s i).2 ≤ 1) → (∀ i, (t i).2 ≤ 1) → (∀ i, (s' i).2 ≤ 1) → (∀ i, (t' i).2 ≤ 1) →
      (∀ i, |(s i).1| ≤ L) → (∀ i, |(t i).1| ≤ L) → (∀ i, |(s' i).1| ≤ L) → (∀ i, |(t' i).1| ≤ L) →
      ((∃ a b, (pts s').Perm (a :: pts s) ∧ (pts t').Perm (b :: pts t)) ∨
        (∃ l a a', (pts s).Perm (a :: l) ∧ (pts s').Perm (a' :: l) ∧ (pts t').Perm (pts t)) ∨
        ∃ l b b', (pts t).Perm (b :: l) ∧ (pts t').Perm (b' :: l) ∧ (pts s').Perm (pts s)) →
      |Real.log (tupRatio D s' t') - Real.log (tupRatio D s t)| ≤ C' * (L + √(N * Real.log (2 + N + L))) := by
  obtain ⟨C', hC'⟩ := determinant_comparison C
  refine ⟨max C' 0, le_max_right _ _, fun D hD hK => ⟨fun n s t hs ht os ot => ?_, fun L N n n' s t s' t' hL hn hn' hs ht hs' ht' os ot os' ot' bs bt bs' bt' hst => ?_⟩⟩
  · obtain ⟨X, Y, hXY, -, -, h⟩ := exists_listPair hK hs ht os ot
    have h1 := (hC' D hD).1 X Y hXY
    refine ⟨fun h0 => ?_, fun h0 => ?_, fun ls lt => ?_⟩
    · have := h (bridgeKernel D); rw [h0, abs_zero, abs_of_pos h1.1] at this; exact h1.1.ne this
    · have := h (heatPair 1); rw [h0, abs_zero] at this
      exact h1.2.ne' (abs_eq_zero.1 this.symm)
    · have h2 := ((hC' D hD).1 _ _ (isListPair_of_lex hK hs ht ls lt os ot)).1
      rwa [det_listKernel (n := n) (by simp [pts]) (by simp [pts]), pts, pts, entries_ofFn, entries_ofFn, detMixed_eq hs ht ls lt] at h2
  · obtain ⟨X, Y, hXY, pX, pY, h⟩ := exists_listPair hK hs ht os ot
    obtain ⟨X', Y', hXY', pX', pY', h'⟩ := exists_listPair hK hs' ht' os' ot'
    have hr : detRatio D X Y = tupRatio D s t := by
      have h1 := (hC' D hD).1 X Y hXY
      rw [tupRatio, h, h, abs_of_pos h1.1, detRatio]
      congr 1
      exact (abs_of_pos h1.2).symm
    have hr' : detRatio D X' Y' = tupRatio D s' t' := by
      have h1 := (hC' D hD).1 X' Y' hXY'
      rw [tupRatio, h', h', abs_of_pos h1.1, detRatio]
      congr 1
      exact (abs_of_pos h1.2).symm
    have lX : X.length = n := by rw [pX.length_eq]; simp [pts]
    have lX' : X'.length = n' := by rw [pX'.length_eq]; simp [pts]
    have hmem {k : ℕ} {u : Fin k → ℝ × ℕ} (hu : ∀ i, |(u i).1| ≤ L) {Z : List ℝ} (hZ : Z.Perm (pts u)) : ∀ x ∈ Z, x ∈ Icc (-L) L := by
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (hZ.mem_iff.1 hx)
      exact abs_le.1 (hu i)
    have huniq {A B : List ℝ} (hA : A.Pairwise (· ≤ ·)) (hB : B.Pairwise (· ≤ ·)) (hp : A.Perm B) : A = B :=
      hp.eq_of_pairwise (fun x y _ _ h1 h2 => le_antisymm h1 h2) hA hB
    have h1 := ((hC' D hD).2 L N hL).1 X Y X' Y' hXY hXY' (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact hmem bs pX x hx
        · exact hmem bt pY x hx
        · exact hmem bs' pX' x hx
        · exact hmem bt' pY' x hx) (lX.trans_le hn) (lX'.trans_le hn') (by
        rcases hst with ⟨a, b, h1, h2⟩ | ⟨l, a, a', h1, h2, h3⟩ | ⟨l, b, b', h1, h2, h3⟩
        · exact .inl ⟨a, b, pX'.trans (h1.trans (pX.symm.cons a)), pY'.trans (h2.trans (pY.symm.cons b))⟩
        · exact .inr (.inl ⟨l, a, a', pX.trans h1, pX'.trans h2, huniq hXY'.2.2.1 hXY.2.2.1 (pY'.trans (h3.trans pY.symm))⟩)
        · exact .inr (.inr ⟨l, b, b', pY.trans h1, pY'.trans h2, huniq hXY'.2.1 hXY.2.1 (pX'.trans (h3.trans pX.symm))⟩))
    rw [hr, hr'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end SGF
