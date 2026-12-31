module
public import SinkhornGradientFlow.Interval.TupleDet
import Mathlib.Tactic

/-! # The list `X = (x₁, x₁, …, x_N, x_N)`

Manuscript lines 11673-11690, as a tuple of points and orders. -/

public section
open Set
namespace SGF

/-- the list with every point of a finite set taken twice -/
theorem exists_siteTuple (F : Finset ℝ) (hF : F.Nonempty) : ∃ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), m + 1 = 2 * F.card ∧
    (∀ i j, i < j → LexLT (t i) (t j)) ∧ (∀ a, (∃ k, t k = a) ↔ a.1 ∈ F ∧ a.2 ≤ 1) ∧ ∀ k, (t k).2 = 1 → Odd (k : ℕ) := by
  have hN : 0 < F.card := hF.card_pos
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 2 * F.card := ⟨2 * F.card - 1, by lia⟩
  let x := F.orderEmbOfFin rfl
  have hk (k : Fin (m + 1)) : (k : ℕ) / 2 < F.card := by have := k.2; lia
  refine ⟨m, fun k => (x ⟨k / 2, hk k⟩, k % 2), hm, fun i j hij => ?_, fun a => ⟨?_, fun ha => ?_⟩, fun k h => Nat.odd_iff.2 h⟩
  · have hij' : (i : ℕ) < j := hij
    rcases (Nat.div_le_div_right (c := 2) hij'.le).eq_or_lt with h | h
    · refine .inr ⟨by simp only [h], ?_⟩
      simp only; lia
    · exact .inl (x.strictMono h)
  · rintro ⟨k, rfl⟩
    refine ⟨F.orderEmbOfFin_mem rfl _, ?_⟩
    simp only; lia
  · obtain ⟨i, hi⟩ : ∃ i, x i = a.1 := by
      have : a.1 ∈ Set.range x := by rw [Finset.range_orderEmbOfFin]; exact ha.1
      exact this
    have hi2 := i.2
    have h2 := ha.2
    refine ⟨⟨2 * i + a.2, by lia⟩, Prod.ext ?_ ?_⟩
    · simp only
      rw [← hi]
      congr 1
      refine Fin.ext ?_
      simp only; lia
    · simp only; lia

theorem injective_of_lex {n : ℕ} {t : Fin n → ℝ × ℕ} (hs : ∀ i j, i < j → LexLT (t i) (t j)) : Function.Injective t := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · rcases hs i j h with h1 | h1 <;> rw [hij] at h1
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h1.2
  · rcases hs j i h with h1 | h1 <;> rw [hij] at h1
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h1.2

variable {m : ℕ} {t : Fin (m + 1) → ℝ × ℕ} {F : Finset ℝ} (ls : ∀ i j, i < j → LexLT (t i) (t j))
  (hr : ∀ a, (∃ k, t k = a) ↔ a.1 ∈ F ∧ a.2 ≤ 1)
include ls hr

theorem isRunTuple_site : IsRunTuple t := by
  refine ⟨injective_of_lex ls, fun i r hri => ?_⟩
  obtain ⟨h1, h2⟩ := (hr (t i)).1 ⟨i, rfl⟩
  exact (hr _).2 ⟨h1, by simp only; lia⟩

/-- the list with the second copy of a point removed -/
theorem isRunTuple_site_succAbove {k : Fin (m + 1)} (hk : (t k).2 = 1) : IsRunTuple (t ∘ k.succAbove) := by
  refine ⟨(injective_of_lex ls).comp Fin.succAbove_right_injective, fun i r hri => ?_⟩
  obtain ⟨h1, h2⟩ := (hr (t (k.succAbove i))).1 ⟨_, rfl⟩
  have hri' : r < (t (k.succAbove i)).2 := hri
  obtain ⟨j, hj⟩ := (hr ((t (k.succAbove i)).1, r)).2 ⟨h1, by simp only; lia⟩
  have hjk : j ≠ k := by
    rintro rfl
    rw [hj] at hk
    simp only at hk; lia
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
  exact ⟨j', hj⟩

end SGF
