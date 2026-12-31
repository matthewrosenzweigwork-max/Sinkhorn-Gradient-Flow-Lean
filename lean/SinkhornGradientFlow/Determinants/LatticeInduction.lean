module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# From one or two coordinates to all coordinates

General supporting lemmas for Appendix A.2 of the manuscript. The set of strictly monotone
functions from a finite partial order to `ℝ` is a sublattice. A positive function on it that
satisfies the log-supermodular inequality for changes of two coordinates satisfies it for all pairs,
and a function that increases in each coordinate separately is increasing.
-/

public section

namespace SGF

variable {ι : Type*} [PartialOrder ι]

theorem strictMono_inf {p q : ι → ℝ} (hp : StrictMono p) (hq : StrictMono q) :
    StrictMono (p ⊓ q) := fun _ _ h => min_lt_min (hp h) (hq h)

theorem strictMono_sup {p q : ι → ℝ} (hp : StrictMono p) (hq : StrictMono q) :
    StrictMono (p ⊔ q) := fun _ _ h => max_lt_max (hp h) (hq h)

/-- Raising `m` to `p` at one coordinate that is maximal among those where they differ keeps the
order. -/
theorem strictMono_update [DecidableEq ι] {m p : ι → ℝ} (hm : StrictMono m) (hp : StrictMono p)
    (hmp : m ≤ p) {a : ι} (ha : ∀ j, a < j → m j = p j) :
    StrictMono (Function.update m a (p a)) := by
  intro i j hij
  rcases eq_or_ne i a with rfl | hi
  · rw [Function.update_self, Function.update_of_ne hij.ne', ha j hij]
    exact hp hij
  · rcases eq_or_ne j a with rfl | hj
    · rw [Function.update_self, Function.update_of_ne hi]
      exact (hmp i).trans_lt (hp hij)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]
      exact hm hij

/-- A function on strictly monotone lists that increases in each coordinate is increasing. -/
theorem monotone_of_update [Finite ι] [DecidableEq ι] {S : Set (ι → ℝ)} (hS : S.OrdConnected)
    {g : (ι → ℝ) → ℝ}
    (h : ∀ z i s, StrictMono z → StrictMono (Function.update z i s) → z i < s → z ∈ S →
      Function.update z i s ∈ S → g z ≤ g (Function.update z i s))
    {p q : ι → ℝ} (hp : StrictMono p) (hq : StrictMono q) (hpq : p ≤ q) (hpS : p ∈ S)
    (hqS : q ∈ S) : g p ≤ g q := by
  classical
  cases nonempty_fintype ι
  obtain ⟨N, hN⟩ : ∃ N, N = (Finset.univ.filter fun i => p i < q i).card := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing p with
  | _ N ih =>
    rcases (Finset.univ.filter fun i => p i < q i).eq_empty_or_nonempty with h0 | h0
    · have : p = q := by
        funext i
        by_contra hne
        have : i ∈ Finset.univ.filter fun i => p i < q i := by
          simpa using lt_of_le_of_ne (hpq i) hne
        simp [h0] at this
      rw [this]
    · obtain ⟨a, ha⟩ := Finset.exists_maximal h0
      have ha1 : p a < q a := by simpa using ha.prop
      have ha2 : ∀ j, a < j → p j = q j := fun j hj => by
        by_contra hne
        exact absurd (ha.le_of_ge (y := j) (by simpa using lt_of_le_of_ne (hpq j) hne) hj.le)
          hj.not_ge
      have hu := strictMono_update hp hq hpq ha2
      have hle1 : p ≤ Function.update p a (q a) := by
        intro i; rcases eq_or_ne i a with rfl | hi
        · simpa using ha1.le
        · simp [hi]
      have hle2 : Function.update p a (q a) ≤ q := by
        intro i; rcases eq_or_ne i a with rfl | hi
        · simp
        · simpa [hi] using hpq i
      have huS := hS.out hpS hqS ⟨hle1, hle2⟩
      refine (h p a (q a) hp hu ha1 hpS huS).trans (ih _ ?_ hu hle2 huS rfl)
      rw [hN]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun he => ?_⟩)
      · have := (Finset.mem_filter.1 hi).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hle1 i).trans_lt this⟩
      · have : a ∈ Finset.univ.filter fun i => p i < q i := by simpa using ha1
        rw [← he] at this
        simp at this

/-- **Two coordinates suffice.** A positive function on strictly monotone lists that satisfies the
log-supermodular inequality for two changed coordinates satisfies it for all pairs. -/
theorem logSupermodular_of_update [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : ∀ z, StrictMono z → 0 < f z)
    (h : ∀ z i j s t, i ≠ j → z i < s → z j < t → StrictMono z →
      StrictMono (Function.update z i s) → StrictMono (Function.update z j t) →
      StrictMono (Function.update (Function.update z i s) j t) →
      f (Function.update z i s) * f (Function.update z j t) ≤
        f z * f (Function.update (Function.update z i s) j t))
    {p q : ι → ℝ} (hp : StrictMono p) (hq : StrictMono q) :
    f p * f q ≤ f (p ⊓ q) * f (p ⊔ q) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨N, hN⟩ : ∃ N, N = (Finset.univ.filter fun i => p i ≠ q i).card := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing p q with
  | _ N ih =>
    -- one coordinate can be split off on the side of `p` when `p` exceeds `q` at least twice
    have split : ∀ {p q : ι → ℝ}, StrictMono p → StrictMono q →
        N = (Finset.univ.filter fun i => p i ≠ q i).card → ∀ a b, a ≠ b → q a < p a →
        q b < p b → (∀ j, a < j → ¬ q j < p j) → f p * f q ≤ f (p ⊓ q) * f (p ⊔ q) := by
      intro p q hp hq hN a b hab ha hb hmax
      set p' := Function.update (p ⊓ q) a (p a) with hp'
      have hp's : StrictMono p' := strictMono_update (strictMono_inf hp hq) hp inf_le_left
        fun j hj => inf_eq_left.2 (not_lt.1 (hmax j hj))
      have hp'v (i : ι) (hi : i ≠ a) : p' i = p i ⊓ q i := by simp [hp', hi]
      have hp'a : p' a = p a := by simp [hp']
      have hp'p : p' ≤ p := fun i => by
        rcases eq_or_ne i a with rfl | hi
        · rw [hp'a]
        · rw [hp'v i hi]; exact inf_le_left
      have e1 : p' ⊓ q = p ⊓ q := by
        funext i
        change p' i ⊓ q i = p i ⊓ q i
        rcases eq_or_ne i a with rfl | hi
        · rw [hp'a]
        · rw [hp'v i hi]; simp
      have e2 : p ⊔ (p' ⊔ q) = p ⊔ q := by rw [← sup_assoc, sup_eq_left.2 hp'p]
      have e3 : p ⊓ (p' ⊔ q) = p' := by
        rw [inf_sup_left, inf_eq_right.2 hp'p, ← e1]
        exact sup_eq_left.2 inf_le_left
      have hr := strictMono_sup hp's hq
      have c1 : (Finset.univ.filter fun i => p' i ≠ q i).card < N := by
        rw [hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun he => ?_⟩)
        · have hi := (Finset.mem_filter.1 hi).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hi ?_⟩
          rcases eq_or_ne i a with rfl | hia
          · rw [hp'a, h]
          · rw [hp'v i hia, h, inf_idem]
        · have : b ∈ Finset.univ.filter fun i => p i ≠ q i := by simpa using hb.ne'
          rw [← he] at this
          have := (Finset.mem_filter.1 this).2
          rw [hp'v b hab.symm] at this
          exact this (inf_eq_right.2 hb.le)
      have c2 : (Finset.univ.filter fun i => p i ≠ (p' ⊔ q) i).card < N := by
        rw [hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun he => ?_⟩)
        · have hi := (Finset.mem_filter.1 hi).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hi ?_⟩
          change p i = p' i ⊔ q i
          rw [← h]; exact (sup_eq_right.2 (hp'p i)).symm
        · have : a ∈ Finset.univ.filter fun i => p i ≠ q i := by simpa using ha.ne'
          rw [← he] at this
          have := (Finset.mem_filter.1 this).2
          refine this ?_
          change p a = p' a ⊔ q a
          rw [hp'a]; exact (sup_eq_left.2 ha.le).symm
      have i1 := ih _ c1 hp's hq rfl
      have i2 := ih _ c2 hp hr rfl
      rw [e1] at i1
      rw [e2, e3] at i2
      have h1 := hf _ hp's
      have h2 := hf _ hr
      refine le_of_mul_le_mul_right ?_ (mul_pos h1 h2)
      calc f p * f q * (f p' * f (p' ⊔ q)) = f p' * f q * (f p * f (p' ⊔ q)) := by ring
        _ ≤ f (p ⊓ q) * f (p' ⊔ q) * (f p' * f (p ⊔ q)) :=
          mul_le_mul i1 i2 (mul_pos (hf _ hp) h2).le
            (mul_pos (hf _ (strictMono_inf hp hq)) h2).le
        _ = _ := by ring
    by_cases hpq : p ≤ q
    · rw [inf_eq_left.2 hpq, sup_eq_right.2 hpq]
    by_cases hqp : q ≤ p
    · rw [inf_eq_right.2 hqp, sup_eq_left.2 hqp, mul_comm]
    have exmax : ∀ {p q : ι → ℝ}, ¬ p ≤ q → ∃ a, q a < p a ∧ ∀ j, a < j → ¬ q j < p j := by
      intro p q hpq
      have h0 : (Finset.univ.filter fun i => q i < p i).Nonempty := by
        simp only [Pi.le_def, not_forall, not_le] at hpq
        obtain ⟨i, hi⟩ := hpq
        exact ⟨i, by simpa using hi⟩
      obtain ⟨a, ha⟩ := Finset.exists_maximal h0
      exact ⟨a, by simpa using ha.prop, fun j hj hlt =>
        absurd (ha.le_of_ge (y := j) (by simpa using hlt) hj.le) hj.not_ge⟩
    obtain ⟨a, ha, hamax⟩ := exmax hpq
    obtain ⟨b, hb, hbmax⟩ := exmax hqp
    by_cases hA : ∃ a', a ≠ a' ∧ q a' < p a'
    · obtain ⟨a', hne, ha'⟩ := hA
      exact split hp hq hN a a' hne ha ha' hamax
    by_cases hB : ∃ b', b ≠ b' ∧ p b' < q b'
    · obtain ⟨b', hne, hb'⟩ := hB
      have := split hq hp (by rw [hN]; congr 1; ext i; simp [ne_comm]) b b' hne hb hb' hbmax
      rwa [inf_comm, sup_comm, mul_comm (f q)] at this
    push Not at hA hB
    have hab : a ≠ b := by rintro rfl; exact lt_asymm ha hb
    have ma : (p ⊓ q) a = q a := inf_eq_right.2 ha.le
    have mb : (p ⊓ q) b = p b := inf_eq_left.2 hb.le
    have e1 : Function.update (p ⊓ q) a (p a) = p := by
      funext i
      rcases eq_or_ne i a with rfl | hi
      · simp
      · rw [Function.update_of_ne hi]; exact inf_eq_left.2 (hA i hi.symm)
    have e2 : Function.update (p ⊓ q) b (q b) = q := by
      funext i
      rcases eq_or_ne i b with rfl | hi
      · simp
      · rw [Function.update_of_ne hi]; exact inf_eq_right.2 (hB i hi.symm)
    have e3 : Function.update p b (q b) = p ⊔ q := by
      funext i
      rcases eq_or_ne i b with rfl | hi
      · rw [Function.update_self]; exact (sup_eq_right.2 hb.le).symm
      · rw [Function.update_of_ne hi]; exact (sup_eq_left.2 (hB i hi.symm)).symm
    have := h (p ⊓ q) a b (p a) (q b) hab (by rwa [ma]) (by rwa [mb]) (strictMono_inf hp hq)
      (by rwa [e1]) (by rwa [e2]) (by rw [e1, e3]; exact strictMono_sup hp hq)
    rwa [e1, e2, e3] at this

end SGF
