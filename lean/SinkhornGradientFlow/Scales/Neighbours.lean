module
public import SinkhornGradientFlow.Scales.LocalDer

/-! # Comparison of the local scales at ranks a bounded number of ordinary cells apart

Manuscript, lines 12958–12960: "consecutive cells have comparable length and mass scales, as is seen by evaluating `L, μ` at their
common cut". -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

/-- `s` lies in the closed ordinary cell `j` -/
@[expose] def InCell (S : RankData) (j : ℕ) (s : ℝ) : Prop := j < S.n ∧ s ∈ Icc (S.cut j) (S.cut (j + 1))

/-- `1/(n q(s)) = τ L(s)` -/
@[expose] def len (S : RankData) (s : ℝ) : ℝ := (S.n * S.third s)⁻¹

/-- the ordinary cells of `s` and `t` have at most `k` steps between them -/
@[expose] def Near (S : RankData) (k : ℕ) (s t : ℝ) : Prop := ∃ i j, S.InCell i s ∧ S.InCell j t ∧ i ≤ j + k ∧ j ≤ i + k

theorem Near.symm {S : RankData} {k : ℕ} {s t : ℝ} (h : S.Near k s t) : S.Near k t s := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h; exact ⟨j, i, h2, h1, h4, h3⟩

namespace CellScales
variable {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid)
include hc hS

theorem len_pos (s : ℝ) : 0 < S.len s := inv_pos.2 (hc.nq_pos hS s)

theorem one_cell {j : ℕ} {s t : ℝ} (hs : S.InCell j s) (ht : S.InCell j t) :
    S.third s ≤ C * S.third t ∧ |S.pos s - S.pos t| ≤ C * S.len s := by
  refine ⟨hc.same j hs.1 s hs.2 t ht.2, ?_⟩
  have h0 : 0 ≤ C * S.len s := mul_nonneg (by linarith [hc.one_le]) (hc.len_pos hS s).le
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [hS.pos_low hs.2.2, hS.pos_low ht.2.2, sub_self, abs_zero]; exact h0
  rcases Nat.lt_or_ge (j + 1) S.n with h2 | h2
  · have a := hS.pos_mem_cell h1 h2 hs.2
    have b := hS.pos_mem_cell h1 h2 ht.2
    have l := (hc.length j h1 h2 s hs.2).2
    have hN := hc.nq_pos hS s
    have : S.x (j + 1) - S.x j ≤ C * S.len s := by
      rw [len, ← div_eq_mul_inv, le_div_iff₀ hN]; linarith
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) this <;> linarith [a.1, a.2, b.1, b.2]
  · have : j = S.n - 1 := by have := hs.1; omega
    subst this
    rw [hS.pos_high hs.2.1, hS.pos_high ht.2.1, sub_self, abs_zero]; exact h0

theorem len_le {K s t : ℝ} (h : S.third s ≤ K * S.third t) : S.len t ≤ K * S.len s := by
  have h1 := hc.nq_pos hS s
  have h2 := hc.nq_pos hS t
  rw [len, len, inv_le_iff_one_le_mul₀ h2, mul_assoc, mul_comm _ (S.n * S.third t), ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h1, one_mul]
  have := hS.n_pos
  calc _ ≤ S.n * (K * S.third t) := by gcongr
    _ = _ := by ring

theorem near_cells {k : ℕ} {s t : ℝ} (h : S.Near k s t) :
    S.third s ≤ C ^ (k + 1) * S.third t ∧ |S.pos s - S.pos t| ≤ (k + 1) * C ^ (k + 1) * S.len s := by
  have C1 := hc.one_le
  have C0 : 0 < C := by linarith
  induction k generalizing s t with
  | zero =>
    obtain ⟨i, j, h1, h2, h3, h4⟩ := h
    have : i = j := by omega
    subst this
    simpa using hc.one_cell hS h1 h2
  | succ k ih =>
    -- a rank `r` in the cell of `s` at `k` steps from `t`
    obtain ⟨i, r, hi, hr, hrt⟩ : ∃ i r, S.InCell i s ∧ S.InCell i r ∧ S.Near k r t := by
      obtain ⟨i, j, h1, h2, h3, h4⟩ := h
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hj := h2.1
        exact ⟨i, S.cut (i + 1), h1, ⟨h1.1, (hS.cut_lt (Nat.lt_succ_self i) h1.1).le, le_rfl⟩, i + 1, j,
          ⟨by omega, le_rfl, (hS.cut_lt (Nat.lt_succ_self (i + 1)) (by omega)).le⟩, h2, by omega, by omega⟩
      · exact ⟨i, s, h1, h1, i, i, h1, h2, by omega, by omega⟩
      · have hj := h1.1
        have e : i - 1 + 1 = i := by omega
        exact ⟨i, S.cut i, h1, ⟨h1.1, le_rfl, (hS.cut_lt (Nat.lt_succ_self i) h1.1).le⟩, i - 1, j,
          ⟨by omega, (hS.cut_lt (by omega) h1.1.le).le, by rw [e]⟩, h2, by omega, by omega⟩
    obtain ⟨a1, a2⟩ := hc.one_cell hS hi hr
    obtain ⟨b1, b2⟩ := ih hrt
    have hs := hc.len_pos hS s
    have hl := hc.len_le hS a1
    constructor
    · calc _ ≤ C * (C ^ (k + 1) * S.third t) := a1.trans (by gcongr)
        _ = _ := by ring
    · have hp : 1 ≤ C ^ (k + 1) := one_le_pow₀ C1
      calc |S.pos s - S.pos t| ≤ |S.pos s - S.pos r| + |S.pos r - S.pos t| := abs_sub_le _ _ _
        _ ≤ C * S.len s + (k + 1) * C ^ (k + 1) * (C * S.len s) := add_le_add a2 (b2.trans (by gcongr))
        _ ≤ C ^ (k + 1) * (C * S.len s) + (k + 1) * C ^ (k + 1) * (C * S.len s) := by
            exact add_le_add (le_mul_of_one_le_left (by positivity) hp) le_rfl
        _ = _ := by push_cast; ring

omit hc in
theorem mu_le {K s t : ℝ} (h : S.third s ≤ K * S.third t) : S.mu s ≤ K ^ 2 * S.mu t := by
  have := hS.n_pos
  have := hS.third_pos s
  rw [hS.mu_eq, hS.mu_eq, mul_div_assoc', ← mul_pow]
  gcongr

theorem near_mu {k : ℕ} {s t : ℝ} (h : S.Near k s t) : S.mu s ≤ (C ^ (k + 1)) ^ 2 * S.mu t := mu_le hS (hc.near_cells hS h).1

theorem near_len {k : ℕ} {s t : ℝ} (h : S.Near k s t) : S.len s ≤ C ^ (k + 1) * S.len t := hc.len_le hS (hc.near_cells hS h.symm).1

end CellScales

namespace Valid
variable {S : RankData} (hS : S.Valid)
include hS

theorem exists_inCell {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ j, S.InCell j s := by
  obtain ⟨j, h1, h2⟩ := hS.exists_cell hs; exact ⟨j, h1, h2⟩

theorem inCell_mem {j : ℕ} {s : ℝ} (h : S.InCell j s) : s ∈ Icc (0 : ℝ) 1 :=
  ⟨(hS.cut_mem h.1.le).1.trans h.2.1, h.2.2.trans (hS.cut_mem h.1).2⟩

theorem g_monotoneOn : MonotoneOn S.g (Icc 0 1) := hS.coordinate.strictMonoOn.monotoneOn

theorem inCell_iff {j : ℕ} (hj : j < S.n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.InCell j s ↔ S.g s ∈ Icc (j : ℝ) (j + 1) := by
  have a := hS.g_cut hj.le
  have b := hS.g_cut (show j + 1 ≤ S.n from hj)
  push_cast at b
  have m := hS.coordinate.strictMonoOn
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← a]; exact m.monotoneOn (hS.cut_mem hj.le) hs h.2.1
    · rw [← b]; exact m.monotoneOn hs (hS.cut_mem hj) h.2.2
  · intro h
    refine ⟨hj, (m.le_iff_le (hS.cut_mem hj.le) hs).1 (by rw [a]; exact h.1), (m.le_iff_le hs (hS.cut_mem hj)).1 (by rw [b]; exact h.2)⟩

/-- the ordinary cell of `F(s)` -/
theorem inCell_F {j : ℕ} {s : ℝ} (h : S.InCell j s) : (j + 1 < S.n → S.InCell (j + 1) (S.F s)) ∧ (S.n ≤ j + 1 → S.F s = 1) := by
  have hs := hS.inCell_mem h
  have hg := (hS.inCell_iff h.1 hs).1 h
  obtain ⟨m, e⟩ := hS.g_F hs
  constructor
  · intro hj
    have h1 : ((j + 1 + 1 : ℕ) : ℝ) ≤ S.n := by exact_mod_cast hj
    push_cast at h1
    rw [hS.inCell_iff hj m, e]; push_cast
    exact ⟨le_min (by linarith) (by linarith [hg.1]), (min_le_right _ _).trans (by linarith [hg.2])⟩
  · intro hj
    have : j = S.n - 1 := by have := h.1; omega
    subst this
    exact hS.F_eq_one h.2.1 hs.2

theorem near_F {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S.Near 1 s (S.F s) := by
  obtain ⟨j, hj⟩ := hS.exists_inCell hs
  obtain ⟨h1, h2⟩ := hS.inCell_F hj
  rcases Nat.lt_or_ge (j + 1) S.n with h | h
  · exact ⟨j, j + 1, hj, h1 h, by omega, by omega⟩
  · refine ⟨j, j, hj, ⟨hj.1, ?_⟩, by omega, by omega⟩
    rw [h2 h]
    have : j + 1 = S.n := by have := hj.1; omega
    rw [this, hS.cut_n]
    exact ⟨(hS.cut_mem hj.1.le).2, le_rfl⟩

/-- ranks between `s` and `t` are as near to `s` as `t` is -/
theorem near_between {k : ℕ} {s t u : ℝ} (h : S.Near k s t) (hu : u ∈ Icc s t) : S.Near k s u := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  have hum : u ∈ Icc (0 : ℝ) 1 := ⟨(hS.inCell_mem h1).1.trans hu.1, hu.2.trans (hS.inCell_mem h2).2⟩
  obtain ⟨l, hl⟩ := hS.exists_inCell hum
  rcases Nat.lt_or_ge l i with hli | hli
  · -- then `u = s_i`
    have e : u ∈ Icc (S.cut i) (S.cut (i + 1)) :=
      ⟨h1.2.1.trans hu.1, (hl.2.2.trans (hS.cut_mono (by omega) h1.1.le)).trans (hS.cut_lt (Nat.lt_succ_self i) h1.1).le⟩
    exact ⟨i, i, h1, ⟨h1.1, e⟩, by omega, by omega⟩
  rcases Nat.lt_or_ge j l with hjl | hjl
  · rcases Nat.lt_or_ge j i with hji | hji
    · have e : u ∈ Icc (S.cut i) (S.cut (i + 1)) :=
        ⟨h1.2.1.trans hu.1, (hu.2.trans h2.2.2).trans ((hS.cut_mono (by omega) h1.1.le).trans (hS.cut_lt (Nat.lt_succ_self i) h1.1).le)⟩
      exact ⟨i, i, h1, ⟨h1.1, e⟩, by omega, by omega⟩
    · have e : u ∈ Icc (S.cut j) (S.cut (j + 1)) := ⟨((hS.cut_mono hjl.le hl.1.le).trans hl.2.1), hu.2.trans h2.2.2⟩
      exact ⟨i, j, h1, ⟨h2.1, e⟩, h3, h4⟩
  · exact ⟨i, l, h1, hl, by omega, by omega⟩

end Valid
end RankData
end SGF
