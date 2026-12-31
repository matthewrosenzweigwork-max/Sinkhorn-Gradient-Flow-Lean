module
public import SinkhornGradientFlow.Admissible.Ranks
public import SinkhornGradientFlow.Scales.Windows

/-! N302, l. 13626–13641 of the manuscript: the ranks of two positions at distance at most one, with one absolute constant for both
lines of (sc:test). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the conclusion of l. 13636–13641 -/
@[expose] def UnitRanks (S : RankData) (q : Measure ℝ) (C : ℝ) : Prop := ∀ x y s t, IsRank q x s → IsRank q y t → |x - y| ≤ 1 →
  |S.g t - S.g s| ≤ C ∧ S.mu t ≤ C * S.mu s ∧ S.mu s ≤ C * S.mu t ∧ |t - s| ≤ C * S.mu s

theorem Spread.unitRanks {S : RankData} (hS : S.Valid) (hc : S.CellScales cellConst) {q : Measure ℝ} (h : S.Spread q 3) : UnitRanks S q (4 * (cellConst * (cellConst ^ (3 + 1)) ^ 2)) := by
  intro x y s t hx hy hxy
  have hn := h x y s t hx hy hxy
  have C1 := hc.one_le
  set C := cellConst
  set G := (C ^ (3 + 1)) ^ 2 with hG
  have G1 : 1 ≤ G := one_le_pow₀ (one_le_pow₀ C1)
  have m0 := hS.mu_pos s
  have m1 := hS.mu_pos t
  have le : G ≤ 4 * (C * G) := by nlinarith
  have bnd := hc.near_mu hS hn
  have bnd' := hc.near_mu hS hn.symm
  obtain ⟨i, j, hi, hj, h1, h2⟩ := hn
  have gi := (hS.inCell_iff hi.1 (hS.inCell_mem hi)).1 hi
  have gj := (hS.inCell_iff hj.1 (hS.inCell_mem hj)).1 hj
  -- the mass of at most four consecutive cells near `s`
  have sum (a : ℕ) : ∀ m : ℕ, a + m ≤ S.n → (∀ l, a ≤ l → l < a + m → i ≤ l + 3 ∧ l ≤ i + 3) → S.cut (a + m) - S.cut a ≤ m * (C * (G * S.mu s)) := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro hm hl
      obtain ⟨l1, l2⟩ := hl (a + m) (by omega) (by omega)
      have c1 : S.InCell (a + m) (S.cut (a + m)) := ⟨by omega, left_mem_Icc.2 (hS.cut_mono (by omega) (by omega))⟩
      have k1 := (hc.mass (a + m) (by omega) _ c1.2).2
      have k2 := hc.near_mu hS (Near.symm ⟨i, a + m, hi, c1, l1, l2⟩ : S.Near 3 (S.cut (a + m)) s)
      have k3 := ih (by omega) fun l a1 a2 => hl l a1 (by omega)
      have k4 : C * S.mu (S.cut (a + m)) ≤ C * (G * S.mu s) := by gcongr
      push_cast
      rw [← add_assoc] at *
      linarith
  have B0 : 0 ≤ C * (G * S.mu s) := by positivity
  have four (m : ℕ) (hm : m ≤ 4) : (m : ℝ) * (C * (G * S.mu s)) ≤ 4 * (C * G) * S.mu s := by
    have : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    calc _ ≤ 4 * (C * (G * S.mu s)) := by gcongr
      _ = _ := by ring
  refine ⟨?_, bnd'.trans (by gcongr), bnd.trans (by gcongr), ?_⟩
  · have e1 : (i : ℝ) ≤ j + 3 := by exact_mod_cast h1
    have e2 : (j : ℝ) ≤ i + 3 := by exact_mod_cast h2
    have e3 : (4 : ℝ) ≤ 4 * (C * G) := by nlinarith
    refine le_trans ?_ e3
    rw [abs_le]; constructor <;> linarith [gi.1, gi.2, gj.1, gj.2]
  · have hin := hi.1
    have hjn := hj.1
    rw [abs_le']
    rcases le_total i j with hij | hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      have k := (sum i (d + 1) (by omega) fun l _ _ => ⟨by omega, by omega⟩).trans (four (d + 1) (by omega))
      rw [← add_assoc] at k
      refine ⟨by linarith [hi.2.1, hj.2.2], ?_⟩
      have k' := (sum i 1 (by omega) fun l _ _ => ⟨by omega, by omega⟩).trans (four 1 (by omega))
      linarith [hi.2.2, hj.2.1, hS.cut_mono (Nat.le_add_right i d) (by omega)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      have k := (sum j (d + 1) (by omega) fun l _ _ => ⟨by omega, by omega⟩).trans (four (d + 1) (by omega))
      rw [← add_assoc] at k
      refine ⟨?_, by linarith [hj.2.1, hi.2.2]⟩
      have k' := (sum j 1 (by omega) fun l _ _ => ⟨by omega, by omega⟩).trans (four 1 (by omega))
      linarith [hj.2.2, hi.2.1, hS.cut_mono (Nat.le_add_right j d) (by omega)]

/-- **l. 13626–13641**: one absolute constant for both lines of (sc:test); for the second line `K` is large depending on `R₀` -/
theorem unit_ranks : ∃ C : ℝ, 0 < C ∧
    (∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → UnitRanks S q.meas C) ∧
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ : ℕ, 2 ≤ P₂ → ∀ᶠ S in big, ∀ q : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → UnitRanks S q.meas C := by
  have c1 := one_le_cellConst
  refine ⟨4 * (cellConst * (cellConst ^ (3 + 1)) ^ 2), by positivity, ?_, fun R₀ hR P₂ hP => ?_⟩
  · filter_upwards [big_cells] with S hS q b₀ hb hq
    exact Spread.unitRanks hS.1 hS.2 (spread_low S hS.1 q.meas hb hq)
  · filter_upwards [big_cells, spread_high hR hP] with S hS H q hq
    exact Spread.unitRanks hS.1 hS.2 (H q.meas hq)

end RankData
end SGF
