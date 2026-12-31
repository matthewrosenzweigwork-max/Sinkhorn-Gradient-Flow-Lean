module
public import SinkhornGradientFlow.Scales.OuterCuts
public import SinkhornGradientFlow.Scales.CellExpansion
public import SinkhornGradientFlow.Quantizer.Reflection

/-! # Lengths of the finite cells: (sc:cellosc)

Manuscript, lines 12814–12828. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- the finite cuts of a partition of the line, as real numbers -/
@[expose] def realCut (z : ℕ → EReal) (j : ℕ) : ℝ := (z j).toReal

section line
variable {p : PTwo ℝ} {n : ℕ} {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ n z)
include hz

theorem coe_realCut {j : ℕ} (h0 : 0 < j) (hj : j < n) : z j = (realCut z j : EReal) := (hz.coe_toReal h0 hj).symm

theorem realCut_lt {j : ℕ} (h0 : 0 < j) (hj : j + 1 < n) : realCut z j < realCut z (j + 1) := by
  have := hz.2.2.1 j (by omega)
  rwa [coe_realCut hz h0 (by omega), coe_realCut hz (by omega : 0 < j + 1) hj, EReal.coe_lt_coe_iff] at this

theorem realCut_mono {i j : ℕ} (h0 : 0 < i) (hij : i ≤ j) (hj : j < n) : realCut z i ≤ realCut z j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have key (k : ℕ) (hk : i + k < n) : realCut z i ≤ realCut z (i + k) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (realCut_lt hz (j := i + k) (by omega) hk).le
  exact key k hj

/-- the midpoint equation at the cut `j + 1` -/
theorem realCut_eq {j : ℕ} (hj : j + 1 < n) :
    realCut z (j + 1) - cellMean p.meas (z j) (z (j + 1)) = cellMean p.meas (z (j + 1)) (z (j + 2)) - realCut z (j + 1) := by
  have := hz.2.2.2 j hj
  rw [coe_realCut hz (by omega : 0 < j + 1) hj, EReal.coe_eq_coe_iff] at this
  rw [coe_realCut hz (by omega : 0 < j + 1) hj]; linarith

theorem last_eq (hn : 3 ≤ n) : realCut z (n - 1) - cellMean p.meas (realCut z (n - 2)) (realCut z (n - 1)) =
    cellMean p.meas (realCut z (n - 1)) ⊤ - realCut z (n - 1) := by
  have := realCut_eq hz (j := n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega, hz.2.1, coe_realCut hz (by omega : 0 < n - 2) (by omega),
    coe_realCut hz (by omega : 0 < n - 1) (by omega)] at this
  exact this

theorem mid_eq {j : ℕ} (h0 : 0 < j) (hj : j + 2 < n) : realCut z (j + 1) - cellMean p.meas (realCut z j) (realCut z (j + 1)) =
    cellMean p.meas (realCut z (j + 1)) (realCut z (j + 2)) - realCut z (j + 1) := by
  have := realCut_eq hz (j := j) (by omega)
  rwa [coe_realCut hz h0 (by omega), coe_realCut hz (by omega : 0 < j + 1) (by omega), coe_realCut hz (by omega : 0 < j + 2) hj] at this

end line

theorem realCut_neg (z : ℕ → EReal) (n j : ℕ) : realCut (fun j => -z (n - j)) j = -realCut z (n - j) := by
  simp only [realCut]; exact EReal.toReal_neg_eq

namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {n : ℕ} {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ n z)
include h hz

/-- line 12817: above the mode the lengths of consecutive finite cells increase -/
theorem length_le_succ {j : ℕ} (h0 : 0 < j) (hj : j + 2 < n) (hm : mode U ≤ realCut z j) :
    realCut z (j + 1) - realCut z j ≤ realCut z (j + 2) - realCut z (j + 1) := by
  have h1 := realCut_lt hz h0 (by omega)
  have h2 := realCut_lt hz (by omega : 0 < j + 1) hj
  have k1 := h.mean_le_mid h1 hm
  have k2 := h.mean_le_mid h2 (hm.trans h1.le)
  have := mid_eq hz h0 hj
  linarith

/-- lines 12818–12825: the length of a finite cell above the mode -/
theorem length_right (hn : 3 ≤ n) {j : ℕ} (h0 : 0 < j) (hj : j + 1 < n) (hm : mode U ≤ realCut z j) :
    realCut z (j + 1) - realCut z j ≤ realCut z (n - 1) - realCut z (n - 2) ∧
    (1 + deriv U (realCut z (n - 1))) * (realCut z (j + 1) - realCut z j) ≤ 2 * Real.exp 3 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j + 2 ≤ n by omega)
  have hZ : mode U ≤ realCut z (n - 1) := hm.trans (realCut_mono hz h0 (by omega) (by omega))
  have ha := h.deriv_nonneg hZ
  have first : realCut z (j + 1) - realCut z j ≤ realCut z (n - 1) - realCut z (n - 2) := by
    clear hZ ha
    induction k generalizing j with
    | zero => rw [show n - 1 = j + 1 by omega, show n - 2 = j by omega]
    | succ k ih =>
      exact (h.length_le_succ hz h0 (by omega) hm).trans (ih (j := j + 1) (by omega) (by omega) (hm.trans (realCut_lt hz h0 hj).le) (by omega))
  refine ⟨first, ?_⟩
  have hm2 : mode U ≤ realCut z (n - 2) := hm.trans (realCut_mono hz h0 (by omega) (by omega))
  have hlt := realCut_lt hz (by omega : 0 < n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hlt
  have k1 := h.mean_le_mid hlt hm2
  have k2 := last_eq hz hn
  have k3 := (h.mean_excess hZ).2
  rw [le_div_iff₀ (by positivity)] at k3
  nlinarith

/-- the last finite cell has length of the order of `1/(1 + U')` at the last cut -/
theorem le_length_last (hn : 3 ≤ n) (hZ : mode U ≤ realCut z (n - 1)) :
    Real.exp (-3) / 2 ≤ (1 + deriv U (realCut z (n - 1))) * (realCut z (n - 1) - realCut z (n - 2)) := by
  have ha := h.deriv_nonneg hZ
  have hlt := realCut_lt hz (by omega : 0 < n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hlt
  have k2 := last_eq hz hn
  have k3 := (h.mean_excess hZ).1
  rw [div_le_iff₀ (by positivity)] at k3
  have k4 := h.potential.lt_cellMean (EReal.coe_lt_coe_iff.2 hlt)
  nlinarith

end IsRankTarget

/-- **(sc:cellosc)**, line 12824, with an explicit constant and with small lengths: for all large `n`, uniformly in the target -/
theorem exists_cellosc {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ N₀, ∀ z : ℕ → EReal,
    IsLloyd p.meas ⊥ ⊤ n z → realCut z 1 ≤ mode U - 4 ∧ mode U + 4 ≤ realCut z (n - 1) ∧
    ∀ j, 0 < j → j + 1 < n → realCut z j < realCut z (j + 1) ∧ realCut z (j + 1) - realCut z j ≤ η ∧
      ∀ y ∈ Icc (realCut z j) (realCut z (j + 1)), (1 + |deriv U y|) * (realCut z (j + 1) - realCut z j) ≤ 50 := by
  set η' := min η 1 with hη'
  have hη0 : 0 < η' := lt_min hη one_pos
  obtain ⟨N, hN⟩ := exists_outer_cuts (4 + 100 / η')
  have e3 : Real.exp 3 ≤ 21 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [e]; have := Real.exp_pos 1; nlinarith [mul_self_nonneg (Real.exp 1 - 2)]
  refine ⟨max 3 N, le_max_left _ _, fun U p h n hn z hz => ?_⟩
  have h3 : 3 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨o1, o2⟩ := hN U p h n ((le_max_right _ _).trans hn) z ((h.potential.isLloyd_iff h.strictConvexOn bot_lt_top (by omega)).1 hz)
  change realCut z 1 ≤ _ at o1
  change _ ≤ realCut z (n - 1) at o2
  have hp : 0 < 100 / η' := by positivity
  -- the bound for the cells above the mode, for any target
  have right {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ n z)
      (o2 : mode U + (4 + 100 / η') ≤ realCut z (n - 1)) {j : ℕ} (h0 : 0 < j) (hj : j + 1 < n) (hm : mode U ≤ realCut z j) :
      realCut z (j + 1) - realCut z j ≤ η' ∧ ∀ y ∈ Icc (realCut z j) (realCut z (j + 1)), (1 + |deriv U y|) * (realCut z (j + 1) - realCut z j) ≤ 50 := by
    obtain ⟨-, k⟩ := h.length_right hz h3 h0 hj hm
    have hlt := realCut_lt hz h0 hj
    have ha : 50 / η' ≤ deriv U (realCut z (n - 1)) := by
      have := (h.deriv_sub (by linarith : mode U ≤ realCut z (n - 1))).1
      rw [h.deriv_mode] at this
      have e : 100 / η' = 2 * (50 / η') := by ring
      linarith
    constructor
    · rw [div_le_iff₀ hη0] at ha
      by_contra hc
      have hc := not_le.1 hc
      have : 0 ≤ deriv U (realCut z (n - 1)) := by by_contra hneg; nlinarith
      nlinarith
    · intro y hy
      rw [abs_of_nonneg (h.deriv_nonneg (hm.trans hy.1))]
      have : deriv U y ≤ deriv U (realCut z (n - 1)) := h.deriv_mono (hy.2.trans (realCut_mono hz (by omega) (by omega) (by omega)))
      have hd : 0 < realCut z (j + 1) - realCut z j := by linarith
      nlinarith
  refine ⟨by linarith, by linarith, fun j h0 hj => ⟨realCut_lt hz h0 hj, ?_⟩⟩
  suffices hs : realCut z (j + 1) - realCut z j ≤ η' ∧ ∀ y ∈ Icc (realCut z j) (realCut z (j + 1)), (1 + |deriv U y|) * (realCut z (j + 1) - realCut z j) ≤ 50 from
    ⟨hs.1.trans (min_le_left _ _), hs.2⟩
  -- the reflected partition
  obtain ⟨p', e, h'⟩ := h.exists_neg
  have hz' := IsLloyd.neg e hz
  simp only [EReal.neg_top, EReal.neg_bot] at hz'
  have o1' : mode (fun x => U (-x)) + (4 + 100 / η') ≤ realCut (fun j => -z (n - j)) (n - 1) := by
    rw [h.mode_neg h', realCut_neg, show n - (n - 1) = 1 by omega]; linarith
  have left {i : ℕ} (h0 : 0 < i) (hi : i + 1 < n) (hm : realCut z (i + 1) ≤ mode U) :
      realCut z (i + 1) - realCut z i ≤ η' ∧ ∀ y ∈ Icc (realCut z i) (realCut z (i + 1)), (1 + |deriv U y|) * (realCut z (i + 1) - realCut z i) ≤ 50 := by
    have k := right h' hz' o1' (j := n - (i + 1)) (by omega) (by omega) (by rw [h.mode_neg h', realCut_neg, show n - (n - (i + 1)) = i + 1 by omega]; linarith)
    rw [realCut_neg, realCut_neg, show n - (n - (i + 1)) = i + 1 by omega, show n - (n - (i + 1) + 1) = i by omega] at k
    refine ⟨by linarith [k.1], fun y hy => ?_⟩
    have := k.2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [deriv_comp_neg', neg_neg, abs_neg] at this
    convert this using 2; ring
  rcases le_total (mode U) (realCut z j) with hm | hm
  · exact right h hz o2 h0 hj hm
  rcases le_total (realCut z (j + 1)) (mode U) with hm' | hm'
  · exact left h0 hj hm'
  -- the cell that contains the mode
  have out {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ n z)
      (o2 : mode U + (4 + 100 / η') ≤ realCut z (n - 1)) {j : ℕ} (hj : j + 1 < n) (hm : mode U ≤ realCut z (j + 1)) :
      cellMean p.meas (z (j + 1)) (z (j + 2)) - realCut z (j + 1) ≤ η' / 2 := by
    rcases Nat.lt_or_ge (j + 2) n with h2 | h2
    · have k1 := (right h hz o2 (by omega : 0 < j + 1) h2 hm).1
      have k2 := h.mean_le_mid (realCut_lt hz (by omega : 0 < j + 1) h2) hm
      rw [coe_realCut hz (by omega : 0 < j + 1) hj, coe_realCut hz (by omega : 0 < j + 2) h2]
      linarith
    · have e : j + 1 = n - 1 := by omega
      rw [show j + 2 = n by omega, hz.2.1, e, coe_realCut hz (by omega : 0 < n - 1) (by omega)]
      have hZ : mode U ≤ realCut z (n - 1) := by linarith
      have ha : 50 / η' ≤ deriv U (realCut z (n - 1)) := by
        have := (h.deriv_sub hZ).1
        rw [h.deriv_mode] at this
        have e : 100 / η' = 2 * (50 / η') := by ring
        linarith
      refine (h.mean_excess hZ).2.trans ?_
      have hq : 0 < 50 / η' := by positivity
      rw [div_le_iff₀ (by linarith)]
      calc Real.exp 3 ≤ η' / 2 * (50 / η') := by rw [show η' / 2 * (50 / η') = 25 by field_simp; norm_num]; linarith
        _ ≤ _ := by gcongr; linarith
  have hlt := realCut_lt hz h0 hj
  have k1 := out h hz o2 hj hm'
  have k2 := out h' hz' o1' (j := n - (j + 1)) (by omega) (by rw [h.mode_neg h', realCut_neg, show n - (n - (j + 1) + 1) = j by omega]; linarith)
  rw [realCut_neg, show n - (n - (j + 1) + 1) = j by omega, show n - (n - (j + 1) + 2) = j - 1 by omega, cellMean_neg e] at k2
  have m1 := realCut_eq hz hj
  have m2 := realCut_eq hz (j := j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at m2
  have hδ : realCut z (j + 1) - realCut z j ≤ η' := by linarith
  refine ⟨hδ, fun y hy => ?_⟩
  have hη1 : η' ≤ 1 := min_le_right _ _
  have k3 := (h.abs_deriv y).2
  have k4 : |y - mode U| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd : 0 < realCut z (j + 1) - realCut z j := by linarith
  nlinarith [abs_nonneg (deriv U y)]

end SGF
