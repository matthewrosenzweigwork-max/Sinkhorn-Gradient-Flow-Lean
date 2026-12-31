module
public import SinkhornGradientFlow.Quantizer.CellError

/-! # The midpoint equations

Manuscript, lines 12621–12690: an optimal partition has no empty cell and satisfies (sc:lloyd); the solutions of
(sc:lloyd) are ordered by their endpoints, hence unique, and move by at most the largest move of an endpoint. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- **(sc:lloyd)**: every interior cut is the midpoint of the conditional means of its two cells -/
@[expose] def IsLloyd (p : Measure ℝ) (a b : EReal) (N : ℕ) (x : ℕ → EReal) : Prop :=
  x 0 = a ∧ x N = b ∧ (∀ j < N, x j < x (j + 1)) ∧
    ∀ j, j + 1 < N → x (j + 1) = (((cellMean p (x j) (x (j + 1)) + cellMean p (x (j + 1)) (x (j + 2))) / 2 : ℝ) : EReal)

variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U)

/-- moving one interior cut of an optimal partition does not decrease the error -/
theorem IsOptimalPartition.le_of_move {p : Measure ℝ} {a b : EReal} {N : ℕ} {x : ℕ → EReal} (h : IsOptimalPartition p a b N x) {i : ℕ}
    (hi : i + 1 < N) {c : EReal} (h1 : x i ≤ c) (h2 : c ≤ x (i + 2)) :
    cellError p (x i) (x (i + 1)) + cellError p (x (i + 1)) (x (i + 2)) ≤ cellError p (x i) c + cellError p c (x (i + 2)) := by
  set y := Function.update x (i + 1) c with hy
  have y1 : y (i + 1) = c := Function.update_self _ _ _
  have yn (j : ℕ) (hj : j ≠ i + 1) : y j = x j := Function.update_of_ne hj _ _
  have hP : IsPartition a b N y := by
    refine ⟨by rw [yn 0 (by omega)]; exact h.1.1, by rw [yn N (by omega)]; exact h.1.2.1, fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · rw [y1, yn j (by omega)]; exact h1
    · rcases eq_or_ne j (i + 1) with rfl | hj1
      · rw [y1, yn _ (by omega)]; exact h2
      · rw [yn j hj1, yn (j + 1) (by omega)]; exact h.1.2.2 j hj
  have k := h.2 y hP
  rw [← sub_nonneg, ← Finset.sum_sub_distrib, Finset.sum_eq_add_of_mem i (i + 1) (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 hi) (by omega)
    (fun j _ hj => by rw [yn j hj.2, yn (j + 1) (by omega), sub_self]), y1, yn i (by omega), yn (i + 1 + 1) (by omega)] at k
  linarith

include hp

/-- a cut between two distinct neighbours is distinct from both -/
theorem HasPotential.lt_cut_lt {a b : EReal} {N : ℕ} {x : ℕ → EReal} (h : IsOptimalPartition p.meas a b N x) {i : ℕ}
    (hi : i + 1 < N) (hlt : x i < x (i + 2)) : x i < x (i + 1) ∧ x (i + 1) < x (i + 2) := by
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h3 := h.le_of_move hi h1.le h2.le
  have h4 := hp.cellError_split_lt h1 h2
  have h5 := h.1.2.2 i (by omega)
  have h6 := h.1.2.2 (i + 1) hi
  constructor
  · refine lt_of_le_of_ne h5 fun e => ?_
    rw [← e, cellError_self] at h3; linarith
  · refine lt_of_le_of_ne h6 fun e => ?_
    rw [e, cellError_self] at h3
    exact absurd h4 (not_lt.2 (by simpa using h3))

/-- no cell of an optimal partition is empty -/
theorem HasPotential.optimal_strict {a b : EReal} (hab : a < b) {N : ℕ} {x : ℕ → EReal} (h : IsOptimalPartition p.meas a b N x) :
    ∀ j < N, x j < x (j + 1) := by
  have step (i : ℕ) (hi : i + 1 < N) : x i < x (i + 1) ↔ x (i + 1) < x (i + 2) := by
    constructor
    · exact fun h1 => (hp.lt_cut_lt h hi (h1.trans_le (h.1.2.2 (i + 1) hi))).2
    · exact fun h1 => (hp.lt_cut_lt h hi ((h.1.2.2 i (by omega)).trans_lt h1)).1
  have all (j : ℕ) (hj : j < N) : x j < x (j + 1) ↔ x 0 < x 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← ih (by omega)]; exact (step j hj).symm
  by_contra hn
  push Not at hn
  obtain ⟨j, hj, h1⟩ := hn
  have h0 : ¬ x 0 < x 1 := fun h2 => not_lt.2 h1 ((all j hj).2 h2)
  have eq (k : ℕ) (hk : k ≤ N) : x k = x 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih (by omega)]
      exact le_antisymm (not_lt.1 fun h3 => h0 ((all k hk).1 h3)) (h.1.2.2 k hk)
  have := eq N le_rfl
  rw [h.1.1, h.1.2.1] at this
  exact hab.ne' this

/-- **l. 12629–12636**: an optimal partition satisfies the midpoint equations -/
theorem HasPotential.optimal_isLloyd {a b : EReal} (hab : a < b) {N : ℕ} {x : ℕ → EReal} (h : IsOptimalPartition p.meas a b N x) :
    IsLloyd p.meas a b N x := by
  have hs := hp.optimal_strict hab h
  refine ⟨h.1.1, h.1.2.1, hs, fun i hi => ?_⟩
  have h1 := hs i (by omega)
  have h2 := hs (i + 1) hi
  have hmv (c : EReal) := h.le_of_move hi (c := c)
  rw [show i + 1 + 1 = i + 2 from rfl] at h2
  generalize x i = u at *
  generalize x (i + 2) = v at *
  generalize x (i + 1) = X at *
  induction X with
  | bot => exact absurd h1 not_lt_bot
  | top => exact absurd h2 not_top_lt
  | coe X =>
  set m1 := cellMean p.meas u X with hm1
  set m2 := cellMean p.meas X v with hm2
  have h3 : m1 < X := hp.cellMean_lt h1
  have h4 : X < m2 := hp.lt_cellMean h2
  have h5 : u < (m1 : EReal) := hp.coe_lt_cellMean h1
  have h6 : (m2 : EReal) < v := hp.cellMean_lt_coe h2
  set c := (m1 + m2) / 2 with hc
  have h7 : u < (c : EReal) := h5.trans (EReal.coe_lt_coe_iff.2 (by linarith))
  have h8 : (c : EReal) < v := lt_trans (EReal.coe_lt_coe_iff.2 (by linarith)) h6
  have k := hmv c h7.le h8.le
  have k1 := hp.cellError_le h7.le m1
  have k2 := hp.cellError_le h8.le m2
  have e1 : cellError p.meas u X = ∫ y in cell u X, (y - m1) ^ 2 ∂p.meas := rfl
  have e2 : cellError p.meas X v = ∫ y in cell X v, (y - m2) ^ 2 ∂p.meas := rfl
  -- the difference of the two integrands on the interval between `X` and `c`
  have key (s t : ℝ) (hst : s < t) : ∫ y in cell s t, (y - m1) ^ 2 ∂p.meas - ∫ y in cell s t, (y - m2) ^ 2 ∂p.meas =
      2 * (m2 - m1) * (p.meas.real (cell s t) * (cellMean p.meas s t - c)) := by
    rw [← hp.integral_sub_cellMean (EReal.coe_lt_coe_iff.2 hst), ← integral_const_mul,
      ← integral_sub (integrable_sq_PTwo p m1).integrableOn (integrable_sq_PTwo p m2).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hc]; ring
  refine congrArg _ (le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_))
  · -- `c < X`
    have hcX : (c : EReal) < X := EReal.coe_lt_coe_iff.2 hlt
    have k3 := key c X hlt
    rw [e1, e2, hp.setIntegral_cell_split h7 hcX (integrable_sq_PTwo p m1)] at k
    rw [hp.setIntegral_cell_split hcX h2 (integrable_sq_PTwo p m2)] at k2
    have k4 := mul_pos (hp.cell_pos hcX) (sub_pos.2 (hp.lt_cellMean hcX))
    have := mul_pos (by linarith : 0 < 2 * (m2 - m1)) k4
    linarith
  · -- `X < c`
    have hXc : (X : EReal) < c := EReal.coe_lt_coe_iff.2 hlt
    have k3 := key X c hlt
    rw [e1, e2, hp.setIntegral_cell_split hXc h8 (integrable_sq_PTwo p m2)] at k
    rw [hp.setIntegral_cell_split h1 hXc (integrable_sq_PTwo p m1)] at k1
    have k4 := mul_neg_of_pos_of_neg (hp.cell_pos hXc) (sub_neg.2 (hp.cellMean_lt hXc))
    have := mul_neg_of_pos_of_neg (by linarith : 0 < 2 * (m2 - m1)) k4
    linarith

omit hp in
theorem IsLloyd.coe_toReal {p : Measure ℝ} {a b : EReal} {N : ℕ} {x : ℕ → EReal} (h : IsLloyd p a b N x) {j : ℕ} (h0 : 0 < j) (hj : j < N) :
    ((x j).toReal : EReal) = x j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [Nat.succ_eq_add_one, h.2.2.2 i hj, EReal.toReal_coe]

/-- **l. 12660–12690**: comparison of two solutions of the midpoint equations whose endpoints differ by at most `t` -/
theorem HasPotential.lloyd_le_add (hU : StrictConvexOn ℝ univ U) {a b a' b' : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a' b' N x') {t : ℝ} (ht : 0 ≤ t) (ha : a ≤ a' + t) (hb : b ≤ b' + t) : ∀ j ≤ N, x j ≤ x' j + t := by
  have k0 : x 0 ≤ x' 0 + t := by rw [h.1, h'.1]; exact ha
  have kN : x N ≤ x' N + t := by rw [h.2.1, h'.2.1]; exact hb
  by_contra hn
  push Not at hn
  obtain ⟨j, hj, hjt⟩ := hn
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact not_lt.2 k0 hjt)
  have hjN : j < N := lt_of_le_of_ne hj (by rintro rfl; exact not_lt.2 kN hjt)
  obtain ⟨i, hi, hmax⟩ := (Finset.Ioo 0 N).exists_max_image (fun j => (x j).toReal - (x' j).toReal) ⟨j, Finset.mem_Ioo.2 ⟨hj0, hjN⟩⟩
  rw [Finset.mem_Ioo] at hi
  set d := (x i).toReal - (x' i).toReal with hd
  have htd : t < d := by
    refine lt_of_lt_of_le ?_ (hmax j (Finset.mem_Ioo.2 ⟨hj0, hjN⟩))
    rw [← h.coe_toReal hj0 hjN, ← h'.coe_toReal hj0 hjN, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hjt
    linarith
  have hall (l : ℕ) (hl : l ≤ N) : x l ≤ x' l + d := by
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · exact k0.trans (add_le_add_right (EReal.coe_le_coe_iff.2 htd.le) _)
    rcases hl.eq_or_lt with rfl | hl
    · exact kN.trans (add_le_add_right (EReal.coe_le_coe_iff.2 htd.le) _)
    have := hmax l (Finset.mem_Ioo.2 ⟨h0, hl⟩)
    rw [← h.coe_toReal h0 hl, ← h'.coe_toReal h0 hl, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.1.ne'
  rw [Nat.succ_eq_add_one] at *
  have hkN := hi.2
  have eX : x (k + 1) = x' (k + 1) + d := by
    rw [← h.coe_toReal hi.1 hkN, ← h'.coe_toReal hi.1 hkN, ← EReal.coe_add, hd]; congr 1; ring
  have hdpos : 0 < d := ht.trans_lt htd
  have l1 := h'.2.2.1 k (by omega)
  have l2 := h'.2.2.1 (k + 1) hkN
  have a1 := hp.cellMean_mono (h.2.2.1 k (by omega)) (EReal.add_lt_add_right_coe l1 d) (hall k (by omega)) eX.le
  have a2 := hp.cellMean_mono (h.2.2.1 (k + 1) hkN) (EReal.add_lt_add_right_coe l2 d) eX.le (hall (k + 2) (by omega))
  have b1 := hp.cellMean_add_lt hU l1 hdpos
  have b2 := hp.cellMean_add_lt hU l2 hdpos
  have c1 := congrArg EReal.toReal (h.2.2.2 k hkN)
  have c2 := congrArg EReal.toReal (h'.2.2.2 k hkN)
  rw [EReal.toReal_coe] at c1 c2
  simp only [show k + 1 + 1 = k + 2 from rfl] at a2 b2
  linarith

/-- comparison with ordered endpoints -/
theorem HasPotential.lloyd_mono (hU : StrictConvexOn ℝ univ U) {a b a' b' : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a' b' N x') (ha : a ≤ a') (hb : b ≤ b') : ∀ j ≤ N, x j ≤ x' j := by
  simpa using hp.lloyd_le_add hU h h' le_rfl (by simpa using ha) (by simpa using hb)

/-- **uniqueness** of the solution of the midpoint equations -/
theorem HasPotential.lloyd_unique (hU : StrictConvexOn ℝ univ U) {a b : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a b N x') : ∀ j ≤ N, x j = x' j := fun j hj =>
  le_antisymm (hp.lloyd_mono hU h h' le_rfl le_rfl j hj) (hp.lloyd_mono hU h' h le_rfl le_rfl j hj)

/-- the interior cuts increase strictly when one endpoint does -/
theorem HasPotential.lloyd_lt (hU : StrictConvexOn ℝ univ U) {a b a' b' : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsLloyd p.meas a b N x)
    (h' : IsLloyd p.meas a' b' N x') (ha : a ≤ a') (hb : b ≤ b') (hne : a < a' ∨ b < b') {j : ℕ} (h0 : 0 < j) (hj : j < N) : x j < x' j := by
  have hle := hp.lloyd_mono hU h h' ha hb
  refine lt_of_le_of_ne (hle j hj.le) fun e => ?_
  -- equality at an interior cut passes to its neighbours
  have nb (i : ℕ) (hi : i + 1 < N) (e : x (i + 1) = x' (i + 1)) : x i = x' i ∧ x (i + 2) = x' (i + 2) := by
    have l1 := h.2.2.1 i (by omega)
    have l2 := h.2.2.1 (i + 1) hi
    have l1' := h'.2.2.1 i (by omega)
    have l2' := h'.2.2.1 (i + 1) hi
    have a1 := hp.cellMean_mono l1 l1' (hle i (by omega)) e.le
    have a2 := hp.cellMean_mono l2 l2' e.le (hle (i + 2) (by omega))
    have c1 := congrArg EReal.toReal (h.2.2.2 i hi)
    have c2 := congrArg EReal.toReal (h'.2.2.2 i hi)
    rw [EReal.toReal_coe] at c1 c2
    have c3 := congrArg EReal.toReal e
    simp only [show i + 1 + 1 = i + 2 from rfl] at a2 l2 l2'
    exact ⟨(hp.cellMean_eq_iff l1 l1' (hle i (by omega)) e.le (by linarith)).1,
      (hp.cellMean_eq_iff l2 l2' e.le (hle (i + 2) (by omega)) (by linarith)).2⟩
  have step (i : ℕ) (hi : i + 1 < N) : (x i = x' i ∧ x (i + 1) = x' (i + 1)) ↔ (x (i + 1) = x' (i + 1) ∧ x (i + 2) = x' (i + 2)) :=
    ⟨fun h1 => ⟨h1.2, (nb i hi h1.2).2⟩, fun h1 => ⟨(nb i hi h1.1).1, h1.1⟩⟩
  have all (i : ℕ) (hi : i < N) : (x i = x' i ∧ x (i + 1) = x' (i + 1)) ↔ (x 0 = x' 0 ∧ x 1 = x' 1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [← ih (by omega)]; exact (step i hi).symm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have h1 := (all i (by omega)).1 ⟨(nb i hj e).1, e⟩
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have h2 := (all M (by omega)).2 h1
  rcases hne with hl | hl
  · exact hl.ne (by rw [← h.1, ← h'.1]; exact h1.1)
  · exact hl.ne (by rw [← h.2.1, ← h'.2.1]; exact h2.2)

omit hp in
theorem IsOptimalPartition.congr {p : Measure ℝ} {a b : EReal} {N : ℕ} {x x' : ℕ → EReal} (h : IsOptimalPartition p a b N x)
    (e : ∀ j ≤ N, x j = x' j) : IsOptimalPartition p a b N x' := by
  refine ⟨⟨by rw [← e 0 (by omega)]; exact h.1.1, by rw [← e N le_rfl]; exact h.1.2.1, fun j hj => ?_⟩, fun y hy => ?_⟩
  · rw [← e j (by omega), ← e (j + 1) hj]; exact h.1.2.2 j hj
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (h.2 y hy)
    rw [Finset.mem_range] at hj
    rw [e j (by omega), e (j + 1) hj]

/-- a solution of the midpoint equations is the optimal partition -/
theorem HasPotential.isLloyd_iff (hU : StrictConvexOn ℝ univ U) {a b : EReal} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {x : ℕ → EReal} :
    IsLloyd p.meas a b N x ↔ IsOptimalPartition p.meas a b N x := by
  refine ⟨fun h => ?_, hp.optimal_isLloyd hab⟩
  obtain ⟨y, hy⟩ := hp.exists_isOptimalPartition hab.le hN
  exact hy.congr (hp.lloyd_unique hU (hp.optimal_isLloyd hab hy) h)

end SGF
