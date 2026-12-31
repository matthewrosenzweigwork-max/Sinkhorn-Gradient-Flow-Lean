module
public import SinkhornGradientFlow.Admissible.SelfTail
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Admissible.CrossGeneral
public import SinkhornGradientFlow.Scales.LocalScales
public import SinkhornGradientFlow.Modulus.RankIncrement

/-! # Separation of the cross means of distant ranks

Manuscript, Appendix B, lines 13889–13909. The comparison (sc:crossbound) is used only at interior ranks and with error one, and monotonicity of the
cross mean gives the other positions, so the same proof covers the population and the samples. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the comparison (sc:crossbound) at the interior ranks, with error `E(s)`, for the cross mean of the target `ν` of the update -/
@[expose] def CrossNear (S : RankData) (α : ℝ) (q ν : PTwo ℝ) (E : ℝ → ℝ) : Prop := ∀ x s, IsRank q.meas x s → S.Interior α s →
  condMean unitCoeff q ν x ≤ S.A s + E s ∧ S.Am s - E s ≤ condMean unitCoeff q ν x

theorem CrossNear.neg {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (h : S.IsReflection S') {α : ℝ} (hα : 0 < α) {q ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas)
    {E : ℝ → ℝ} (hc : S.CrossNear α q ν E) : S'.CrossNear α (negLaw q) (negLaw ν) (fun s => E (1 - s)) := by
  intro x s hx hi
  have hx' := hx.neg
  rw [negLaw_negLaw] at hx'
  have hi' : S.Interior α (1 - s) := by
    rw [Interior, ← hS.mu_neg hS' h, sub_sub_cancel, min_comm]; exact hi
  have ms := hS'.mu_pos s
  have p : 0 < α * S'.mu s := by positivity
  have i1 := hi.trans (min_le_left _ _)
  have i2 := hi.trans (min_le_right _ _)
  obtain ⟨a, b⟩ := hc _ _ hx' hi'
  have e := condMean_neg (q := q) (.inl hν) (-x)
  rw [neg_neg] at e
  rw [e, hS.A_neg hS' h ⟨by linarith, by linarith⟩, hS.Am_neg hS' h ⟨by linarith, by linarith⟩]
  constructor <;> linarith

/-- the ranks in the finite cells are interior at a fixed level -/
theorem middle_interior : ∃ α : ℝ, 0 < α ∧ ∀ᶠ S in big, ∀ s ∈ Icc (S.cut 1) (S.cut (S.n - 1)), S.Interior α s := by
  have c1 := one_le_cellConst
  refine ⟨(cellConst * (cellConst ^ (0 + 1)) ^ 2)⁻¹, by positivity, ?_⟩
  filter_upwards [big_cells] with S hc s hs
  obtain ⟨hS, hc⟩ := hc
  have h3 := hS.three_le
  have m1 := hS.cut_mem (j := 1) (by omega)
  have m2 := hS.cut_mem (j := S.n - 1) (by omega)
  obtain ⟨j, hj⟩ := hS.exists_inCell (s := s) ⟨m1.1.trans hs.1, hs.2.trans m2.2⟩
  have ms := hS.mu_pos s
  -- a neighbouring cell contains the endpoint
  have nb (a : ℝ) (ha : S.Near 0 s a) : (cellConst * (cellConst ^ (0 + 1)) ^ 2)⁻¹ * S.mu s ≤ cellConst⁻¹ * S.mu a := by
    rw [mul_inv, mul_assoc]
    gcongr
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hc.near_mu hS ha
  have hself := near_self hS (hS.inCell_mem hj)
  have hj1 := hj.1
  rw [Interior]
  refine le_min ?_ ?_
  · -- a full cell lies below
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · have e : s = S.cut 1 := le_antisymm hj.2.2 hs.1
      have := (hc.mass 0 (by omega) s hj.2).1
      have c0 := (hS.cut_mem (j := 0) (by omega)).1
      rw [zero_add, ← e] at this
      exact (nb s hself).trans (this.trans (by linarith))
    · have hl : S.InCell j (S.cut j) := ⟨hj.1, le_rfl, hS.cut_mono (by omega) (by omega)⟩
      have := (hc.mass (j - 1) (by omega) (S.cut j) ⟨hS.cut_mono (by omega) (by omega), by rw [Nat.sub_add_cancel h0]⟩).1
      rw [Nat.sub_add_cancel h0] at this
      have c0 := (hS.cut_mem (j := j - 1) (by omega)).1
      exact (nb _ ⟨j, j, hj, hl, le_rfl, le_rfl⟩).trans (this.trans (by linarith [hj.2.1]))
  · rcases Nat.lt_or_ge (j + 1) S.n with h0 | h0
    · have hl : S.InCell j (S.cut (j + 1)) := ⟨hj.1, hS.cut_mono (by omega) (by omega), le_rfl⟩
      have := (hc.mass (j + 1) h0 (S.cut (j + 1)) ⟨le_rfl, hS.cut_mono (by omega) (by omega)⟩).1
      have c0 := (hS.cut_mem (j := j + 1 + 1) (by omega)).2
      exact (nb _ ⟨j, j, hj, hl, le_rfl, le_rfl⟩).trans (this.trans (by linarith [hj.2.2]))
    · have e2 : j = S.n - 1 := by omega
      have e : s = S.cut j := le_antisymm (by rw [e2]; exact hs.2) hj.2.1
      have := (hc.mass j hj1 s hj.2).1
      have c0 := (hS.cut_mem (j := j + 1) (by omega)).2
      rw [← e] at this
      exact (nb s hself).trans (this.trans (by linarith))

/-- the distance of two cuts, lines 13895–13897 -/
theorem cuts_apart : ∃ c : ℝ, 0 < c ∧ ∀ᶠ S in big, ∀ a b : ℕ, 0 < a → a ≤ b → b < S.n →
    c * S.K * (b - a) ≤ S.P.meas.quantile (S.cut b) - S.P.meas.quantile (S.cut a) := by
  obtain ⟨C, hC, N, h⟩ := cell_orders
  refine ⟨C⁻¹, by positivity, ?_⟩
  filter_upwards [big_valid, eventually_of_large ⟨N, h⟩] with S hS h a b ha hab hb
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have := (h.1 b (by omega) hb (S.cut b) ⟨le_rfl, hS.cut_mono (by omega) (by omega)⟩).1
    have k := (hS.mu_mul_L_sq (S.cut b)).2.1
    have k2 : C⁻¹ * S.K ≤ C⁻¹ * S.L (S.cut b) := by gcongr
    have := ih (by omega)
    push_cast
    linarith

section
variable {S : RankData} (hS : S.Valid) {α : ℝ} (hm : ∀ s ∈ Icc (S.cut 1) (S.cut (S.n - 1)), S.Interior α s) {q ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas)
  (hc : S.CrossNear α q ν fun _ => 1)
include hS hm hν hc

/-- the first line of l. 13893, also outside the range of (sc:approxC) by monotonicity -/
theorem cross_le_cut {x s : ℝ} {i : ℕ} (hx : IsRank q.meas x s) (hi : S.InCell i s) (hn : i + 2 < S.n) :
    condMean unitCoeff q ν x ≤ S.P.meas.quantile (S.cut (i + 2)) + 1 := by
  have c1 : S.cut 1 ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos one_pos (by omega), hS.cut_lt_one (by omega)⟩
  have key (y r : ℝ) (hy : IsRank q.meas y r) (h1 : S.cut 1 ≤ r) (h2 : r ≤ S.cut (i + 1)) : condMean unitCoeff q ν y ≤ S.P.meas.quantile (S.cut (i + 2)) + 1 := by
    have hr := hy.mem
    have h3 : S.F r ≤ S.cut (i + 2) := by
      rw [← hS.F_cut (by omega : i + 1 < S.n)]; exact hS.F_monotoneOn hr (hS.cut_mem (by omega)) h2
    have h4 := hS.cut_lt_one hn
    have h5 := hS.lt_F ⟨hr.1, h2.trans_lt (hS.cut_lt_one (by omega))⟩
    have h6 : S.A r ≤ S.P.meas.quantile (S.F r) := rankMean_le_quantile S.P hr.1 h5 (by linarith)
    have h7 := Measure.monotoneOn_quantile S.P.meas ⟨by linarith [c1.1], by linarith⟩ ⟨by linarith [c1.1], h4⟩ h3
    linarith [(hc y r hy (hm r ⟨h1, h2.trans (hS.cut_mono (by omega) (by omega))⟩)).1]
  rcases le_or_gt (S.cut 1) s with h | h
  · exact key x s hx h hi.2.2
  · exact (condMean_monotone q hν (hx.le_quantile h c1.2)).trans (key _ _ (isRank_quantile c1) le_rfl (hS.cut_mono (by omega) (by omega)))

/-- the second estimate of l. 13893 -/
theorem cut_le_cross {z t : ℝ} {l : ℕ} (hz : IsRank q.meas z t) (hl : S.InCell (l + 1) t) (hl0 : 0 < l) :
    S.P.meas.quantile (S.cut l) - 1 ≤ condMean unitCoeff q ν z := by
  have h3 := hS.three_le
  have hln := hl.1
  have c1 : S.cut (S.n - 1) ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos (by omega) (by omega), hS.cut_lt_one (by omega)⟩
  have key (y r : ℝ) (hy : IsRank q.meas y r) (h1 : S.cut (l + 1) ≤ r) (h2 : r ≤ S.cut (S.n - 1)) : S.P.meas.quantile (S.cut l) - 1 ≤ condMean unitCoeff q ν y := by
    have hr := hy.mem
    have h3 : S.cut l ≤ S.Fm r := by
      rw [← hS.Fm_cut (by omega : l < S.n)]; exact hS.Fm_monotoneOn (hS.cut_mem (by omega)) hr h1
    have h4 := hS.cut_pos hl0 (by omega)
    have h0 := hS.cut_pos (j := l + 1) (by omega) (by omega)
    have h5 := hS.Fm_lt ⟨h0.trans_le h1, hr.2⟩
    have h6 : S.P.meas.quantile (S.Fm r) ≤ S.Am r := by
      have hf : S.Fm r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [c1.2]⟩
      rw [RankData.Am, hS.rankMean_P hf.1.le h5.le hr.2, hS.quantile_P hf.1 hf.2]
      have := hS.target.quantile_le_mean hf h5 hr.2
      have := hS.tau_pos
      gcongr
    have h7 := Measure.monotoneOn_quantile S.P.meas ⟨h4, by linarith [c1.2]⟩ ⟨by linarith, by linarith [c1.2]⟩ h3
    linarith [(hc y r hy (hm r ⟨(hS.cut_mono (by omega) (by omega)).trans h1, h2⟩)).2]
  rcases le_or_gt t (S.cut (S.n - 1)) with h | h
  · exact key z t hz hl.2.1 h
  · exact (key _ _ (isRank_quantile c1) (hS.cut_mono (by omega) (by omega)) le_rfl).trans (condMean_monotone q hν (hz.quantile_le h.le c1.1 c1.2))

end

end RankData
end SGF
