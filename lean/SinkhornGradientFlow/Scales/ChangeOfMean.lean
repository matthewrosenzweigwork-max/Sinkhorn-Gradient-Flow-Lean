module
public import SinkhornGradientFlow.Scales.Moving

/-! # Changes of the mean under changes of rank, and the interior ranks

Manuscript, (sc:changes-of-mean) and (sc:levelmeans), lines 13076–13102. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- the integral over an interval of ranks through its mean -/
theorem sq_integral_sub_le (p : PTwo ℝ) (c : ℝ) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ y in u..v, (p.meas.quantile y - c)) ^ 2 ≤ |v - u| * |∫ y in u..v, (p.meas.quantile y - c) ^ 2| := by
  have key {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : u < v) :
      (∫ y in u..v, (p.meas.quantile y - c)) ^ 2 ≤ |v - u| * |∫ y in u..v, (p.meas.quantile y - c) ^ 2| := by
    have k := sq_mean_sub_le p c hu.1 h hv.2
    have h0 : 0 < v - u := sub_pos.2 h
    have e : ∫ y in u..v, (p.meas.quantile y - c) = (v - u) * (rankMean p.meas u v - c) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_quantile p hu hv) (by simp), intervalIntegral.integral_const, smul_eq_mul, rankMean]
      field_simp
    rw [e, abs_of_pos h0, abs_of_nonneg (intervalIntegral.integral_nonneg h.le fun y _ => sq_nonneg _)]
    rw [le_inv_mul_iff₀ h0] at k
    calc _ = (v - u) * ((v - u) * (rankMean p.meas u v - c) ^ 2) := by ring
      _ ≤ _ := by gcongr
  rcases lt_trichotomy u v with h | rfl | h
  · exact key hu hv h
  · simp
  · have := key hv hu h
    rw [intervalIntegral.integral_symm, neg_sq, abs_sub_comm, intervalIntegral.integral_symm v u, abs_neg]; exact this

namespace RankData

/-- the two sides differ by the integrals over the end pieces -/
theorem exists_change_of_mean (k : ℕ) {c : ℝ} (hc0 : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    ∀ s u v u' v' δ, S.Near k s u → S.Near k s v → S.Near k s u' → S.Near k s v' → c * S.mu s ≤ v - u → c * S.mu s ≤ v' - u' →
      |u - u'| ≤ δ * S.mu s → |v - v'| ≤ δ * S.mu s →
      |rankMean S.p.meas u v - rankMean S.p.meas u' v'| ≤ C * (√δ + δ) * S.len s := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨W, W1, N₂, hw⟩ := exists_window_sq k
  have W0 : 0 < W := by linarith
  set B := 2 * √W / c + 2 * √(W / c) / c with hB
  have hW : 0 < √W := Real.sqrt_pos.2 W0
  have hWc : 0 < √(W / c) := Real.sqrt_pos.2 (by positivity)
  refine ⟨1 + B, by have : 0 < B := by positivity
                    linarith, max N₁ N₂, fun S hS hn s u v u' v' δ hu hv hu' hv' h1 h2 h3 h4 => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have hw := hw S hS ((le_max_right _ _).trans hn) s
  have m0 := hS.mu_pos s
  have l0 := hc.len_pos hS s
  have δ0 : 0 ≤ δ := by
    by_contra hneg
    have := (abs_nonneg _).trans h3
    nlinarith [not_le.1 hneg]
  have mem {x : ℝ} (hx : S.Near k s x) : x ∈ Icc (0 : ℝ) 1 := by obtain ⟨_, i, -, hi, -⟩ := hx; exact hS.inCell_mem hi
  have pos1 : 0 < v - u := lt_of_lt_of_le (by positivity) h1
  have pos2 : 0 < v' - u' := lt_of_lt_of_le (by positivity) h2
  set a := S.pos s
  set X := S.p.meas.quantile
  -- an end piece
  have piece {x y : ℝ} (hx : S.Near k s x) (hy : S.Near k s y) (hxy : |x - y| ≤ δ * S.mu s) : |∫ r in x..y, (X r - a)| ≤ √W * √δ * (S.mu s * S.len s) := by
    refine abs_le_of_sq_le_sq ((sq_integral_sub_le S.p a (mem hx) (mem hy)).trans ?_) (by positivity)
    have : |∫ r in x..y, (X r - a) ^ 2| ≤ W * (S.mu s * S.len s ^ 2) := by
      rcases le_total x y with h | h
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h fun y _ => sq_nonneg _)]; exact hw _ _ h hx hy
      · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg (intervalIntegral.integral_nonneg h fun y _ => sq_nonneg _)]; exact hw _ _ h hy hx
    rw [abs_sub_comm] at hxy
    calc _ ≤ δ * S.mu s * (W * (S.mu s * S.len s ^ 2)) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt W0.le, Real.sq_sqrt δ0]; ring
  have i1 {x y : ℝ} (hx : S.Near k s x) (hy : S.Near k s y) : IntervalIntegrable (fun r => X r - a) volume x y :=
    (intervalIntegrable_quantile _ (mem hx) (mem hy)).sub (by simp)
  have em {x y : ℝ} (hx : S.Near k s x) (hy : S.Near k s y) (h : 0 < y - x) : ∫ r in x..y, (X r - a) = (y - x) * (rankMean S.p.meas x y - a) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_quantile _ (mem hx) (mem hy)) (by simp), intervalIntegral.integral_const, smul_eq_mul, rankMean]
    field_simp
  have split : ∫ r in u..v, (X r - a) = (∫ r in u..u', (X r - a)) + (∫ r in u'..v', (X r - a)) + ∫ r in v'..v, (X r - a) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (i1 hu hu') (i1 hu' hv'), intervalIntegral.integral_add_adjacent_intervals (i1 hu hv') (i1 hv' hv)]
  rw [em hu hv pos1, em hu' hv' pos2] at split
  have p1 := piece hu hu' h3
  have p2 := piece hv' hv (by rwa [abs_sub_comm])
  have mean : |rankMean S.p.meas u' v' - a| ≤ √(W / c) * S.len s := by
    refine abs_le_of_sq_le_sq ((sq_mean_sub_le S.p a (mem hu').1 (sub_pos.1 pos2) (mem hv').2).trans ?_) (by positivity)
    calc _ ≤ (c * S.mu s)⁻¹ * (W * (S.mu s * S.len s ^ 2)) := by
          gcongr
          · exact intervalIntegral.integral_nonneg (sub_pos.1 pos2).le fun y _ => sq_nonneg _
          · exact hw _ _ (sub_pos.1 pos2).le hu' hv'
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  set M := rankMean S.p.meas u v
  set M' := rankMean S.p.meas u' v'
  have e : (v - u) * (M - M') = (∫ r in u..u', (X r - a)) + (∫ r in v'..v, (X r - a)) + (M' - a) * ((v' - v) + (u - u')) := by linear_combination split
  have q : (v - u) * |M - M'| ≤ 2 * (√W * √δ * (S.mu s * S.len s)) + √(W / c) * S.len s * (2 * (δ * S.mu s)) := by
    rw [← abs_of_pos pos1, ← abs_mul, e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by linarith)) ?_)
    rw [abs_mul]
    have : |v' - v + (u - u')| ≤ 2 * (δ * S.mu s) := (abs_add_le _ _).trans (by rw [abs_sub_comm v' v]; linarith)
    gcongr
  have q2 : c * S.mu s * |M - M'| ≤ c * S.mu s * (B * (√δ + δ) * S.len s) := by
    calc _ ≤ (v - u) * |M - M'| := by gcongr
      _ ≤ _ := q
      _ = c * S.mu s * ((2 * √W / c * √δ + 2 * √(W / c) / c * δ) * S.len s) := by field_simp
      _ ≤ c * S.mu s * ((2 * √W / c * (√δ + δ) + 2 * √(W / c) / c * (√δ + δ)) * S.len s) := by
          have := Real.sqrt_nonneg δ
          gcongr <;> linarith
      _ = _ := by rw [hB]; ring
  refine (le_of_mul_le_mul_left q2 (by positivity)).trans ?_
  have := Real.sqrt_nonneg δ
  gcongr; linarith

/-- (sc:levelmeans) in the original units, for the upper mean -/
theorem exists_level_mean {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s ∈ Ioo (0 : ℝ) 1, S.Interior α s →
    (C⁻¹ * S.len s ≤ rankMean S.p.meas s (S.F s) - S.p.meas.quantile s ∧ rankMean S.p.meas s (S.F s) - S.p.meas.quantile s ≤ C * S.len s) ∧
    (C⁻¹ * S.len s ≤ S.p.meas.quantile s - rankMean S.p.meas (S.Fm s) s ∧ S.p.meas.quantile s - rankMean S.p.meas (S.Fm s) s ≤ C * S.len s) := by
  obtain ⟨C, C1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨M, M1, N₂, hmov⟩ := exists_moving
  obtain ⟨V, V1, N₃, hlev⟩ := exists_level hα
  obtain ⟨W, W1, N₄, hw⟩ := exists_window_sq 1
  have C0 : 0 < C := by linarith
  have M0 : 0 < M := by linarith
  have W0 : 0 < W := by linarith
  set B := M + V + (1 + W / α) + 2 * C ^ 6 / α with hB
  have t1 : 0 < W / α := by positivity
  have t2 : 0 < 2 * C ^ 6 / α := by positivity
  set N := max (max N₁ N₂) (max N₃ N₄) with hN
  have main (S : RankData) (hS : S.Valid) (hn : N ≤ S.n) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (hi : S.Interior α s) :
      B⁻¹ * S.len s ≤ rankMean S.p.meas s (S.F s) - S.p.meas.quantile s ∧ rankMean S.p.meas s (S.F s) - S.p.meas.quantile s ≤ B * S.len s := by
    have hc := hsc S hS ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hmov := hmov S hS ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) s hs.1.le
    have hlev := (hlev S hS ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) s hs hi).1
    have hw := hw S hS ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) s s (S.F s)
    have l0 := hc.len_pos hS s
    have m0 := hS.mu_pos s
    have q0 := hS.third_pos s
    have hsm := Ioo_subset_Icc_self hs
    have hsF := hS.lt_F ⟨hs.1.le, hs.2⟩
    have near := hS.near_F hsm
    rcases le_total s (S.cut (S.n - 1)) with h | h
    · obtain ⟨-, a1, a2, -⟩ := hmov h
      constructor
      · refine le_trans ?_ (a2 hs.1); gcongr; linarith
      · have := (abs_le.1 a1).2
        have := (abs_le.1 hlev).1
        calc _ ≤ (M + V) * S.len s := by linarith
          _ ≤ _ := by gcongr; linarith
    · have hw := hw hsF.le (hS.near_between near ⟨le_rfl, hsF.le⟩) near
      have e := hS.F_eq_one h hs.2.le
      rw [e] at hw hsF near ⊢
      have hi1 : α * S.mu s ≤ 1 - s := hi.trans (min_le_right _ _)
      have dens : ∀ u ∈ Ioo s 1, lineDensity S.U (S.p.meas.quantile u) ≤ C ^ 6 * S.third s ^ 3 := fun u hu =>
        (hc.near_density_le hS (hS.near_between near ⟨hu.1.le, hu.2.le⟩) ⟨hs.1.trans hu.1, hu.2⟩).trans (le_of_eq (by ring))
      constructor
      · refine le_trans ?_ (hS.target.mean_sub_ge hs hs.2 le_rfl (by positivity) dens)
        calc _ ≤ (2 * C ^ 6 / α)⁻¹ * S.len s := by gcongr; linarith
          _ = α * S.mu s / (2 * (C ^ 6 * S.third s ^ 3)) := by rw [hS.mu_eq_len]; field_simp
          _ ≤ _ := by gcongr
      · have a := sq_mean_sub_le S.p (S.pos s) hs.1.le hsF le_rfl
        have b : |rankMean S.p.meas s 1 - S.pos s| ≤ (1 + W / α) * S.len s := by
          refine abs_le_of_sq_le_sq (a.trans ?_) (by positivity)
          calc _ ≤ (α * S.mu s)⁻¹ * (W * (S.mu s * S.len s ^ 2)) := by
                gcongr
                exact intervalIntegral.integral_nonneg hsF.le fun y _ => sq_nonneg _
            _ = W / α * S.len s ^ 2 := by field_simp
            _ ≤ (1 + W / α) ^ 2 * S.len s ^ 2 := by gcongr; nlinarith
            _ = _ := by ring
        have := (abs_le.1 b).2
        have := (abs_le.1 hlev).1
        calc _ ≤ ((1 + W / α) + V) * S.len s := by linarith
          _ ≤ _ := by gcongr; linarith
  refine ⟨B, by linarith, N, fun S hS hn s hs hi => ⟨main S hS hn s hs hi, ?_⟩⟩
  obtain ⟨S', hS', hr⟩ := hS.exists_reflection
  have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have k := main S' hS' (by rw [hr.1]; exact hn) (1 - s) hs' (hi.neg hS hS' hr)
  have ht := hS.tau_pos
  have hFm := hS.Fm_lt ⟨hs.1, hs.2.le⟩
  have hFm0 := (hS.g_Fm (Ioo_subset_Icc_self hs)).1.1
  have e : rankMean S'.p.meas (1 - s) (S'.F (1 - s)) = -rankMean S.p.meas (S.Fm s) s := by
    have a := hS.rankMean_neg hS' hr (s := 1 - s) (t := 1 - S.Fm s) (by linarith [hs.2]) (by linarith) (by linarith)
    rw [hS'.rankMean_P (by linarith [hs.2]) (by linarith) (by linarith), sub_sub_cancel, sub_sub_cancel, hS.rankMean_P hFm0 hFm.le hs.2.le] at a
    have et : S'.τ = S.τ := hr.2.1
    rw [et, ← neg_div, div_left_inj' ht.ne'] at a
    rw [hS.F_neg hS' hr ⟨hs'.1.le, hs'.2.le⟩, sub_sub_cancel]; exact a
  rw [len_neg hS hS' hr, sub_sub_cancel, e, hS.quantile_neg hS' hr hs', sub_sub_cancel] at k
  constructor <;> linarith [k.1, k.2]

end RankData
end SGF
