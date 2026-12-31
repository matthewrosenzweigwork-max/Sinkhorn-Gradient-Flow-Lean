module
public import SinkhornGradientFlow.Scales.Windows
public import SinkhornGradientFlow.Scales.LocalDensity

/-! # Interior ranks: (sc:interior), (sc:level)

Manuscript, lines 13015–13034. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

/-- (sc:interior), line 13016: `s` is interior at level `α` -/
@[expose] def Interior (S : RankData) (α s : ℝ) : Prop := α * S.mu s ≤ min s (1 - s)

section reflect
variable {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (h : S.IsReflection S')
include hS hS' h

theorem len_neg (s : ℝ) : S'.len s = S.len (1 - s) := by rw [len, len, h.1, hS.third_neg hS' h]

theorem Interior.neg {α s : ℝ} (hi : S.Interior α s) : S'.Interior α (1 - s) := by
  rw [Interior, hS.mu_neg hS' h, sub_sub_cancel, min_comm]; exact hi

theorem InCell.neg {j : ℕ} {s : ℝ} (hj : S.InCell j s) : S'.InCell (S.n - 1 - j) (1 - s) := by
  have := hj.1
  refine ⟨by rw [h.1]; omega, ?_, ?_⟩
  · rw [hS.cut_neg hS' h (by omega), show S.n - (S.n - 1 - j) = j + 1 by omega]; linarith [hj.2.2]
  · rw [hS.cut_neg hS' h (by omega), show S.n - (S.n - 1 - j + 1) = j by omega]; linarith [hj.2.1]

theorem Near.neg {k : ℕ} {s t : ℝ} (hn : S.Near k s t) : S'.Near k (1 - s) (1 - t) := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := hn
  have := h1.1
  have := h2.1
  exact ⟨_, _, h1.neg hS hS' h, h2.neg hS hS' h, by omega, by omega⟩

theorem density_X_neg {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : lineDensity S'.U (S'.p.meas.quantile (1 - s)) = lineDensity S.U (S.p.meas.quantile s) := by
  have e : S'.U = fun x => S.U (-x) := funext h.2.2.2.2
  rw [hS.quantile_neg hS' h ⟨by linarith [hs.2], by linarith [hs.1]⟩, e, lineDensity_neg, neg_neg, sub_sub_cancel]

end reflect

theorem CellScales.density_quantile_le {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lineDensity S.U (S.p.meas.quantile s) ≤ S.third s ^ 3 := by
  have hT := hS.target
  have h3 := hS.three_le
  have h1 := hc.first
  have h2 := hc.last
  rw [hS.third_cube]
  rcases le_total (S.cut 1) s with a | a
  · rcases le_total s (S.cut (S.n - 1)) with b | b
    · rw [hS.pos_eq a b]
    · rw [hS.pos_high b, ← hS.quantile_cut (by omega : 0 < S.n - 1) (by omega)]
      refine hT.density_antitone ?_ (hS.quantile_mono ⟨hS.cut_pos (by omega) (by omega), hS.cut_lt_one (by omega)⟩ hs b)
      rw [hS.quantile_cut (by omega : 0 < S.n - 1) (by omega)]; linarith
  · rw [hS.pos_low a, ← hS.quantile_cut one_pos (by omega)]
    refine hT.density_monotone ?_ (hS.quantile_mono hs ⟨hS.cut_pos one_pos (by omega), hS.cut_lt_one (by omega)⟩ a)
    rw [hS.quantile_cut one_pos (by omega)]; linarith

/-- (sc:level) in the original units -/
theorem exists_level {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s ∈ Ioo (0 : ℝ) 1, S.Interior α s →
    |S.p.meas.quantile s - S.pos s| ≤ C * S.len s ∧ S.third s ^ 3 ≤ C * lineDensity S.U (S.p.meas.quantile s) := by
  obtain ⟨C₁, b1, N₁, -, hsc⟩ := exists_cellScales
  obtain ⟨C₂, b2, N₂, hsq⟩ := exists_cell_sq
  set R := 1 + C₂ / α with hR
  have R0 : 0 < C₂ / α := by positivity
  set C := R + Real.exp (C₁ * R + (C₁ * R) ^ 2) with hC
  have hE := Real.exp_pos (C₁ * R + (C₁ * R) ^ 2)
  -- the last cell
  have fin (S : RankData) (hS : S.Valid) (hn : max N₁ N₂ ≤ S.n) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (hi : S.Interior α s) (hl : S.cut (S.n - 1) ≤ s) :
      |S.p.meas.quantile s - S.pos s| ≤ R * S.len s := by
    have hc := hsc S hS ((le_max_left _ _).trans hn)
    have h3 := hS.three_le
    have hj : S.InCell (S.n - 1) s := ⟨by omega, hl, by rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n]; exact hs.2.le⟩
    have k := hsq S hS ((le_max_right _ _).trans hn) _ _ hj
    rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n] at k
    have m0 := hS.mu_pos s
    have l0 := hc.len_pos hS s
    have hcl := hS.cut_pos (by omega : 0 < S.n - 1) (by omega)
    have h1 : S.pos s ≤ S.p.meas.quantile s := by
      rw [hS.pos_high hl, ← hS.quantile_cut (by omega : 0 < S.n - 1) (by omega)]
      exact hS.quantile_mono ⟨hcl, hS.cut_lt_one (by omega)⟩ hs hl
    have k2 : (1 - s) * (S.p.meas.quantile s - S.pos s) ^ 2 ≤ C₂ * (S.mu s * S.len s ^ 2) := by
      refine le_trans ?_ k
      calc _ = ∫ u in Ioo s 1, (S.p.meas.quantile s - S.pos s) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hs.2.le]
        _ ≤ ∫ u in Ioo s 1, (S.p.meas.quantile u - S.pos s) ^ 2 := by
            refine setIntegral_mono_on (integrable_const _) ((integrableOn_quantile_sq _ _).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.le)))
              measurableSet_Ioo fun u hu => ?_
            have := hS.quantile_mono hs ⟨hs.1.trans hu.1, hu.2⟩ hu.1.le
            have : 0 ≤ S.p.meas.quantile s - S.pos s := by linarith
            gcongr
        _ ≤ _ := setIntegral_mono_set ((integrableOn_quantile_sq _ _).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hcl.le)))
            (ae_of_all _ fun u => sq_nonneg _) (ae_of_all _ fun u hu => Ioo_subset_Ioo_left hl hu)
    have hi1 : α * S.mu s ≤ 1 - s := hi.trans (min_le_right _ _)
    have k3 : (S.p.meas.quantile s - S.pos s) ^ 2 ≤ C₂ / α * S.len s ^ 2 := by
      have : α * S.mu s * (S.p.meas.quantile s - S.pos s) ^ 2 ≤ C₂ * (S.mu s * S.len s ^ 2) :=
        (mul_le_mul_of_nonneg_right hi1 (sq_nonneg _)).trans k2
      have : S.mu s * (α * (S.p.meas.quantile s - S.pos s) ^ 2) ≤ S.mu s * (C₂ * S.len s ^ 2) := by linarith
      have := le_of_mul_le_mul_left this m0
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
    refine abs_le_of_sq_le_sq (k3.trans ?_) (by positivity)
    rw [mul_pow]; gcongr; rw [hR]; nlinarith
  have R1 : 1 ≤ R := by linarith
  refine ⟨C, by linarith, max N₁ N₂, fun S hS hn s hs hi => ?_⟩
  have hc := hsc S hS ((le_max_left _ _).trans hn)
  have h3 := hS.three_le
  have l0 := hc.len_pos hS s
  have main : |S.p.meas.quantile s - S.pos s| ≤ R * S.len s := by
    rcases le_total (S.cut (S.n - 1)) s with a | a
    · exact fin S hS hn s hs hi a
    rcases le_total (S.cut 1) s with b | b
    · rw [hS.pos_eq b a, sub_self, abs_zero]; positivity
    · obtain ⟨S', hS', hr⟩ := hS.exists_reflection
      have k := fin S' hS' (by rw [hr.1]; exact hn) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (hi.neg hS hS' hr) (by
        rw [hr.1, hS.cut_neg hS' hr (by omega), show S.n - (S.n - 1) = 1 by omega]; linarith)
      rw [len_neg hS hS' hr, hS.pos_neg hS' hr, hS.quantile_neg hS' hr ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel, neg_sub_neg, abs_sub_comm] at k
      exact k
  have hd := hS.target.density_pos (S.p.meas.quantile s)
  exact ⟨main.trans (by gcongr; linarith), (CellScales.near_density hc hS (by linarith) main).2.trans (by gcongr; linarith)⟩

end RankData

/-- **(sc:interior), (sc:level)**, lines 13015–13034: the interior ranks form an interval, and there `Y - Y_cl = O(L)`, `P(Y) ≍ P̂` -/
theorem interior_ranks : (∃ α₀ : ℝ, 0 < α₀ ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ α, 0 < α → α ≤ α₀ → ∀ s,
      α * S.mu s ≤ min s (1 - s) ↔ s ∈ Icc (α * S.mu 0) (1 - α * S.mu 1)) ∧
    ∀ α, 0 < α → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → ∀ s, α * S.mu s ≤ min s (1 - s) →
      |S.P.meas.quantile s - S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1))))| ≤ C * S.L s ∧
      S.τ * lineDensity S.U (S.τ * S.P.meas.quantile s) ≤ C * S.density s ∧
      S.density s ≤ C * (S.τ * lineDensity S.U (S.τ * S.P.meas.quantile s)) := by
  constructor
  · obtain ⟨C, C1, N₀, -, hsc⟩ := RankData.exists_cellScales
    refine ⟨C⁻¹, by positivity, N₀, fun S hS hn α h0 hα s => ?_⟩
    have hc := hsc S hS hn
    have h3 := hS.three_le
    have hlip := hc.abs_mu_sub hS
    have aC : α * C ≤ 1 := by rwa [← le_div_iff₀ (by linarith), one_div]
    -- `μ` is constant in the terminal cells
    have m0 (s : ℝ) (hs : s ≤ S.cut 1) : S.mu s = S.mu 0 := by
      rw [hS.mu_eq, hS.mu_eq, RankData.third, RankData.third, hS.pos_low hs, hS.pos_low (hS.cut_pos one_pos (by omega)).le]
    have m1 (s : ℝ) (hs : S.cut (S.n - 1) ≤ s) : S.mu s = S.mu 1 := by
      rw [hS.mu_eq, hS.mu_eq, RankData.third, RankData.third, hS.pos_high hs, hS.pos_high (hS.cut_lt_one (by omega)).le]
    have mono (s t : ℝ) (h : s ≤ t) : s - α * S.mu s ≤ t - α * S.mu t ∧ s + α * S.mu s ≤ t + α * S.mu t := by
      have h1 := abs_le.1 (hlip t s)
      rw [abs_of_nonneg (sub_nonneg.2 h)] at h1
      have h2 : α * (C * (t - s)) ≤ t - s := by
        calc _ = α * C * (t - s) := by ring
          _ ≤ 1 * (t - s) := by gcongr
          _ = _ := one_mul _
      constructor <;> nlinarith [h1.1, h1.2]
    have k1 := (hc.mass 0 (by omega) 0 ⟨by rw [hS.cut_zero], (hS.cut_mem (by omega)).1⟩).1
    have k2 := (hc.mass (S.n - 1) (by omega) 1 ⟨(hS.cut_mem (by omega)).2, by rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n]⟩).1
    rw [hS.cut_zero, zero_add, sub_zero] at k1
    rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n] at k2
    have e0 : α * S.mu 0 ≤ S.cut 1 := le_trans (by have := hS.mu_pos 0; gcongr) k1
    have e1 : S.cut (S.n - 1) ≤ 1 - α * S.mu 1 := by
      have : α * S.mu 1 ≤ 1 - S.cut (S.n - 1) := le_trans (by have := hS.mu_pos 1; gcongr) k2
      linarith
    have z0 := m0 _ e0
    have z1 := m1 _ e1
    -- strict monotonicity is not needed: compare at the two zeros
    constructor
    · intro h
      have h1 := h.trans (min_le_left _ _)
      have h2 := h.trans (min_le_right _ _)
      constructor
      · by_contra hlt
        rw [m0 s ((not_le.1 hlt).le.trans e0)] at h1; exact hlt h1
      · by_contra hlt
        rw [m1 s (e1.trans (not_le.1 hlt).le)] at h2; linarith [not_le.1 hlt]
    · intro h
      have h1 := (mono _ _ h.1).1
      have h2 := (mono _ _ h.2).2
      rw [z0] at h1
      rw [z1] at h2
      exact le_min (by linarith) (by linarith)
  · intro α hα
    obtain ⟨C, C1, N₀, h⟩ := RankData.exists_level hα
    obtain ⟨C₁, b1, N₁, -, hsc⟩ := RankData.exists_cellScales
    refine ⟨C, by linarith, max N₀ N₁, fun S hS hn s hi => ?_⟩
    have hm := mul_pos hα (hS.mu_pos s)
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hm.trans_le (hi.trans (min_le_left _ _)), by linarith [hi.trans (min_le_right _ _)]⟩
    obtain ⟨h1, h2⟩ := h S hS ((le_max_left _ _).trans hn) s hs hi
    have h3 := (hsc S hS ((le_max_right _ _).trans hn)).density_quantile_le hS hs
    have ht := hS.tau_pos
    have e := hS.quantile_P_eq s
    rw [RankData.clip] at e
    have hq := hS.third_pos s
    rw [e, hS.quantile_P hs.1 hs.2, mul_div_cancel₀ _ ht.ne', hS.density_eq]
    refine ⟨?_, ?_, ?_⟩
    · have e2 : S.len s = S.τ * S.L s := by rw [hS.tau_mul_L, RankData.len]
      rw [e2] at h1
      rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]; linarith
    · calc _ ≤ S.τ * S.third s ^ 3 := by gcongr
        _ ≤ _ := le_mul_of_one_le_left (by positivity) C1
    · calc _ ≤ S.τ * (C * lineDensity S.U (S.p.meas.quantile s)) := by gcongr
        _ = _ := by ring

end SGF
