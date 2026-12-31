module
public import SinkhornGradientFlow.Admissible.Separation

/-! # Counting the ranks that cross a given position

Manuscript, Appendix B, lines 13863–13920: (sc:spill), under the comparison (sc:crossbound) at interior ranks with error one. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem CellScales.near_mu_all {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {k : ℕ} {s t : ℝ} (h : S.Near k s t) :
    S.mu t ≤ (C ^ (k + 1)) ^ 2 * S.mu s := hc.near_mu hS h.symm

/-- the second set of (sc:spill) -/
theorem spill_right : ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.Spread q.meas 3 → HasGaussianMoment ν.meas → S.CrossNear α q ν (fun _ => 1) →
    ∀ h ∈ Ioc (0 : ℝ) 1, ∀ x s D : ℝ, IsRank q.meas x s → 0 ≤ D →
      volume.real {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h x - h * D} ≤ C * S.mu s * Real.exp (-D ^ 2 / 4) := by
  obtain ⟨α, hα, h1⟩ := middle_interior
  obtain ⟨a, ha, h2⟩ := cuts_apart
  obtain ⟨B, hB, h3⟩ := self_exceptions
  have c1 := one_le_cellConst
  set M := cellConst ^ 2 with hM
  have M1 : 1 ≤ M := one_le_pow₀ c1
  set W := 3 * (B * cellConst) * M * (2 * M) ^ 5 with hW
  have W0 : 0 < W := by positivity
  refine ⟨α, 2 * W, hα, by positivity, ?_⟩
  have hK : ∀ᶠ S in big, max (4 / a) (8 * (Real.log (2 * M) + 1) / a) ≤ S.K := tendsto_K.eventually_ge_atTop _
  filter_upwards [big_cells, h1, h2, h3, hK] with S hc h1 h2 h3 hK q ν hq hν hcr h hh x s D hx hD
  obtain ⟨hS, hc⟩ := hc
  have h3' := hS.three_le
  have ms := hS.mu_pos s
  have hs := hx.mem
  obtain ⟨i, hi⟩ := hS.exists_inCell hs
  have hin := hi.1
  set E := {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h x - h * D} with hE
  set P : ℕ → Set ℝ := fun l => {t ∈ Icc (S.cut l) (S.cut (l + 1)) | t ∈ E}
  have hcov : E ⊆ ⋃ l ∈ Finset.Ico i S.n, P l := fun t ht => by
    have ht0 : t ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans ht.1.1.le, ht.1.2.le⟩
    obtain ⟨l, hl⟩ := hS.exists_inCell ht0
    have hln := hl.1
    refine mem_iUnion₂.2 ⟨l, Finset.mem_Ico.2 ⟨?_, hln⟩, hl.2, ht⟩
    by_contra hne
    have := hS.cut_mono (i := l + 1) (j := i) (by omega) (by omega)
    linarith [hl.2.2, hi.2.1, ht.1.1]
  -- the exceptional ranks in one cell
  have hEm (l : ℕ) (hl : l < S.n) (d : ℝ) (hd : 0 ≤ d) (H : ∀ t ∈ P l, d ≤ |selfDisp q (q.meas.quantile t)|) :
      volume.real (P l) ≤ 3 * (B * cellConst) * M ^ (l - i + 1) * S.mu s * Real.exp (-d ^ 2 / 4) ∨ l < i := by
    rcases Nat.lt_or_ge l i with hli | hli
    · exact Or.inr hli
    left
    have b1 := h3 q hq (S.cut l) (S.cut (l + 1)) d (hS.cut_mem (by omega)).1 (hS.cut_lt (by omega) (by omega)) (hS.cut_mem (by omega)).2 hd
    have b2 : volume.real (P l) ≤ volume.real {u ∈ Ioo (S.cut l) (S.cut (l + 1)) | d ≤ |selfDisp q (q.meas.quantile u)|} := by
      have hsub : P l ⊆ Icc (S.cut l) (S.cut (l + 1)) ∩ {u | d ≤ |selfDisp q (q.meas.quantile u)|} := fun t ht => ⟨ht.1, H t ht⟩
      refine (measureReal_mono hsub ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne).trans (le_of_eq ?_)
      exact measureReal_congr ((Ioo_ae_eq_Icc (μ := volume)).symm.inter (Filter.EventuallyEqSet.refl _ _))
    refine b2.trans (b1.trans ?_)
    have m1 : S.InCell l (S.cut l) := ⟨hl, le_rfl, hS.cut_mono (by omega) (by omega)⟩
    have m2 : S.InCell l (S.cut (l + 1)) := ⟨hl, hS.cut_mono (by omega) (by omega), le_rfl⟩
    have e : M ^ (l - i + 1) = (cellConst ^ (l - i + 1)) ^ 2 := by rw [hM, ← pow_mul, ← pow_mul, mul_comm]
    have k1 := hc.near_mu_all hS (s := s) (t := S.cut l) ⟨i, l, hi, m1, by omega, by omega⟩ (k := l - i)
    have k2 := hc.near_mu_all hS (s := s) (t := S.cut (l + 1)) ⟨i, l, hi, m2, by omega, by omega⟩ (k := l - i)
    have k3 := (hc.mass l hl (S.cut l) ⟨le_rfl, hS.cut_mono (by omega) (by omega)⟩).2
    rw [← e] at k1 k2
    have k4 : S.cut (l + 1) - S.cut l + S.mu (S.cut l) + S.mu (S.cut (l + 1)) ≤ 3 * cellConst * (M ^ (l - i + 1) * S.mu s) := by
      have k5 : S.cut (l + 1) - S.cut l ≤ cellConst * (M ^ (l - i + 1) * S.mu s) := k3.trans (by gcongr)
      have k6 : M ^ (l - i + 1) * S.mu s ≤ cellConst * (M ^ (l - i + 1) * S.mu s) := le_mul_of_one_le_left (by positivity) c1
      linarith
    calc _ ≤ B * (3 * cellConst * (M ^ (l - i + 1) * S.mu s)) * Real.exp (-d ^ 2 / 4) := by gcongr
      _ = _ := by ring
  -- the displacement at the ranks of `E`
  have hdisp (t : ℝ) (ht : t ∈ E) : D + (condMean unitCoeff q ν (q.meas.quantile t) - condMean unitCoeff q ν x) ≤ -selfDisp q (q.meas.quantile t) := by
    have hxz : x ≤ q.meas.quantile t := hx.le_quantile ht.1.1 ht.1.2
    have := ht.2
    rw [mapT, mapH, mapH] at this
    have k : 0 ≤ (1 - h) * (q.meas.quantile t - x) := mul_nonneg (by linarith [hh.2]) (by linarith)
    refine le_of_mul_le_mul_left ?_ hh.1
    linarith
  have hcell (l : ℕ) (hl : l ∈ Finset.Ico i S.n) : volume.real (P l) ≤ W * S.mu s * Real.exp (-D ^ 2 / 4) * (1 / 2) ^ (l - i) := by
    obtain ⟨hil, hln⟩ := Finset.mem_Ico.1 hl
    rcases Nat.lt_or_ge l (i + 6) with hl6 | hl6
    · have b := (hEm l hln D hD fun t ht => by
        have k1 := hdisp t ht.2
        have k2 := condMean_monotone q hν (hx.le_quantile ht.2.1.1 ht.2.1.2)
        linarith [neg_le_abs (selfDisp q (q.meas.quantile t))]).resolve_right (by omega)
      refine b.trans ?_
      have e1 : M ^ (l - i) ≤ (2 * M) ^ 5 * (1 / 2) ^ (l - i) := by
        calc M ^ (l - i) = (2 * M) ^ (l - i) * (1 / 2) ^ (l - i) := by rw [← mul_pow]; congr 1; ring
          _ ≤ _ := by gcongr; exacts [by linarith, by omega]
      calc _ = 3 * (B * cellConst) * M * M ^ (l - i) * S.mu s * Real.exp (-D ^ 2 / 4) := by rw [pow_succ]; ring
        _ ≤ 3 * (B * cellConst) * M * ((2 * M) ^ 5 * (1 / 2) ^ (l - i)) * S.mu s * Real.exp (-D ^ 2 / 4) := by gcongr
        _ = _ := by rw [hW]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, l = i + 3 + m := ⟨l - i - 3, by omega⟩
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      set G := a * S.K / 2 with hG
      have hG1 : 2 ≤ G := by
        have := (le_max_left _ _).trans hK
        rw [div_le_iff₀ ha] at this; rw [hG]; linarith
      have hG2 : 4 * (Real.log (2 * M) + 1) ≤ G := by
        have := (le_max_right _ _).trans hK
        rw [div_le_iff₀ ha] at this; rw [hG]; linarith
      have b := (hEm (i + 3 + m) hln (D + G * m) (by positivity) fun t ht => by
        have ht0 : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt ht.2.1.1, ht.2.1.2⟩
        have k1 := hdisp t ht.2
        have k2 := cross_le_cut hS h1 hν hcr hx hi (by omega)
        have k3 := cut_le_cross hS h1 hν hcr (isRank_quantile ht0) (l := i + 2 + m) (by rw [show i + 2 + m + 1 = i + 3 + m by omega]; exact ⟨hln, ht.1⟩) (by omega)
        have k4 := h2 (i + 2) (i + 2 + m) (by omega) (by omega) (by omega)
        push_cast at k4
        have k5 : a * S.K * (i + 2 + m - (i + 2) : ℝ) = 2 * (G * m) := by rw [hG]; ring
        rw [k5] at k4
        have k6 : 6 ≤ G * m := by nlinarith
        linarith [neg_le_abs (selfDisp q (q.meas.quantile t))]).resolve_right (by omega)
      refine b.trans ?_
      have e0 : i + 3 + m - i = m + 3 := by omega
      rw [e0]
      have e1 : Real.exp (-(D + G * m) ^ 2 / 4) ≤ Real.exp (-D ^ 2 / 4) * Real.exp (-(Real.log (2 * M) * m)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have j1 : 0 ≤ D * (G * m) := by positivity
        have j2 : 4 * (Real.log (2 * M) * m) ≤ (G * m) ^ 2 := by
          have l0 : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
          calc 4 * (Real.log (2 * M) * m) ≤ G * m := by nlinarith
            _ ≤ (G * m) ^ 2 := le_self_pow₀ (by nlinarith) two_ne_zero
        nlinarith
      have e2 : Real.exp (-(Real.log (2 * M) * m)) = ((2 * M) ^ m)⁻¹ := by
        rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [e2] at e1
      have e3 : M ^ (m + 3) * ((2 * M) ^ m)⁻¹ ≤ (2 * M) ^ 5 * (1 / 2) ^ (m + 3) := by
        rw [mul_pow, pow_add, pow_add]
        have : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ M1 (by norm_num)
        calc _ = M ^ 3 * (1 / 2) ^ m := by rw [one_div, inv_pow]; field_simp
          _ ≤ M ^ 5 * (1 / 2) ^ m := by gcongr
          _ ≤ 4 * (M ^ 5 * (1 / 2) ^ m) := le_mul_of_one_le_left (by positivity) (by norm_num)
          _ = _ := by rw [mul_pow]; ring
      calc _ ≤ 3 * (B * cellConst) * M ^ (m + 3 + 1) * S.mu s * (Real.exp (-D ^ 2 / 4) * ((2 * M) ^ m)⁻¹) := by gcongr
        _ = 3 * (B * cellConst) * M * (M ^ (m + 3) * ((2 * M) ^ m)⁻¹) * S.mu s * Real.exp (-D ^ 2 / 4) := by ring
        _ ≤ 3 * (B * cellConst) * M * ((2 * M) ^ 5 * (1 / 2) ^ (m + 3)) * S.mu s * Real.exp (-D ^ 2 / 4) := by gcongr
        _ = _ := by rw [hW]; ring
  calc volume.real E ≤ volume.real (⋃ l ∈ Finset.Ico i S.n, P l) := by
        refine measureReal_mono hcov ?_
        refine ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun l _ => ?_)).ne
        have hsub : P l ⊆ Icc (S.cut l) (S.cut (l + 1)) := fun t ht => ht.1
        exact (measure_mono hsub).trans_lt measure_Icc_lt_top
    _ ≤ ∑ l ∈ Finset.Ico i S.n, volume.real (P l) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Finset.Ico i S.n, W * S.mu s * Real.exp (-D ^ 2 / 4) * (1 / 2) ^ (l - i) := Finset.sum_le_sum hcell
    _ = W * S.mu s * Real.exp (-D ^ 2 / 4) * ∑ l ∈ Finset.range (S.n - i), (1 / 2 : ℝ) ^ l := by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]; simp
    _ ≤ W * S.mu s * Real.exp (-D ^ 2 / 4) * 2 := by gcongr; exact sum_geometric_two_le _
    _ = _ := by ring

/-- **(sc:spill)** under the comparison at interior ranks -/
theorem spill_count : ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.Spread q.meas 3 → HasGaussianMoment ν.meas → S.CrossNear α q ν (fun _ => 1) →
    ∀ h ∈ Ioc (0 : ℝ) 1, ∀ x s D : ℝ, IsRank q.meas x s → 0 ≤ D →
      volume.real {t ∈ Ioo 0 s | mapH q ν h x + h * D ≤ mapT q ν h (q.meas.quantile t)} +
        volume.real {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h x - h * D} ≤ C * S.mu s * Real.exp (-D ^ 2 / 4) := by
  obtain ⟨α, C, hα, hC, H⟩ := spill_right
  refine ⟨α, 2 * C, hα, by positivity, ?_⟩
  filter_upwards [H, big_valid, big_reflect H] with S H hS hr q ν hq hν hc h hh x s D hx hD
  obtain ⟨S', hS', h'⟩ := hS.exists_reflection
  have b1 := H q ν hq hν hc h hh x s D hx hD
  have b2 := hr S' hS' h' (negLaw q) (negLaw ν) (Spread.neg hS hS' h' hq) (hasGaussianMoment_neg hν) (hc.neg hS hS' h' hα hν) h hh (-x) (1 - s) D hx.neg hD
  rw [hS.mu_neg hS' h', sub_sub_cancel] at b2
  have e : volume.real {t ∈ Ioo (1 - s) 1 | mapT (negLaw q) (negLaw ν) h ((negLaw q).meas.quantile t) ≤ mapH (negLaw q) (negLaw ν) h (-x) - h * D} =
      volume.real {t ∈ Ioo 0 s | mapH q ν h x + h * D ≤ mapT q ν h (q.meas.quantile t)} := by
    rw [Measure.real, Measure.real, ← volume_reflect q (fun y => mapH q ν h x + h * D ≤ mapT q ν h y) hx.mem]
    congr 2
    ext t
    have := mapT_neg (q := q) (h := h) hν (-(negLaw q).meas.quantile t)
    rw [neg_neg] at this
    simp only [mem_setOf_eq, this, mapH_neg hν]
    refine and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  rw [e] at b2
  linarith

end RankData
end SGF
