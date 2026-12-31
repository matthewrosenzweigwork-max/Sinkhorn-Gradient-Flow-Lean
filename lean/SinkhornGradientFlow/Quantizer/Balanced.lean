module
public import SinkhornGradientFlow.Quantizer.RankShift
import TauCeti.Probability.Quantile.Map

/-! # The balance identity

Manuscript, (sc:balanced), lines 12589–12611: `A + A₋ = 2Y` between the first and the last cut, with one-sided
inequalities on the exterior cells. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

section quantile
variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U)
include hp

theorem HasPotential.quantile_rankOf (x : ℝ) : p.meas.quantile (rankOf p.meas x) = x := by
  have h1 : (0 : ℝ) < rankOf p.meas x := by rw [← rankOf_bot p.meas]; exact hp.strictMono_rankOf (EReal.bot_lt_coe x)
  have h2 : rankOf p.meas x < 1 := by rw [← rankOf_top p.meas]; exact hp.strictMono_rankOf (EReal.coe_lt_top x)
  have e (y : ℝ) : cdf p.meas y = rankOf p.meas y := by rw [cdf_eq_real, rankOf_coe]
  rw [← e] at h1 h2 ⊢
  refine Measure.quantile_cdf _ (fun y _ z _ h => ?_) ⟨h1, h2⟩
  rw [e, e]; exact hp.strictMono_rankOf (EReal.coe_lt_coe_iff.2 h)

theorem HasPotential.rankOf_quantile {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : rankOf p.meas (p.meas.quantile s) = s := by
  have := hp.nullSingleton_line
  rw [rankOf_coe, ← cdf_eq_real]; exact Measure.cdf_quantile_of_noAtoms _ h0 h1

theorem HasPotential.quantile_mem_cell_iff {x y : EReal} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    p.meas.quantile s ∈ cell x y ↔ rankOf p.meas x < s ∧ s < rankOf p.meas y := by
  have e := hp.rankOf_quantile hs.1 hs.2
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := hp.strictMono_rankOf h1
    have h2 := hp.strictMono_rankOf h2
    rw [e] at h1 h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [← e] at h1 h2
    exact ⟨hp.strictMono_rankOf.lt_iff_lt.1 h1, hp.strictMono_rankOf.lt_iff_lt.1 h2⟩

/-- integrals over ranks and over cells -/
theorem HasPotential.setIntegral_ranks {F : ℝ → ℝ} (hF : AEStronglyMeasurable F p.meas) (x y : EReal) :
    ∫ u in Ioo (rankOf p.meas x) (rankOf p.meas y), F (p.meas.quantile u) = ∫ v in cell x y, F v ∂p.meas := by
  rw [← integral_indicator (measurableSet_cell x y), ← Measure.setIntegral_comp_quantile_eq_integral p.meas (hF.indicator (measurableSet_cell x y)),
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hu]
    by_cases h : u ∈ Ioo (rankOf p.meas x) (rankOf p.meas y)
    · rw [indicator_of_mem h, indicator_of_mem ((hp.quantile_mem_cell_iff hu).2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hp.quantile_mem_cell_iff hu).1 h'))]
  · simp only [indicator_of_notMem hu]
    exact indicator_of_notMem (fun h : u ∈ Ioo (rankOf p.meas x) (rankOf p.meas y) => hu ⟨(rankOf_mem p x).1.trans_lt h.1, h.2.trans_le (rankOf_mem p y).2⟩) _

theorem HasPotential.rankMean_eq {x y : EReal} (h : x < y) : rankMean p.meas (rankOf p.meas x) (rankOf p.meas y) = cellMean p.meas x y := by
  have hlt := hp.strictMono_rankOf h
  rw [rankMean, intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo, hp.setIntegral_ranks (F := fun v => v) (by fun_prop), cellMean_def]
  congr 2
  have := hp.setIntegral_ranks (F := fun _ => (1 : ℝ)) (by fun_prop) x y
  simpa [Real.volume_real_Ioo_of_le hlt.le] using this

end quantile

namespace RankData
variable {S : RankData} (hS : S.Valid)
include hS
namespace Valid

theorem quantile_P {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : S.P.meas.quantile s = S.p.meas.quantile s / S.τ := by
  rw [show S.P.meas = _ from hS.rescaled]
  exact Measure.quantile_map_of_monotone (g := fun x => x / S.τ) (fun x y h => by have := hS.tau_pos; simp only; gcongr) (by fun_prop) h0 h1

theorem rankMean_P {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) : rankMean S.P.meas s t = rankMean S.p.meas s t / S.τ := by
  rw [rankMean, rankMean, mul_div_assoc, intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_div]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu => hS.quantile_P (h0.trans_lt hu.1) (hu.2.trans_le h1)

theorem rankMean_cell {x y : EReal} (h : x < y) : rankMean S.P.meas (rankOf S.p.meas x) (rankOf S.p.meas y) = cellMean S.p.meas x y / S.τ := by
  rw [hS.rankMean_P (rankOf_mem _ x).1 (hS.hp.strictMono_rankOf h).le (rankOf_mem _ y).2, hS.hp.rankMean_eq h]

/-- averages of the target quantile increase in each endpoint -/
theorem rankMean_mono {s t s' t' : ℝ} (h0 : 0 ≤ s) (hst : s < t) (hst' : s' < t') (h1 : t' ≤ 1) (hs : s ≤ s') (ht : t ≤ t') :
    rankMean S.P.meas s t ≤ rankMean S.P.meas s' t' := by
  obtain ⟨x, rfl⟩ := hS.hp.exists_rankOf h0 (by linarith)
  obtain ⟨y, rfl⟩ := hS.hp.exists_rankOf (h0.trans hst.le) (ht.trans h1)
  obtain ⟨x', rfl⟩ := hS.hp.exists_rankOf (h0.trans hs) (by linarith)
  obtain ⟨y', rfl⟩ := hS.hp.exists_rankOf ((h0.trans hs).trans hst'.le) h1
  have hm := hS.hp.strictMono_rankOf
  rw [hS.rankMean_cell (hm.lt_iff_lt.1 hst), hS.rankMean_cell (hm.lt_iff_lt.1 hst')]
  have := hS.tau_pos
  gcongr
  exact hS.hp.cellMean_mono (hm.lt_iff_lt.1 hst) (hm.lt_iff_lt.1 hst') (hm.le_iff_le.1 hs) (hm.le_iff_le.1 ht)

theorem A_monotoneOn : MonotoneOn S.A (Ico 0 1) := fun s hs t ht h =>
  hS.rankMean_mono hs.1 (hS.lt_F hs) (hS.lt_F ht) (hS.g_F (Ico_subset_Icc_self ht)).1.2 h
    (hS.F_monotoneOn (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) h)

theorem Am_monotoneOn : MonotoneOn S.Am (Ioc 0 1) := fun s hs t ht h =>
  hS.rankMean_mono (hS.g_Fm (Ioc_subset_Icc_self hs)).1.1 (hS.Fm_lt hs) (hS.Fm_lt ht) ht.2
    (hS.Fm_monotoneOn (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht) h) h

/-- the two averages at a cut with neighbours `u < x < v` -/
theorem A_add_Am {u v : EReal} {x : ℝ} (hu : u < x) (hv : x < v) (h1 : S.F (rankOf S.p.meas x) = rankOf S.p.meas v)
    (h2 : S.Fm (rankOf S.p.meas x) = rankOf S.p.meas u) :
    S.A (rankOf S.p.meas x) + S.Am (rankOf S.p.meas x) - 2 * S.P.meas.quantile (rankOf S.p.meas x) =
      (cellMean S.p.meas u x + cellMean S.p.meas x v - 2 * x) / S.τ := by
  have h3 : (0 : ℝ) < rankOf S.p.meas x := by rw [← rankOf_bot S.p.meas]; exact hS.hp.strictMono_rankOf (EReal.bot_lt_coe x)
  have h4 : rankOf S.p.meas x < 1 := by rw [← rankOf_top S.p.meas]; exact hS.hp.strictMono_rankOf (EReal.coe_lt_top x)
  rw [RankData.A, RankData.Am, h1, h2, hS.rankMean_cell hu, hS.rankMean_cell hv, hS.quantile_P h3 h4, hS.hp.quantile_rankOf]
  ring

/-- **(sc:balanced)** -/
theorem balanced :
    (∀ s, S.cut 1 ≤ s → s ≤ S.cut (S.n - 1) → S.A s + S.Am s = 2 * S.P.meas.quantile s) ∧
    (∀ s, 0 < s → s < S.cut 1 → 2 * S.P.meas.quantile s ≤ S.A s + S.Am s) ∧
    ∀ s, S.cut (S.n - 1) < s → s < 1 → S.A s + S.Am s ≤ 2 * S.P.meas.quantile s := by
  have h3 := hS.three_le
  have ht := hS.tau_pos
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ S.n by omega)
  have hN1 : S.n - 1 = N + 1 := by omega
  obtain ⟨ξ, a1, a2, a3, a4⟩ := hS.exists_chain
  have hl := hS.lloyd
  -- an interior cut of a moving partition
  have mid (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (i : ℕ) (hi : i + 1 < S.n - 1) :
      S.A (rankOf S.p.meas (ξ θ (i + 1))) + S.Am (rankOf S.p.meas (ξ θ (i + 1))) = 2 * S.P.meas.quantile (rankOf S.p.meas (ξ θ (i + 1))) := by
    have hL := a1 θ hθ
    have k1 := hL.2.2.1 i (by omega)
    have k2 := hL.2.2.1 (i + 1) hi
    have k3 := hS.F_eq hθ (a3 θ hθ) hi
    have k4 := hS.Fm_eq hθ (a3 θ hθ) (show i < S.n - 1 by omega)
    have k5 := hL.2.2.2 i hi
    simp only [show i + 1 + 1 = i + 2 from rfl] at k2 k3
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (cellMean S.p.meas (ξ θ i) (ξ θ (i + 1)) + cellMean S.p.meas (ξ θ (i + 1)) (ξ θ (i + 2))) / 2 := ⟨_, rfl⟩
    rw [← hX] at k5
    rw [k5] at k1 k2 k3 k4 hX ⊢
    have := hS.A_add_Am k1 k2 k3 k4
    rw [show cellMean S.p.meas (ξ θ i) X + cellMean S.p.meas X (ξ θ (i + 2)) - 2 * X = 0 by linarith, zero_div] at this
    linarith
  refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · have c1 := hS.cut_mem (j := 1) (by omega)
    have c2 := hS.cut_mem (j := S.n - 1) (by omega)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨c1.1.trans h1, h2.trans c2.2⟩
    have hlt : S.cut (S.n - 1) < 1 := by have := hS.cut_lt (i := S.n - 1) (j := S.n) (by omega) le_rfl; rwa [hS.cut_n] at this
    obtain ⟨θ, hθ, j, hj, e, eg⟩ := hS.exists_param a3 ⟨hs'.1, h2.trans_lt hlt⟩
    have g1 := hS.coordinate.strictMonoOn.monotoneOn c1 hs' h1
    have g2 := hS.coordinate.strictMonoOn.monotoneOn hs' c2 h2
    rw [hS.g_cut (by omega), eg] at g1 g2
    have hj0 : j ≠ 0 := by rintro rfl; push_cast at g1; linarith [hθ.2]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [Nat.succ_eq_add_one] at *
    rcases hj.eq_or_lt with hj' | hj'
    · have h0 : θ = 0 := by rw [← hj'] at g2; exact le_antisymm (by linarith) hθ.1
      subst h0
      have k := mid 1 (right_mem_Icc.2 zero_le_one) (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, (a2 i (by omega)).2.1, ← (a2 (i + 1) hj).1, ← e] at k
      exact k
    · rw [e]; exact mid θ (Ico_subset_Icc_self hθ) i hj'
  · have c1 := hS.cut_mem (j := 1) (by omega)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨h1.le, h2.le.trans c1.2⟩
    obtain ⟨θ, hθ, j, hj, e, eg⟩ := hS.exists_param a3 ⟨h1.le, h2.trans_le c1.2⟩
    have g1 := hS.coordinate.strictMonoOn hs' c1 h2
    have g0 := hS.coordinate.strictMonoOn (left_mem_Icc.2 zero_le_one) hs' h1
    rw [hS.g_cut (by omega), eg] at g1
    rw [hS.coordinate.zero, eg] at g0
    have hj0 : j = 0 := by
      by_contra hn
      have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      push_cast at g1; linarith [hθ.1]
    subst hj0
    have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨by simpa using g0, hθ.2⟩
    obtain ⟨a, b, ea, eb, ha, hb, h0⟩ := a4 θ hθ'
    have hL := a1 θ (Ico_subset_Icc_self hθ)
    have k1 := hL.2.2.1 0 (by omega)
    have k3 := hS.F_eq (Ico_subset_Icc_self hθ) (a3 θ (Ico_subset_Icc_self hθ)) (show 0 < S.n - 1 by omega)
    have k4 := hS.Fm_eq_zero (h2.le) h1.le
    have hr : 0 ≤ resid1 S.p.meas (S.n - 1) a b := h0.ge.trans (min_le_left _ _)
    have hab : (a : EReal) < b := by
      have := hS.hp.strictMono_rankOf.lt_iff_lt.1 (show rankOf S.p.meas (ξ θ 0) < rankOf S.p.meas (ξ θ (S.n - 1)) by
        have m := hS.coordinate.strictMonoOn
        rw [← m.lt_iff_lt (rankOf_mem _ _) (rankOf_mem _ _), a3 θ (Ico_subset_Icc_self hθ) _ (by omega), a3 θ (Ico_subset_Icc_self hθ) _ le_rfl]
        have : (0 : ℝ) < ((S.n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.n - 1)
        push_cast; linarith)
      rwa [ea, eb] at this
    rw [ea, eb] at hL
    rw [resid1, hS.hp.optCuts_eq hS.hU hab (by omega) hL (by omega)] at hr
    rw [ea] at e k1 k3
    simp only [zero_add] at k1 k3
    rw [e, ← rankOf_bot S.p.meas] at k4
    have := hS.A_add_Am (EReal.bot_lt_coe a) k1 k3 k4
    rw [← e] at this
    have h5 := div_nonneg hr ht.le
    linarith
  · have c1 := hS.cut_mem (j := S.n - 1) (by omega)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨c1.1.trans h1.le, h2.le⟩
    obtain ⟨θ, hθ, j, hj, e, eg⟩ := hS.exists_param a3 ⟨hs'.1, h2⟩
    have g1 := hS.coordinate.strictMonoOn c1 hs' h1
    rw [hS.g_cut (by omega), eg] at g1
    have hj0 : j = S.n - 1 := by
      by_contra hn
      have : (j : ℝ) + 1 ≤ ((S.n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ S.n - 1)
      linarith [hθ.2]
    subst hj0
    have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hθ.2⟩
    obtain ⟨a, b, ea, eb, ha, hb, h0⟩ := a4 θ hθ'
    have hL := a1 θ (Ico_subset_Icc_self hθ)
    have k1 := hL.2.2.1 N (by omega)
    have k3 := hS.F_eq_one h1.le h2.le
    have k4 := hS.Fm_eq (Ico_subset_Icc_self hθ) (a3 θ (Ico_subset_Icc_self hθ)) (show N < S.n - 1 by omega)
    have hr : resid2 S.p.meas (S.n - 1) a b ≤ 0 := neg_nonneg.1 (h0.ge.trans (min_le_right _ _))
    have hab : (a : EReal) < b := by
      have := hS.hp.strictMono_rankOf.lt_iff_lt.1 (show rankOf S.p.meas (ξ θ 0) < rankOf S.p.meas (ξ θ (S.n - 1)) by
        have m := hS.coordinate.strictMonoOn
        rw [← m.lt_iff_lt (rankOf_mem _ _) (rankOf_mem _ _), a3 θ (Ico_subset_Icc_self hθ) _ (by omega), a3 θ (Ico_subset_Icc_self hθ) _ le_rfl]
        have : (0 : ℝ) < ((S.n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.n - 1)
        push_cast; linarith)
      rwa [ea, eb] at this
    rw [ea, eb] at hL
    rw [resid2, hS.hp.optCuts_eq hS.hU hab (by omega) hL (by omega), show S.n - 1 - 1 = N by omega] at hr
    rw [eb] at e
    rw [← hN1, eb] at k1 k4
    rw [e, ← rankOf_top S.p.meas] at k3
    have := hS.A_add_Am k1 (EReal.coe_lt_top b) k3 k4
    rw [← e] at this
    have h5 := div_nonpos_of_nonpos_of_nonneg hr ht.le
    linarith

theorem primitive_continuousOn : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, S.P.meas.quantile u) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable S.P.meas.quantile volume 0 s := by
  have h1 : IntegrableOn S.P.meas.quantile (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact (Measure.integrableOn_quantile_iff _).2 (integrable_id_PTwo S.P)
  have h2 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (by rw [uIcc_of_le zero_le_one]; exact h1)
  rw [uIcc_of_le zero_le_one] at h2
  refine ⟨h2, fun s hs => ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
  exact h1.mono_set (Icc_subset_Icc_right hs.2)

/-- `A` is continuous, also at the rank `0` -/
theorem A_continuousOn : ContinuousOn S.A (Ico 0 1) := by
  obtain ⟨h1, h2⟩ := hS.primitive_continuousOn
  have hF := hS.F_continuousOn.mono Ico_subset_Icc_self
  have hm : MapsTo S.F (Ico 0 1) (Icc 0 1) := fun s hs => (hS.g_F (Ico_subset_Icc_self hs)).1
  refine ((hF.sub continuousOn_id).inv₀ fun s hs => (sub_pos.2 (hS.lt_F hs)).ne').mul ((h1.comp hF hm).sub (h1.mono Ico_subset_Icc_self)) |>.congr
    fun s hs => ?_
  simp only [RankData.A, rankMean, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, Function.comp_apply, id]
  rw [intervalIntegral.integral_interval_sub_left (h2 _ (hm hs)) (h2 _ (Ico_subset_Icc_self hs))]

/-- `A₋` is continuous, also at the rank `1` -/
theorem Am_continuousOn : ContinuousOn S.Am (Ioc 0 1) := by
  obtain ⟨h1, h2⟩ := hS.primitive_continuousOn
  have hF := hS.Fm_continuousOn.mono Ioc_subset_Icc_self
  have hm : MapsTo S.Fm (Ioc 0 1) (Icc 0 1) := fun s hs => (hS.g_Fm (Ioc_subset_Icc_self hs)).1
  refine ((continuousOn_id.sub hF).inv₀ fun s hs => (sub_pos.2 (hS.Fm_lt hs)).ne').mul ((h1.mono Ioc_subset_Icc_self).sub (h1.comp hF hm)) |>.congr
    fun s hs => ?_
  simp only [RankData.Am, rankMean, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, Function.comp_apply, id]
  rw [intervalIntegral.integral_interval_sub_left (h2 _ (Ioc_subset_Icc_self hs)) (h2 _ (hm hs))]

end Valid
end RankData
end SGF
