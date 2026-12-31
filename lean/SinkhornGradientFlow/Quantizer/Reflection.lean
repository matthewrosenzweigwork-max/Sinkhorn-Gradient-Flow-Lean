module
public import SinkhornGradientFlow.Quantizer.Balanced
import TauCeti.Probability.Quantile.Map
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Flow.Isometry

/-! # Reflection of the rank coordinate

Manuscript, lines 12777–12788: under `x ↦ -x` the moving cuts occur in reverse order, so `F` and `F₋`, `A` and `A₋` are
exchanged. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

section line
variable {p p' : PTwo ℝ} (h : p'.meas = p.meas.map Neg.neg)
include h

theorem setIntegral_cell_neg (x y : EReal) (F : ℝ → ℝ) : ∫ v in cell (-y) (-x), F v ∂p'.meas = ∫ v in cell x y, F (-v) ∂p.meas := by
  rw [h]
  refine ((Homeomorph.neg ℝ).measurableEmbedding.setIntegral_map (μ := p.meas) F (cell (-y) (-x))).trans ?_
  refine setIntegral_congr_set (Eventually.of_forall fun v => ?_)
  change ((-y < ((-v : ℝ) : EReal)) ∧ ((-v : ℝ) : EReal) < -x) ↔ _
  rw [EReal.coe_neg, EReal.neg_lt_neg_iff, EReal.neg_lt_neg_iff]
  exact and_comm

theorem real_cell_neg (x y : EReal) : p'.meas.real (cell (-y) (-x)) = p.meas.real (cell x y) := by
  simpa using setIntegral_cell_neg h x y fun _ => 1

theorem cellMean_neg (x y : EReal) : cellMean p'.meas (-y) (-x) = -cellMean p.meas x y := by
  rw [cellMean_def, cellMean_def, real_cell_neg h, setIntegral_cell_neg h, integral_neg, mul_neg]

theorem IsLloyd.neg {a b : EReal} {N : ℕ} {x : ℕ → EReal} (hx : IsLloyd p.meas a b N x) : IsLloyd p'.meas (-b) (-a) N fun j => -x (N - j) := by
  refine ⟨by simp only [Nat.sub_zero, hx.2.1], by simp only [Nat.sub_self, hx.1], fun j hj => ?_, fun j hj => ?_⟩
  · have := hx.2.2.1 (N - (j + 1)) (by omega)
    rw [show N - (j + 1) + 1 = N - j by omega] at this
    exact EReal.neg_lt_neg_iff.2 this
  · have := hx.2.2.2 (N - (j + 2)) (by omega)
    rw [show N - (j + 2) + 1 = N - (j + 1) by omega, show N - (j + 2) + 2 = N - j by omega] at this
    simp only [cellMean_neg h]
    rw [this, ← EReal.coe_neg]
    congr 1
    rw [← this]; ring

variable {U U' : ℝ → ℝ} (hp : HasPotential p U) (hU : StrictConvexOn ℝ univ U) (hp' : HasPotential p' U') (hU' : StrictConvexOn ℝ univ U')
include hp hp'

theorem rankOf_neg (x : EReal) : rankOf p'.meas (-x) = 1 - rankOf p.meas x := by
  rw [hp'.rankOf_eq, hp.rankOf_eq]
  have := real_cell_neg h x ⊤
  rw [EReal.neg_top] at this
  rw [this]
  have e : p.meas.real (cell ⊥ ⊤) = 1 := by rw [← hp.rankOf_eq, rankOf_top]
  induction x with
  | bot => rw [e, cell_eq_empty le_rfl, measureReal_empty, sub_zero]
  | coe x => rw [← e, hp.real_cell_split (EReal.bot_lt_coe x) (EReal.coe_lt_top x)]; ring
  | top => rw [e, cell_eq_empty le_rfl, measureReal_empty, sub_self]

include hU hU'

theorem residMin_neg {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b) : residMin p'.meas N (-b) (-a) = residMin p.meas N a b := by
  have hab' := EReal.coe_lt_coe_iff.2 hab
  have l := hp.optCuts_lloyd hab' (by omega : 1 ≤ N)
  have l' := l.neg h
  have e (j : ℕ) (hj : j ≤ N) : optCuts p'.meas N (-b : EReal) (-a : EReal) j = -optCuts p.meas N a b (N - j) :=
    hp'.optCuts_eq hU' (EReal.neg_lt_neg_iff.2 hab') (by omega) l' hj
  have e1 : resid1 p'.meas N (-b) (-a : EReal) = -resid2 p.meas N a b := by
    rw [resid1, resid2, EReal.coe_neg, e 1 (by omega), cellMean_neg h, ← EReal.neg_top, cellMean_neg h]; ring
  have e2 : resid2 p'.meas N (-b : EReal) (-a) = -resid1 p.meas N a b := by
    rw [resid1, resid2, EReal.coe_neg, e (N - 1) (by omega), show N - (N - 1) = 1 by omega, cellMean_neg h, ← EReal.neg_bot, cellMean_neg h]; ring
  rw [residMin, residMin, EReal.coe_neg, EReal.coe_neg, e1, e2, neg_neg, min_comm]

end line

namespace RankData

/-- the data of the reflected target -/
@[expose] def IsReflection (S S' : RankData) : Prop :=
  S'.n = S.n ∧ S'.τ = S.τ ∧ S'.p.meas = S.p.meas.map Neg.neg ∧ S'.P.meas = S.P.meas.map Neg.neg ∧ ∀ x, S'.U x = S.U (-x)

theorem IsReflection.symm {S S' : RankData} (h : S.IsReflection S') : S'.IsReflection S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e (μ : Measure ℝ) : (μ.map Neg.neg).map Neg.neg = μ := by
    rw [Measure.map_map measurable_neg measurable_neg]; simp
  exact ⟨h1.symm, h2.symm, by rw [h3, e], by rw [h4, e], fun x => by rw [h5, neg_neg]⟩

namespace Valid

theorem exists_reflection {S : RankData} (hS : S.Valid) : ∃ S' : RankData, S'.Valid ∧ S.IsReflection S' := by
  let T : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hT : (T : ℝ → ℝ) = Neg.neg := rfl
  have hTs : (T.symm : ℝ → ℝ) = Neg.neg := rfl
  have e (q : PTwo ℝ) : (PTwo.mapIso T q).meas = q.meas.map Neg.neg := PTwo.mapIso_meas T q
  have ht : IsRankTarget (fun x => S.U (T.symm x)) (PTwo.mapIso T S.p) := by
    have h := hS.target
    refine ⟨h.contDiff.comp (contDiff_isometry T.symm), hessianGE_comp_isometry_symm T h.contDiff h.ge,
      hessianLE_comp_isometry_symm T h.contDiff h.le, hasPotential_mapIso T h.contDiff.continuous.measurable h.potential, ?_⟩
    rw [e, integral_map measurable_neg.aemeasurable (by fun_prop), integral_neg, h.centered, neg_zero]
  obtain ⟨z, g, hz⟩ := ht.potential.exists_isRankCoordinate ht.strictConvexOn hS.three_le
  refine ⟨⟨fun x => S.U (T.symm x), PTwo.mapIso T S.p, PTwo.mapIso T S.P, S.n, S.τ, z, g⟩, ⟨ht, hS.three_le, hS.tau_pos, ?_, ?_, hz⟩,
    rfl, rfl, e _, e _, fun x => rfl⟩
  · refine hS.tau_le.trans (le_of_eq ?_)
    rw [totalVar_mapIso]
  · change (PTwo.mapIso T S.P).meas = (PTwo.mapIso T S.p).meas.map fun x => x / S.τ
    rw [e, e, show S.P.meas = _ from hS.rescaled, Measure.map_map measurable_neg (by fun_prop), Measure.map_map (by fun_prop) measurable_neg]
    congr 1; funext x; simp only [Function.comp_apply]; ring

/-- the coordinate along any partition between two exterior cuts with vanishing `min(𝓡₁, -𝓡₂)` -/
theorem g_of_zero {S : RankData} (hS : S.Valid) {a b : ℝ} {x : ℕ → EReal} (ha : (a : EReal) < S.z 1) (hb : S.z (S.n - 1) < b)
    (hx : IsLloyd S.p.meas a b (S.n - 1) x) (h0 : residMin S.p.meas (S.n - 1) a b = 0) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ j ≤ S.n - 1, S.g (rankOf S.p.meas (x j)) = j + θ := by
  have h3 := hS.three_le
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ S.n by omega)
  have hN2 : 2 ≤ N := by omega
  have hN' : S.n - 1 = N := by omega
  have hl := hS.lloyd
  rw [hN] at hl
  rw [hN'] at hb hx h0
  have e1 := (hl.coe_toReal one_pos (by omega)).symm
  have e2 := (hl.coe_toReal (by omega : 0 < N) (by omega)).symm
  have h12 := hS.hp.cuts_lt hS.hU hN2 hl e1 e2
  have hab : (a : EReal) < b := (ha.trans (by rw [e1, e2]; exact EReal.coe_lt_coe_iff.2 h12)).trans hb
  obtain ⟨k1, k2⟩ := hS.hp.least_of_residMin_eq_zero hS.hU hN2 hl ha hb ((hS.hp.isLloyd_iff hS.hU hab (by omega)).1 hx) h0
  have r0 : 0 < rankOf S.p.meas (S.z 1) := by rw [← rankOf_bot S.p.meas]; exact hS.hp.strictMono_rankOf (bot_le.trans_lt ha)
  refine ⟨rankOf S.p.meas a / rankOf S.p.meas (S.z 1), ⟨div_pos ?_ r0, (div_lt_one r0).2 (hS.hp.strictMono_rankOf ha)⟩, fun j hj => ?_⟩
  · rw [← rankOf_bot S.p.meas]; exact hS.hp.strictMono_rankOf (EReal.bot_lt_coe a)
  · have := hS.coordinate.moving a b x ha (by rw [hN']; exact hb.le) (by rw [hN]; exact k1) (by rw [hN', hN]; exact k2) j (by omega)
    rw [← rankOf_coe] at this
    exact this

variable {S S' : RankData} (hS : S.Valid) (hS' : S'.Valid) (h : S.IsReflection S')
include hS hS' h

theorem z_neg {j : ℕ} (hj : j ≤ S.n) : S'.z j = -S.z (S.n - j) := by
  have h1 := hS.lloyd.neg h.2.2.1
  rw [EReal.neg_top, EReal.neg_bot] at h1
  have h2 := hS'.lloyd
  rw [h.1] at h2
  exact hS'.hp.lloyd_unique hS'.hU h2 h1 j hj

theorem cut_neg {j : ℕ} (hj : j ≤ S.n) : S'.cut j = 1 - S.cut (S.n - j) := by
  rw [hS'.cut_eq (by rw [h.1]; exact hj), hS.z_neg hS' h hj, rankOf_neg h.2.2.1 hS.hp hS'.hp, hS.cut_eq (by omega)]

/-- the reflected `F` is `1 - F₋(1 - s)` -/
theorem F_neg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S'.F s = 1 - S.Fm (1 - s) := by
  have h3 := hS.three_le
  have en := h.1
  -- integer cuts
  have int (j : ℕ) (hj : j ≤ S.n) (e : 1 - s = S.cut j) : S'.F s = 1 - S.Fm (1 - s) := by
    have e' : s = S'.cut (S.n - j) := by
      rw [hS.cut_neg hS' h (by omega), show S.n - (S.n - j) = j by omega, ← e]; ring
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [e, hS.Fm_eq_zero (by rw [hS.cut_zero]; exact (hS.cut_mem (by omega)).1) (hS.cut_mem (by omega)).1, sub_zero]
      rw [hS.cut_zero] at e
      exact hS'.F_eq_one (by rw [show s = 1 by linarith]; exact (hS'.cut_mem (by omega)).2) hs.2
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [Nat.succ_eq_add_one] at *
      rw [e, hS.Fm_cut hj, e', hS'.F_cut (by omega), hS.cut_neg hS' h (by omega), show S.n - (S.n - (i + 1) + 1) = i by omega]
  rcases hs.1.eq_or_lt with h0 | h0
  · exact int S.n le_rfl (by rw [hS.cut_n, ← h0, sub_zero])
  obtain ⟨ξ, a1, a2, a3, a4⟩ := hS.exists_chain
  obtain ⟨θ, hθ, j, hj, e, eg⟩ := hS.exists_param a3 (show 1 - s ∈ Ico (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith⟩)
  rcases hθ.1.eq_or_lt with h1 | h1
  · refine int j (by omega) ?_
    rw [e, hS.cut_eq (by omega), ← h1, (a2 j hj).1]
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨h1, hθ.2⟩
  obtain ⟨a, b, ea, eb, ha, hb, hz⟩ := a4 θ hθ'
  have hL := a1 θ (Ico_subset_Icc_self hθ)
  rw [ea, eb] at hL
  have hab : a < b := by
    have e1 := (hS.lloyd.coe_toReal one_pos (by omega)).symm
    have e2 := (hS.lloyd.coe_toReal (by omega : 0 < S.n - 1) (by omega)).symm
    have hl := hS.lloyd
    rw [show S.n = S.n - 1 + 1 by omega] at hl
    have h12 := hS.hp.cuts_lt hS.hU (by omega) hl e1 e2
    rw [e1, EReal.coe_lt_coe_iff] at ha
    rw [e2, EReal.coe_lt_coe_iff] at hb
    linarith
  have hL' := hL.neg h.2.2.1
  rw [← EReal.coe_neg, ← EReal.coe_neg] at hL'
  obtain ⟨θ', hθ1, hg⟩ := hS'.g_of_zero (a := -b) (b := -a) (x := fun i => -ξ θ (S.n - 1 - i))
    (by rw [hS.z_neg hS' h (by omega), EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 hb)
    (by rw [en, hS.z_neg hS' h (by omega), show S.n - (S.n - 1) = 1 by omega, EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 ha)
    (by rw [en]; exact hL') (by rw [en, residMin_neg h.2.2.1 hS.hp hS.hU hS'.hp hS'.hU (by omega) hab]; exact hz)
  have es : s = rankOf S'.p.meas (-ξ θ (S.n - 1 - (S.n - 1 - j))) := by
    rw [show S.n - 1 - (S.n - 1 - j) = j by omega, rankOf_neg h.2.2.1 hS.hp hS'.hp, ← e]; ring
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have k1 := hg (S.n - 1) (by omega)
    rw [Nat.sub_zero] at es
    rw [← es] at k1
    have k2 : S'.F s = 1 := by
      refine hS'.F_eq_one ((hS'.coordinate.strictMonoOn.le_iff_le (hS'.cut_mem (by omega)) hs).1 ?_) hs.2
      rw [hS'.g_cut (by omega), en, k1]; linarith [hθ1.1]
    have k3 : S.Fm (1 - s) = 0 := by
      refine hS.Fm_eq_zero ((hS.coordinate.strictMonoOn.le_iff_le ⟨by linarith [hs.2], by linarith⟩ (hS.cut_mem (by omega))).1 ?_) (by linarith [hs.2])
      rw [hS.g_cut (by omega), eg]; push_cast; linarith [hθ.2]
    rw [k2, k3, sub_zero]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    rw [Nat.succ_eq_add_one] at *
    have k1 := hS'.F_eq (Ioo_subset_Icc_self hθ1) hg (show S.n - 1 - (i + 1) < S'.n - 1 by omega)
    rw [← es, show S.n - 1 - (S.n - 1 - (i + 1) + 1) = i by omega, rankOf_neg h.2.2.1 hS.hp hS'.hp] at k1
    rw [k1, e, hS.Fm_eq (Ico_subset_Icc_self hθ) (a3 θ (Ico_subset_Icc_self hθ)) (by omega)]

theorem Fm_neg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : S'.Fm s = 1 - S.F (1 - s) := by
  have := hS'.F_neg hS h.symm (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [sub_sub_cancel] at this
  linarith

theorem quantile_neg {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : S'.p.meas.quantile s = -S.p.meas.quantile (1 - s) := by
  have k1 := hS.hp.rankOf_quantile (s := 1 - s) (by linarith [hs.2]) (by linarith [hs.1])
  have k2 := rankOf_neg h.2.2.1 hS.hp hS'.hp (S.p.meas.quantile (1 - s) : ℝ)
  rw [k1, sub_sub_cancel, ← EReal.coe_neg] at k2
  have k3 := hS'.hp.quantile_rankOf (-S.p.meas.quantile (1 - s))
  rwa [k2] at k3

theorem quantile_P_neg {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : S'.P.meas.quantile s = -S.P.meas.quantile (1 - s) := by
  rw [hS'.quantile_P hs.1 hs.2, hS.quantile_P (by linarith [hs.2]) (by linarith [hs.1]), hS.quantile_neg hS' h hs, h.2.1]; ring

theorem rankMean_neg {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) : rankMean S'.P.meas s t = -rankMean S.P.meas (1 - t) (1 - s) := by
  obtain ⟨x, hx⟩ := hS.hp.exists_rankOf (s := 1 - t) (by linarith) (by linarith)
  obtain ⟨y, hy⟩ := hS.hp.exists_rankOf (s := 1 - s) (by linarith) (by linarith)
  have hxy : x < y := hS.hp.strictMono_rankOf.lt_iff_lt.1 (by rw [hx, hy]; linarith)
  have e1 : s = rankOf S'.p.meas (-y) := by rw [rankOf_neg h.2.2.1 hS.hp hS'.hp, hy]; ring
  have e2 : t = rankOf S'.p.meas (-x) := by rw [rankOf_neg h.2.2.1 hS.hp hS'.hp, hx]; ring
  rw [← hx, ← hy, e1, e2, hS'.rankMean_cell (EReal.neg_lt_neg_iff.2 hxy), hS.rankMean_cell hxy, cellMean_neg h.2.2.1, h.2.1]; ring

theorem A_neg {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : S'.A s = -S.Am (1 - s) := by
  have hs' := Ico_subset_Icc_self hs
  rw [RankData.A, hS.rankMean_neg hS' h hs.1 (hS'.lt_F hs) (hS'.g_F hs').1.2, hS.F_neg hS' h hs', sub_sub_cancel]; rfl

theorem Am_neg {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : S'.Am s = -S.A (1 - s) := by
  have hs' := Ioc_subset_Icc_self hs
  rw [RankData.Am, hS.rankMean_neg hS' h (hS'.g_Fm hs').1.1 (hS'.Fm_lt hs) hs.2, hS.Fm_neg hS' h hs', sub_sub_cancel]; rfl

theorem density_neg (s : ℝ) : S'.density s = S.density (1 - s) := by
  have h3 := hS.three_le
  have c1 := hS.cut_lt (i := 0) (j := 1) one_pos (by omega)
  have c2 := hS.cut_lt (i := S.n - 1) (j := S.n) (by omega) le_rfl
  have c3 := hS.cut_lt (i := 1) (j := S.n - 1) (by omega) (by omega)
  rw [hS.cut_zero] at c1; rw [hS.cut_n] at c2
  have e : max (S'.cut 1) (min s (S'.cut (S'.n - 1))) = 1 - max (S.cut 1) (min (1 - s) (S.cut (S.n - 1))) := by
    rw [hS.cut_neg hS' h (by omega), h.1, hS.cut_neg hS' h (by omega), show S.n - (S.n - 1) = 1 by omega]
    rcases le_total s (1 - S.cut 1) with k | k <;> rcases le_total (1 - s) (S.cut (S.n - 1)) with k' | k'
    · rw [min_eq_left k, min_eq_left k', max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left k, min_eq_right k', max_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right k, min_eq_left k', max_eq_right (by linarith), max_eq_left (by linarith)]
    · linarith
  have hr : max (S'.cut 1) (min s (S'.cut (S'.n - 1))) ∈ Ioo (0 : ℝ) 1 := by
    rw [e]
    exact ⟨by linarith [max_lt (c3.trans c2) ((min_le_right (1 - s) (S.cut (S.n - 1))).trans_lt c2)], by linarith [le_max_left (S.cut 1) (min (1 - s) (S.cut (S.n - 1)))]⟩
  rw [RankData.density, RankData.density, hS.quantile_P_neg hS' h hr, e, sub_sub_cancel, h.2.1]
  congr 1
  rw [lineDensity, lineDensity, h.2.2.2.2, ← integral_neg_eq_self]
  simp only [h.2.2.2.2, neg_neg, mul_neg]

theorem L_neg (s : ℝ) : S'.L s = S.L (1 - s) := by
  rw [RankData.L, RankData.L, RankData.K, RankData.K, hS.density_neg hS' h, h.1, h.2.1]

theorem mu_neg (s : ℝ) : S'.mu s = S.mu (1 - s) := by rw [RankData.mu, RankData.mu, hS.density_neg hS' h, hS.L_neg hS' h]

end Valid
end RankData
end SGF
