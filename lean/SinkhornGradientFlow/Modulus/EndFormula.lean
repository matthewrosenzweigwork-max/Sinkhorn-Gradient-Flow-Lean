module
public import SinkhornGradientFlow.Scales.LocalScales

/-! # The mean `A(s)` below the first cut: (sc:endpointmax)

Manuscript, lines 13126–13145. Here `a = X_p(s)` with `0 < s < s_1`, and `w` is the optimal partition of `[a, ∞)` into `n` cells. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData
namespace Valid
variable {S : RankData} (hS : S.Valid)
include hS

/-- the cuts of rank `s` below the first cut: `[a, b]` is divided into `n - 1` cells, one residual vanishes, and `F(s)` is the rank of the first
interior cut -/
theorem end_cuts {s : ℝ} (h0 : 0 < s) (h1 : s < S.cut 1) : ∃ (b : ℝ) (x : ℕ → EReal), IsLloyd S.p.meas (S.p.meas.quantile s) b (S.n - 1) x ∧
    residMin S.p.meas (S.n - 1) (S.p.meas.quantile s) b = 0 ∧ S.F s = rankOf S.p.meas (x 1) ∧ x 1 ≤ S.z 2 := by
  have h3 := hS.three_le
  have hc1 := hS.cut_lt_one (show 1 < S.n by omega)
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨h0.le, (h1.trans hc1).le⟩
  obtain ⟨ξ, k1, k2, k3, k4⟩ := hS.exists_chain
  obtain ⟨θ, hθ, j, hj, e1, e2⟩ := hS.exists_param k3 ⟨h0.le, h1.trans hc1⟩
  have g1 : S.g s < 1 := by
    have := hS.coordinate.strictMonoOn hsm (hS.cut_mem (by omega)) h1
    rwa [hS.g_cut (by omega), Nat.cast_one] at this
  have j0 : j = 0 := by
    have : (j : ℝ) < 1 := by linarith [hθ.1]
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  subst j0
  have θ0 : 0 < θ := by
    rcases hθ.1.eq_or_lt with h | h
    · rw [← h, (k2 0 (by omega)).1, ← hS.cut_eq (Nat.zero_le _), hS.cut_zero] at e1; exact absurd e1 h0.ne'
    · exact h
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨θ0.le, hθ.2.le⟩
  obtain ⟨a, b, ea, eb, -, -, e⟩ := k4 θ ⟨θ0, hθ.2⟩
  have eX : S.p.meas.quantile s = a := by rw [e1, ea]; exact hS.hp.quantile_rankOf a
  have hL := k1 θ hθ'
  rw [ea, eb] at hL
  rw [eX]
  refine ⟨b, ξ θ, hL, e, ?_, ?_⟩
  · rw [e1]; exact hS.F_eq hθ' (k3 θ hθ') (by omega)
  · rw [← (k2 1 (by omega)).2.1, ← hS.hp.strictMono_rankOf.le_iff_le]
    exact (k2 1 (by omega)).2.2.monotoneOn hθ' (right_mem_Icc.2 zero_le_one) hθ.2.le

/-- the first cell of the optimal partition of `[a, ∞)` against the one of `[a, b]` -/
theorem end_formula {s : ℝ} (h0 : 0 < s) (h1 : s < S.cut 1) {w : ℕ → EReal} (hw : IsLloyd S.p.meas (S.p.meas.quantile s) ⊤ S.n w) :
    rankMean S.p.meas s (S.F s) =
      max (2 * S.p.meas.quantile s - cellMean S.p.meas ⊥ (S.p.meas.quantile s)) (cellMean S.p.meas (S.p.meas.quantile s) (w 1)) ∧
    w 1 ≤ S.z 2 := by
  have h3 := hS.three_le
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1.trans (hS.cut_lt_one (by omega))⟩
  obtain ⟨b, x, hx, hr, hF, hx2⟩ := hS.end_cuts h0 h1
  set a := S.p.meas.quantile s with ha
  have hp := hS.hp
  have hU := hS.hU
  have hN : 2 ≤ S.n - 1 := by omega
  have es : s = rankOf S.p.meas a := (hp.rankOf_quantile hs.1 hs.2).symm
  have hax : (a : EReal) < x 1 := by have := hx.2.2.1 0 (by omega); rwa [hx.1] at this
  have eM : rankMean S.p.meas s (S.F s) = cellMean S.p.meas a (x 1) := by
    rw [hF]; conv_lhs => rw [es]
    exact hp.rankMean_eq hax
  -- the chain up to its last point
  have hab : (a : EReal) < b := by
    have : ∀ j ≤ S.n - 1, (a : EReal) ≤ x j := by
      intro j
      induction j with
      | zero => intro _; rw [hx.1]
      | succ j ih => intro hj; exact (ih (by omega)).trans (hx.2.2.1 j (by omega)).le
    have k := (this (S.n - 2) (by omega)).trans_lt (hx.2.2.1 (S.n - 2) (by omega))
    rwa [show S.n - 2 + 1 = S.n - 1 by omega, hx.2.1] at k
  -- the last finite cut `b₀` of `w`, and the residual there
  have hwn : w (S.n - 1) = ((w (S.n - 1)).toReal : EReal) := (hw.coe_toReal (by omega) (by omega)).symm
  set b₀ := (w (S.n - 1)).toReal
  have hw' : IsLloyd S.p.meas a b₀ (S.n - 1) w := by
    have := hw; rw [show S.n = S.n - 1 + 1 by omega] at this
    have := this.init; rwa [hwn] at this
  have hab₀ : (a : EReal) < b₀ := by
    have : ∀ j ≤ S.n - 1, (a : EReal) ≤ w j := by
      intro j
      induction j with
      | zero => intro _; rw [hw.1]
      | succ j ih => intro hj; exact (ih (by omega)).trans (hw.2.2.1 j (by omega)).le
    have k := (this (S.n - 2) (by omega)).trans_lt (hw.2.2.1 (S.n - 2) (by omega))
    rwa [show S.n - 2 + 1 = S.n - 1 by omega, hwn] at k
  have r0 : resid2 S.p.meas (S.n - 1) a b₀ = 0 := by
    rw [resid2, hp.optCuts_eq hU hab₀ (by omega) hw' (by omega)]
    have k := hw.2.2.2 (S.n - 2) (by omega)
    rw [show S.n - 2 + 1 = S.n - 1 by omega, show S.n - 2 + 2 = S.n by omega, hw.2.1, hwn, EReal.coe_eq_coe_iff] at k
    rw [show S.n - 1 - 1 = S.n - 2 by omega]; linarith
  have r1 : resid1 S.p.meas (S.n - 1) a b = cellMean S.p.meas ⊥ a + cellMean S.p.meas a (x 1) - 2 * a := by
    rw [resid1, hp.optCuts_eq hU hab (by omega) hx (by omega)]
  have h2 : resid2 S.p.meas (S.n - 1) a b ≤ 0 := by
    have : residMin S.p.meas (S.n - 1) a b ≤ -(resid2 S.p.meas (S.n - 1) a b) := min_le_right _ _
    linarith
  have h1' : 0 ≤ resid1 S.p.meas (S.n - 1) a b := by
    have : residMin S.p.meas (S.n - 1) a b ≤ resid1 S.p.meas (S.n - 1) a b := min_le_left _ _
    linarith
  -- `𝓡₂ ≤ 0` gives `b₀ ≤ b`
  have hbb : b₀ ≤ b := by
    by_contra hlt
    have := hp.resid2_anti hU hN hab (not_le.1 hlt)
    linarith
  have hw1 : w 1 ≤ x 1 := hp.lloyd_mono hU hw' hx le_rfl (EReal.coe_le_coe_iff.2 hbb) 1 (by omega)
  have haw : (a : EReal) < w 1 := by have := hw.2.2.1 0 (by omega); rwa [hw.1] at this
  have hm := hp.cellMean_mono haw hax le_rfl hw1
  refine ⟨?_, hw1.trans hx2⟩
  rw [eM]
  rw [r1] at h1'
  refine le_antisymm ?_ (max_le (by linarith) hm)
  rcases min_choice (resid1 S.p.meas (S.n - 1) a b) (-(resid2 S.p.meas (S.n - 1) a b)) with h | h
  · rw [residMin, h, r1] at hr
    exact le_max_of_le_left (by linarith)
  · rw [residMin, h] at hr
    -- then `b = b₀`
    have hbe : b = b₀ := by
      by_contra hne
      have := hp.resid2_anti hU hN hab₀ (lt_of_le_of_ne hbb (Ne.symm hne))
      linarith
    have : x 1 = w 1 := hp.lloyd_unique hU hx (hbe ▸ hw') 1 (by omega)
    rw [this]; exact le_max_right _ _

/-- both terms of the formula are Lipschitz in `a` with constant two, line 13143 -/
theorem end_lipschitz {s t : ℝ} (h0 : 0 < s) (hst : s ≤ t) (h1 : t < S.cut 1) :
    rankMean S.p.meas t (S.F t) - rankMean S.p.meas s (S.F s) ≤ 2 * (S.p.meas.quantile t - S.p.meas.quantile s) := by
  have h3 := hS.three_le
  have hp := hS.hp
  have hU := hS.hU
  have hc1 := hS.cut_lt_one (show 1 < S.n by omega)
  set a := S.p.meas.quantile s with ha
  set a' := S.p.meas.quantile t with ha'
  have haa : a ≤ a' := hS.quantile_mono ⟨h0, (hst.trans_lt h1).trans hc1⟩ ⟨h0.trans_le hst, h1.trans hc1⟩ hst
  have hw := hp.optCuts_lloyd (N := S.n) (EReal.coe_lt_top a) (by omega)
  have hw' := hp.optCuts_lloyd (N := S.n) (EReal.coe_lt_top a') (by omega)
  set w := optCuts S.p.meas S.n a ⊤
  set w' := optCuts S.p.meas S.n a' ⊤
  rw [(hS.end_formula h0 (hst.trans_lt h1) hw).1, (hS.end_formula (h0.trans_le hst) h1 hw').1]
  have e1 : cellMean S.p.meas ⊥ a ≤ cellMean S.p.meas ⊥ a' :=
    hp.cellMean_mono (EReal.bot_lt_coe _) (EReal.bot_lt_coe _) le_rfl (EReal.coe_le_coe_iff.2 haa)
  have e2 : cellMean S.p.meas a' (w' 1) ≤ cellMean S.p.meas a (w 1) + (a' - a) := by
    have hd : (a : EReal) + ((a' - a : ℝ) : EReal) = a' := by rw [← EReal.coe_add]; congr 1; ring
    have hle := hp.lloyd_le_add hU hw' hw (sub_nonneg.2 haa) (by rw [hd]) (by rw [EReal.top_add_coe]) 1 (by omega)
    have l1 : (a : EReal) < w 1 := by have := hw.2.2.1 0 (by omega); rwa [hw.1] at this
    have l2 : (a' : EReal) < w' 1 := by have := hw'.2.2.1 0 (by omega); rwa [hw'.1] at this
    have l3 : (a : EReal) + ((a' - a : ℝ) : EReal) < w 1 + ((a' - a : ℝ) : EReal) := (coe_add_lt_coe_add_iff _).2 l1
    refine (hp.cellMean_mono l2 l3 (by rw [hd]) hle).trans ?_
    rcases haa.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (hp.cellMean_add_lt hU l1 (sub_pos.2 h)).le
  have m1 := le_max_left (2 * a - cellMean S.p.meas ⊥ a) (cellMean S.p.meas a (w 1))
  have m2 := le_max_right (2 * a - cellMean S.p.meas ⊥ a) (cellMean S.p.meas a (w 1))
  rcases max_choice (2 * a' - cellMean S.p.meas ⊥ a') (cellMean S.p.meas a' (w' 1)) with h | h <;> rw [h] <;> linarith

end Valid
end RankData

/-- **(sc:endpointmax)**, line 13131: for `0 < s < s_1` and `a = X_p(s)`, with `w` the optimal partition of `[a, ∞)` into `n` cells -/
theorem end_mean_formula {S : RankData} (hS : S.Valid) {s : ℝ} (h0 : 0 < s) (h1 : s < S.cut 1) {w : ℕ → EReal}
    (hw : IsOptimalPartition S.p.meas (S.p.meas.quantile s) ⊤ S.n w) :
    S.τ * S.A s = max (2 * S.p.meas.quantile s - cellMean S.p.meas ⊥ (S.p.meas.quantile s)) (cellMean S.p.meas (S.p.meas.quantile s) (w 1)) := by
  have h3 := hS.three_le
  rw [hS.A_eq ⟨h0.le, h1.trans (hS.cut_lt_one (by omega))⟩, mul_div_cancel₀ _ hS.tau_pos.ne']
  exact (hS.end_formula h0 h1 (hS.hp.optimal_isLloyd (EReal.coe_lt_top _) hw)).1

end SGF
