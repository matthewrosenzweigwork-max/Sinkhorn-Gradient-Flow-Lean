module
public import SinkhornGradientFlow.Violation.Wedge

/-! # The two kinds of violation are impossible

Manuscript, Appendix B, lines 15039–15051 and 15148–15177. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the branch is strictly increasing -/
theorem Cfg.Ok.strictMono {w : Cfg} (hS : w.S.Valid) {A c₀ c C R₀ a₀ C₀ : ℝ} {P₂ : ℕ} (hc : 0 < c) (L0 : 0 < w.L) (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀) :
    StrictMonoOn w.T (Icc (w.x - w.L⁻¹) (w.x + w.L⁻¹)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_mapT w.q (hw.data.gmoment hS) w.h).continuousOn fun z hz => ?_
  have hz := interior_subset hz
  exact lt_of_lt_of_le (by positivity) (hw.centre.slope z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)).1

/-- the branch expands by the factor `c L²` -/
theorem Cfg.Ok.expand {w : Cfg} (hS : w.S.Valid) {A c₀ c C R₀ a₀ C₀ : ℝ} {P₂ : ℕ} (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀) {y z : ℝ}
    (hy : w.x - w.L⁻¹ ≤ y) (hyz : y ≤ z) (hz : z ≤ w.x + w.L⁻¹) : c * w.L ^ 2 * (z - y) ≤ w.T z - w.T y := by
  have gm := hw.data.gmoment hS
  refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (w.x - w.L⁻¹) (w.x + w.L⁻¹)) (continuous_mapT w.q gm w.h).continuousOn
    (fun t _ => (hasDerivAt_mapT w.q gm w.h t).differentiableAt.differentiableWithinAt) (fun t ht => ?_) y ⟨hy, hyz.trans hz⟩ z ⟨hy.trans hyz, hz⟩ hyz
  have ht := interior_subset ht
  exact (hw.centre.slope t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1

/-- `I_k` lies inside the branch -/
theorem Cfg.Ok.inside {w : Cfg} {A c₀ c C R₀ a₀ C₀ : ℝ} {P₂ : ℕ} (L0 : 0 < w.L) (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀) :
    w.x - w.L⁻¹ < w.aj w.k ∧ w.aj w.k ≤ w.bj w.k ∧ w.bj w.k < w.x + w.L⁻¹ := by
  have h := hw.centre.half
  have e : (2 * w.L)⁻¹ < w.L⁻¹ := inv_strictAnti₀ L0 (by linarith)
  exact ⟨by linarith [h.1], h.2.1, by linarith [h.2.2]⟩

/-- **l. 15039–15051**: the inverse `J⁺ = [a_k, b⁺]` of `[inf I, A₀]` on the increasing branch, and the ranks of `[inf I, A₀]` for the output -/
theorem long_inverse {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 0 < bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      w.Terminal bₑ κ₀ H₁ → ∃ b' : ℝ, w.bj w.k ≤ b' ∧ b' < w.x + w.L⁻¹ ∧ StrictMonoOn w.T (Icc (w.x - w.L⁻¹) (w.x + w.L⁻¹)) ∧
        w.T '' Icc (w.aj w.k) b' = Icc (w.aj (w.k + 1)) (w.top bₑ κ₀) ∧ b' - w.aj w.k ≤ 1 / S.L 1 ∧
        (orbit w.ν w.q₀ w.h (w.k + 1)).meas.real (Iio (w.aj (w.k + 1))) ≤ S.cut (S.n - 1) ∧
        1 - (1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ)) ≤ (orbit w.ν w.q₀ w.h (w.k + 1)).meas.real (Iic (w.top bₑ κ₀)) := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ₁, c₂, hκ₁, hc₂, H⟩ := wedge hA hc₀ hc hC
  refine ⟨min κ₁ (c / 4), by positivity, fun κ₀ hκ hκ' bₑ hb hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha => ?_⟩
  have κc : κ₀ ≤ c / 4 := hκ'.trans (min_le_right _ _)
  obtain ⟨D, hD, Hd⟩ := terminal_centre (c := c) (C := C) hA hc₀ hR (by omega : 43300 < P₂)
  filter_upwards [big_valid, H κ₀ hκ (hκ'.trans (min_le_left _ _)) bₑ hb hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha, Hd a₀ C₀ ha,
    chain_large A0 (eventually_ge_atTop (1 + D / (bₑ * κ₀) + 2 * D / c))] with S hS H Hd hL w hwS hw hT
  subst hwS
  have big := hL hw.chain
  have p1 : 0 < D / (bₑ * κ₀) := by positivity
  have p2 : 0 < 2 * D / c := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have Li : 0 < w.L⁻¹ := inv_pos.2 L0
  have Li1 : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have h3 := hS.three_le
  obtain ⟨-, d1, d2⟩ := Hd w rfl hw hT.rank.1
  obtain ⟨e1, e2, e3⟩ := terminal_scales_eq hS hT
  obtain ⟨g1, -⟩ := H w rfl hw hT
  have ht : w.top bₑ κ₀ < w.T (w.x + w.L⁻¹) := by have : 0 < c₂ * w.L := by positivity
                                                  linarith
  have mono := hw.strictMono hS hc L0
  obtain ⟨i1, i2, i3⟩ := hw.inside L0
  obtain ⟨t1, t2⟩ := hw.centre.image
  change w.T (w.aj w.k) = _ at t1
  change w.T (w.bj w.k) = _ at t2
  have cont : Continuous w.T := continuous_mapT w.q (hw.data.gmoment hS) w.h
  have DL : D * w.L⁻¹ ≤ D := mul_le_of_le_one_right hD.le Li1
  have k1 : w.bj (w.k + 1) ≤ w.top bₑ κ₀ := by
    have : D / (bₑ * κ₀) ≤ w.L := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [e3]
    linarith [(abs_le.1 d2).2]
  obtain ⟨b', hb', eb⟩ := intermediate_value_Icc i3.le cont.continuousOn ⟨by rw [t2]; exact k1, ht.le⟩
  have hb'' : b' < w.x + w.L⁻¹ := lt_of_le_of_ne hb'.2 fun h => by rw [h] at eb; linarith
  have sub : Icc (w.aj w.k) b' ⊆ Icc (w.x - w.L⁻¹) (w.x + w.L⁻¹) := Icc_subset_Icc i1.le hb''.le
  have hle : w.aj w.k ≤ b' := i2.trans hb'.1
  have m2 := (mono.mono sub).monotoneOn
  refine ⟨b', hb'.1, hb'', mono, Subset.antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨by rw [← t1]; exact m2 (left_mem_Icc.2 hle) hz hz.1, by rw [← eb]; exact m2 hz (right_mem_Icc.2 hle) hz.2⟩
  · rw [← t1, ← eb]; exact intermediate_value_Icc hle cont.continuousOn
  · rw [← e1]
    have k2 := hw.expand hS i1.le hle hb''.le
    rw [eb, t1, e3] at k2
    have k3 : bₑ * κ₀ * w.L ≤ c / 2 * w.L := by
      have : bₑ * κ₀ ≤ 2 * (c / 4) := by gcongr
      gcongr; linarith
    have k4 : D * w.L⁻¹ ≤ c / 2 * w.L := by
      have : 2 * D / c ≤ w.L := by linarith
      rw [div_le_iff₀ hc] at this; linarith
    have k5 : c * w.L ^ 2 * (b' - w.aj w.k) ≤ c * w.L := by linarith [(abs_le.1 d1).1]
    rw [le_div_iff₀ L0]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < c * w.L)
    calc _ = c * w.L ^ 2 * (b' - w.aj w.k) := by ring
      _ ≤ _ := by rw [mul_one]; exact k5
  · rw [← hT.rank.1]; exact (hw.chain.ranks (w.k + 1) le_rfl (by omega)).1
  · have s1 := hS.cut_lt_one (show w.S.n - 1 < w.S.n by omega)
    have s0 := hS.cut_pos (show 0 < w.S.n - 1 by omega) (by omega)
    have q1 : w.S.L 1 ^ (-(H₁ : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by rw [← e1]; exact L1) (by omega)
    have q0 : 0 < w.S.L 1 ^ (-(H₁ : ℤ)) := zpow_pos (hS.L_pos 1) _
    have q2 : 0 < (1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ)) := mul_pos (by linarith) q0
    have q3 : (1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ)) ≤ 1 - w.S.cut (w.S.n - 1) := mul_le_of_le_one_right (by linarith) q1
    have k := (Measure.quantile_le_iff _ (by linarith) (by linarith)).1 hT.high
    rwa [cdf_eq_real] at k

/-- **l. 15148–15162**: an ordinary violation is impossible if no position returns to `I` from outside the branch -/
theorem ordinary_excluded {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ u v : ℝ, w.uj (w.k + 1) = u → w.vj (w.k + 1) = v →
      w.m = S.mu u → w.L = S.L u → 0 ≤ u → u < S.cut (S.n - 1) →
      S.mu u * S.L u ^ (-(P₂ : ℤ)) * (w.bj (w.k + 1) - w.aj (w.k + 1)) < v - S.F u →
      ¬ ((∀ y ≤ w.x - w.L⁻¹, w.T y < w.aj (w.k + 1)) ∧ ∀ y, w.x + w.L⁻¹ ≤ y → w.bj (w.k + 1) < w.T y) := by
  intro a₀ C₀ ha
  have A0 : 0 < A := by linarith
  filter_upwards [big_valid, chain_large A0 (eventually_ge_atTop (1 + c⁻¹ + 2 / R₀))] with S hS hL w hwS hw u v hu hv hm hLu u0 ucut hviol hno
  subst hwS
  obtain ⟨hl, hr⟩ := hno
  have big := hL hw.chain
  have p1 : 0 < c⁻¹ := by positivity
  have p2 : 0 < 2 / R₀ := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have h3 := hS.three_le
  obtain ⟨i1, i2, i3⟩ := hw.inside L0
  obtain ⟨t1, t2⟩ := hw.centre.image
  obtain ⟨r1, r2, -⟩ := inverse_ranks w.q w.ν (hw.data.gmoment hS) i1 i2 i3 (hw.strictMono hS hc L0) t1 t2 hl hr
  obtain ⟨o1, o2⟩ := hw.chain.ranks (w.k + 1) le_rfl (by omega)
  rw [hu] at o1
  rw [hv] at o2
  change (out w.q w.ν w.h).real _ ≤ _ at o1
  change _ ≤ (out w.q w.ν w.h).real _ at o2
  have c1 : (out w.q w.ν w.h).real (Ioi (w.bj (w.k + 1))) = 1 - (out w.q w.ν w.h).real (Iic (w.bj (w.k + 1))) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have c2 : w.q.meas.real (Ioi (w.bj w.k)) = 1 - w.q.meas.real (Iic (w.bj w.k)) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have F1 := hS.lt_F (s := u) ⟨u0, ucut.trans (hS.cut_lt_one (by omega))⟩
  have p : 0 < w.S.mu u * w.S.L u ^ (-(P₂ : ℤ)) := mul_pos (hS.mu_pos u) (zpow_pos (hS.L_pos u) _)
  have w0 : 0 ≤ w.bj (w.k + 1) - w.aj (w.k + 1) := by linarith [hw.chain.le (w.k + 1) le_rfl (by omega)]
  have pw := mul_nonneg p.le w0
  have wid : w.bj w.k - w.aj w.k ≤ w.bj (w.k + 1) - w.aj (w.k + 1) := by
    have k := hw.expand hS i1.le i2 i3.le
    change _ ≤ mapT w.q w.ν w.h _ - mapT w.q w.ν w.h _ at k
    rw [t1, t2] at k
    have : 1 ≤ c * w.L ^ 2 := by
      calc 1 = c * c⁻¹ := by field_simp
        _ ≤ c * w.L := by gcongr; linarith
        _ ≤ _ := by gcongr; exact le_self_pow₀ L1 two_ne_zero
    exact (le_mul_of_one_le_left (by linarith) this).trans k
  have small : w.bj w.k - w.aj w.k ≤ R₀ * w.S.L u := by
    rw [← hLu]
    have a1 : 2 / R₀ ≤ w.L := by linarith
    rw [div_le_iff₀ hR] at a1
    have := inv_le_one_of_one_le₀ L1
    linarith
  have k := ((hw.test w.k le_rfl) (w.aj w.k) (w.bj w.k) u v (r1.trans_le o1) (by linarith) (by change v ≤ w.q.meas.real _; linarith) i2).1 small
  have : w.S.mu u * w.S.L u ^ (-(P₂ : ℤ)) * (w.bj w.k - w.aj w.k) ≤ w.S.mu u * w.S.L u ^ (-(P₂ : ℤ)) * (w.bj (w.k + 1) - w.aj (w.k + 1)) := by gcongr
  linarith

/-- **l. 15164–15177**: a terminal violation at time `k + 1` gives both inequalities of (sc:terminal-ranks) at time `k` -/
theorem terminal_excluded {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 1 ≤ bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      w.Terminal bₑ κ₀ H₁ → (∀ y ≤ w.x - w.L⁻¹, w.T y < w.aj (w.k + 1)) → (∀ y, w.x + w.L⁻¹ ≤ y → w.top bₑ κ₀ < w.T y) →
        ¬ S.TerminalRanks bₑ κ₀ H₁ w.q.meas := by
  have A0 : 0 < A := by linarith
  obtain ⟨κ₁, hκ₁, H⟩ := long_inverse hA hc₀ hc hC
  refine ⟨κ₁, hκ₁, fun κ₀ hκ hκ' bₑ hb hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha => ?_⟩
  have b0 : 0 < bₑ := by linarith
  obtain ⟨D, hD, Hd⟩ := terminal_centre (c := c) (C := C) hA hc₀ hR (by omega : 43300 < P₂)
  filter_upwards [big_valid, H κ₀ hκ hκ' bₑ b0 hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha, Hd a₀ C₀ ha,
    chain_large A0 (eventually_ge_atTop (1 + (D + 1) / (bₑ * κ₀) + 5))] with S hS H Hd hL w hwS hw hT hl hr
  subst hwS
  have big := hL hw.chain
  have p1 : 0 < (D + 1) / (bₑ * κ₀) := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have Li1 : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have h3 := hS.three_le
  obtain ⟨b', b1, b2, mono, im, len, r1, r2⟩ := H w rfl hw hT
  obtain ⟨d0, -, -⟩ := Hd w rfl hw hT.rank.1
  obtain ⟨e1, -, e3⟩ := terminal_scales_eq hS hT
  obtain ⟨i1, i2, i3⟩ := hw.inside L0
  have hle := i2.trans b1
  obtain ⟨t1, -⟩ := hw.centre.image
  have t2 : w.T b' = w.top bₑ κ₀ := by
    have m2 := (mono.mono (Icc_subset_Icc i1.le b2.le)).monotoneOn
    have a1 : w.T b' ∈ Icc (w.aj (w.k + 1)) (w.top bₑ κ₀) := im ▸ mem_image_of_mem _ (right_mem_Icc.2 hle)
    have a2 : w.top bₑ κ₀ ∈ w.T '' Icc (w.aj w.k) b' := im ▸ right_mem_Icc.2 (a1.1.trans a1.2)
    obtain ⟨z, hz, ez⟩ := a2
    exact le_antisymm a1.2 (by rw [← ez]; exact m2 hz (right_mem_Icc.2 hle) hz.2)
  obtain ⟨q1, q2, -⟩ := inverse_ranks w.q w.ν (hw.data.gmoment hS) i1 hle b2 mono t1 t2 hl hr
  change (out w.q w.ν w.h).real _ ≤ _ at r1
  change _ ≤ (out w.q w.ν w.h).real _ at r2
  have c1 : (out w.q w.ν w.h).real (Ioi (w.top bₑ κ₀)) = 1 - (out w.q w.ν w.h).real (Iic (w.top bₑ κ₀)) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have c2 : w.q.meas.real (Ioi b') = 1 - w.q.meas.real (Iic b') := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have s1 := hS.cut_lt_one (show w.S.n - 1 < w.S.n by omega)
  have s0 := hS.cut_pos (show 0 < w.S.n - 1 by omega) (by omega)
  have z1 : w.S.L 1 ^ (-(H₁ : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by rw [← e1]; exact L1) (by omega)
  have z0 : 0 < w.S.L 1 ^ (-(H₁ : ℤ)) := zpow_pos (hS.L_pos 1) _
  set η := (1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ)) with hη
  have η0 : 0 < η := mul_pos (by linarith) z0
  have η1 : η ≤ 1 - w.S.cut (w.S.n - 1) := mul_le_of_le_one_right (by linarith) z1
  have rk : 1 - η ≤ w.q.meas.real (Iic b') := by linarith
  refine fun htr => htr.1 ⟨?_, ?_⟩
  · obtain ⟨ω, -, w1, hd⟩ := ediam_quantile_le (q := w.q.meas) (q1.trans_le r1) (by linarith : 1 - 4 * η ≤ _) hle
    rw [hd]
    refine ENNReal.ofReal_le_ofReal (w1.trans (len.trans ?_))
    gcongr
    exact hS.L_pos 1 |>.le
  · refine ((isRank_Iic b').quantile_le rk (by linarith) (by linarith)).trans ?_
    have hx := x_mem A0 (hw.chain.m_pos hS A0) hw.chain w.k (by omega) (by omega)
    change w.xk ∈ _ at hx
    have DL : D * w.L⁻¹ ≤ D := mul_le_of_le_one_right hD.le Li1
    have k1 : (D + 1) / (bₑ * κ₀) ≤ w.L := by linarith
    rw [div_le_iff₀ (by positivity)] at k1
    rw [← e1, one_div] at len
    change b' ≤ w.top bₑ κ₀
    rw [e3]
    linarith [(abs_le.1 d0).2, hx.1]

end RankData
end SGF
