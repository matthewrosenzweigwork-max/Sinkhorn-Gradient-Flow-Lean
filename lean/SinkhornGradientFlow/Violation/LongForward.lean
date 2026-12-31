module
public import SinkhornGradientFlow.Independent.CoarseSamples
public import SinkhornGradientFlow.Independent.CoarseEvents
public import SinkhornGradientFlow.Violation.UpperTail
public import SinkhornGradientFlow.Violation.TargetRank
public import SinkhornGradientFlow.Violation.SharpQuant

/-! # The forward bound for long distances

Manuscript, Appendix B, lines 14844–14913. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem L_last {S : RankData} (hS : S.Valid) {s : ℝ} (h : S.cut (S.n - 1) ≤ s) : S.L s = S.L 1 := by
  have h3 := hS.three_le
  rw [hS.L_eq, hS.L_eq, third, third, hS.pos_high h, hS.pos_high (hS.cut_lt_one (by omega)).le]

/-- lines 14858–14866: a rank to the right of the chain which is not interior is a rank of the last cell -/
theorem last_or_interior {A R₀ α₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) (h₀ : 0 < α₀) : ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧ ∀ᶠ S in big,
    ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ} {uj vj aj bj : ℕ → ℝ}, (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) →
      Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ s, vj k ≤ s → s < 1 → s ∈ Ioo (0 : ℝ) 1 ∧ ss ≤ s ∧ (S.Interior α s ∨ S.cut (S.n - 1) ≤ s) := by
  have A0 : 0 < A := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  obtain ⟨B, hB, H⟩ := chain_scales hA hR hP
  have B0 : 0 < B := by linarith
  refine ⟨min α₀ (1 / (2 * (B ^ 2 + G))), by positivity, min_le_left _ _, ?_⟩
  set α := min α₀ (1 / (2 * (B ^ 2 + G))) with hα
  have α0 : 0 < α := by positivity
  have α1 : α * (2 * (B ^ 2 + G)) ≤ 1 := by
    have := min_le_right α₀ (1 / (2 * (B ^ 2 + G)))
    rwa [← hα, le_div_iff₀ (by positivity)] at this
  filter_upwards [big_cells, H] with S hc H c₀ h m L cs ss Q ν k J uj vj aj bj hQ hch s h1 h2
  obtain ⟨hS, hc⟩ := hc
  have h3 := hS.three_le
  obtain ⟨-, i1, -⟩ := H hQ hch k le_rfl (by omega)
  have m0 := hch.m_pos hS A0
  obtain ⟨-, -, s0, s1⟩ := hch.rank_mem hS (by omega : k ≤ k + 1) (by omega)
  have mid := (hch.mid k (by omega) (by omega)).2
  have hss : ss ≤ s := by
    have : 0 < A⁻¹ * m := by positivity
    linarith
  refine ⟨⟨by linarith, h2⟩, hss, ?_⟩
  by_cases hi : S.Interior α s
  · exact .inl hi
  refine .inr ?_
  rw [Interior, not_le] at hi
  have ms := hS.mu_pos s
  have k1 : S.mu ss ≤ B ^ 2 * ss := by
    have := i1.trans (min_le_left _ _)
    rwa [inv_pow, inv_mul_le_iff₀ (by positivity)] at this
  have k2 := (abs_le.1 (hc.abs_mu_sub hS s ss)).2
  rw [abs_of_nonneg (by linarith)] at k2
  have k3 : S.mu s ≤ (B ^ 2 + G) * s := by nlinarith [sq_nonneg B]
  have k4 : α * S.mu s ≤ s := by
    calc _ ≤ α * ((B ^ 2 + G) * s) := by gcongr
      _ = α * (2 * (B ^ 2 + G)) * s / 2 := by ring
      _ ≤ 1 * s / 2 := by gcongr; linarith
      _ ≤ s := by linarith
  have k5 : 1 - s < α * S.mu s := by
    rcases min_lt_iff.1 hi with h | h
    · linarith
    · exact h
  have k6 := (abs_le.1 (hc.abs_mu_sub hS s 1)).2
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at k6
  have αG : α * G ≤ 1 / 2 := by nlinarith [mul_nonneg α0.le (sq_nonneg B)]
  have m1 := hS.mu_pos 1
  have k7 : 1 - s ≤ G⁻¹ * S.mu 1 := by
    have a1 : α * S.mu s ≤ α * (S.mu 1 + G * (1 - s)) := by gcongr; linarith
    have a2 : α * G * (1 - s) ≤ 1 / 2 * (1 - s) := mul_le_mul_of_nonneg_right αG (by linarith)
    have a3 : 1 - s ≤ 2 * α * S.mu 1 := by linarith
    refine a3.trans ?_
    gcongr
    rw [← one_div, le_div_iff₀ G0]; linarith
  have k8 := (hc.mass (S.n - 1) (by omega) 1 ⟨(hS.cut_lt_one (by omega)).le, by rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n]⟩).1
  rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n] at k8
  linarith

/-- lines 14857–14907: `X_k(s) ≤ λ_k X_G(s) + (1 - λ_k) Y(s) + o(ℓ)` -/
theorem upper_quantile {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ δ > 0, ∃ R : ℝ, 1 ≤ R ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ l s : ℝ, R * w.L ≤ l → w.vj w.k ≤ s → s < 1 →
      |S.P.meas.quantile s - w.cs| ≤ 2 * l → (w.q₀ = w.Γ ∧ w.ν = S.P) ∨ Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s →
        S.L s ≤ δ * l ∧ w.q.meas.quantile s ≤ barX S w.Γ w.h w.k s + δ * l := by
  intro δ hδ
  have A0 : 0 < A := by linarith
  obtain ⟨α₀, hα₀, Hq⟩ := QuantileText.coarse_quant
  obtain ⟨α, hα, hαα, Hi⟩ := last_or_interior hA hR hP hα₀
  obtain ⟨D, hD, Hq⟩ := Hq α hα hαα
  obtain ⟨C₁, hC₁, Hg⟩ := QuantileText.global_upper
  obtain ⟨Ce, hCe, He⟩ := upper_excess
  obtain ⟨Cg, hCg, Hx⟩ := gaussian_excess
  have C₁0 : 0 < C₁ := by linarith
  set δ₁ := δ / (1 + D + 4 * ((Cg + 1) * Ce)) with hδ₁
  have dn : 0 < 1 + D + 4 * ((Cg + 1) * Ce) := by positivity
  have δ0 : 0 < δ₁ := by positivity
  have dd : δ₁ * (1 + D + 4 * ((Cg + 1) * Ce)) = δ := by rw [hδ₁]; field_simp
  have q1 : 0 < δ₁ * D := by positivity
  have q2 : 0 < δ₁ * ((Cg + 1) * Ce) := by positivity
  obtain ⟨R, hR1, Hs⟩ := scale_small hA δ₁ δ0
  refine ⟨R, hR1, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hi, Hq a₀ C₀ R₀ ha hR P₂ (by omega), He, Hs, log_upper_rank hA hC₁ (δ / (4 * C₁)) (by positivity), QuantileText.average_errors a₀ C₀,
    chain_large A0 (eventually_ge_atTop (4 / δ + 1))] with S hS Hi Hq He Hs Hlog Hav hL w hwS hw l s hl h1 h2 hY hx
  subst hwS
  obtain ⟨hs, -, hi⟩ := Hi hw.test hw.chain s h1 h2
  have p1 : 0 < 4 / δ := by positivity
  have L1 := hL hw.chain
  have L0 : 0 < w.L := by linarith
  have hl1 : w.L ≤ l := by nlinarith
  have l0 : 0 < l := by linarith
  have big : 1 ≤ δ / 4 * l := by
    have : 4 / δ ≤ l := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  have k1 := Hs hw.chain s hs l hl hY
  have δl : δ₁ * l ≤ δ * l := by gcongr; linarith
  refine ⟨k1.trans δl, ?_⟩
  rcases hi with hi | hi
  · have k2 := (abs_le.1 (Hq w.Γ w.q₀ w.ν w.h hw.data w.k (fun i hi => hw.test i hi.le) s hi)).2
    change w.q.meas.quantile s - _ ≤ _ at k2
    have : D * w.S.L s ≤ δ * l := by
      calc _ ≤ D * (δ₁ * l) := by gcongr
        _ = δ₁ * D * l := by ring
        _ ≤ _ := by gcongr; linarith
    linarith
  · have hh := hw.data.step
    have k2 := Hg w.q₀ w.ν (hw.data.gmoment hS) w.h ⟨by linarith [hh.1], hh.2⟩ w.k s hs
    change w.q.meas.quantile s ≤ _ at k2
    have k3 := Hlog hw.chain s hs l hl1 hY
    have k4 := He s hi h2
    have k5 := Hx w.S hS w.Γ hw.data.gauss s hs
    rw [L_last hS hi] at k1
    set lam := (1 - w.h) ^ w.k with hlam
    have g0 : 0 ≤ lam := pow_nonneg (by linarith [hh.2]) _
    have g1 : lam ≤ 1 := pow_le_one₀ (by linarith [hh.2]) (by linarith [hh.1])
    have k6 : |upAvg w.q₀.meas.quantile s - upAvg w.Γ.meas.quantile s| + |upAvg w.ν.meas.quantile s - upAvg w.S.P.meas.quantile s| ≤ 1 := by
      rcases hx with ⟨e1, e2⟩ | hx
      · rw [e1, e2, sub_self, sub_self]; norm_num
      · refine (Hav w.Γ w.q₀ w.ν w.h hw.data s hs hx).trans (Real.exp_le_one_iff.2 ?_)
        have := hS.tau_pos
        rw [neg_nonpos]; positivity
    have k7 := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans k6)
    have k8 := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans k6)
    have k9 : C₁ * √(Real.log (C₁ / (1 - s))) ≤ δ / 4 * l := by
      calc _ ≤ C₁ * (δ / (4 * C₁) * l) := by gcongr
        _ = _ := by field_simp
    have j1 : upAvg w.S.P.meas.quantile s - w.S.P.meas.quantile s ≤ Ce * (δ₁ * l) := k4.trans (by gcongr)
    have j2 : upAvg w.Γ.meas.quantile s - w.Γ.meas.quantile s ≤ Cg * (Ce * (δ₁ * l)) := k5.trans (by gcongr)
    have j3 : (Cg + 1) * (Ce * (δ₁ * l)) ≤ δ / 4 * l := by
      calc _ = δ₁ * ((Cg + 1) * Ce) * l := by ring
        _ ≤ _ := by gcongr; linarith
    have pX : 0 < Ce * (δ₁ * l) := by positivity
    have pY : 0 < Cg * (Ce * (δ₁ * l)) := by positivity
    have r1 : lam * upAvg w.q₀.meas.quantile s ≤ lam * w.Γ.meas.quantile s + lam * (δ / 4 * l + 1) := by rw [← mul_add]; gcongr; linarith
    have r2 : (1 - lam) * upAvg w.ν.meas.quantile s ≤ (1 - lam) * w.S.P.meas.quantile s + (1 - lam) * (δ / 4 * l + 1) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [barX, ← hlam]
    linarith

/-- **l. 14844–14913**: the forward bound for long distances: if `ℓ ≥ R L` and `Y(s) - c_* ≤ ℓ + C₂`, then `X_k(s) - x_k ≤ (1+δ) ℓ`. For the samples the rank must
not be extreme -/
theorem long_forward {A c₀ c C R₀ C₂ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) (hC₂ : 0 < C₂) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ δ > 0, ∃ R : ℝ, 1 ≤ R ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ l s : ℝ, R * w.L ≤ l → w.vj w.k ≤ s → s < 1 →
      S.P.meas.quantile s - w.cs ≤ l + C₂ → (w.q₀ = w.Γ ∧ w.ν = S.P) ∨ Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s →
        S.L s ≤ δ * l ∧ w.q.meas.quantile s - w.xk ≤ (1 + δ) * l := by
  intro δ hδ
  have A0 : 0 < A := by linarith
  obtain ⟨Cc, hCc, Hc⟩ := centre_near hA hR hP
  obtain ⟨Cp, hCp, Hp⟩ := x_position hA hc₀ hR hP
  obtain ⟨Cg, hCg, Hg⟩ := gaussian_increment_le
  obtain ⟨R, hR1, Hu⟩ := upper_quantile (c₀ := c₀) (c := c) (C := C) hA hR hP (δ / 4) (by positivity)
  refine ⟨R + 1 + Cc, by linarith, fun a₀ C₀ ha => ?_⟩
  set X := 4 / δ * (C₂ + Cp + 1) + 4 / δ * (3 * Cg) + C₂ + 1 with hX
  filter_upwards [big_valid, Hc, Hp a₀ C₀ ha, Hu a₀ C₀ ha, last_or_interior hA hR hP one_pos |>.choose_spec.2.2, chain_large A0 (eventually_ge_atTop X)] with
    S hS Hc Hp Hu Hi hL w hwS hw l s hl h1 h2 hY hx
  subst hwS
  have big := hL hw.chain
  have q1 : 0 < 4 / δ * (C₂ + Cp + 1) := by positivity
  have q2 : 0 < 4 / δ * (3 * Cg) := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have Li : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have hl1 : R * w.L ≤ l := by nlinarith
  have hl2 : w.L ≤ l := by nlinarith
  have hl3 : Cc * w.L ≤ l := by nlinarith
  have l0 : 0 < l := by linarith
  obtain ⟨hs, hss, -⟩ := Hi hw.test hw.chain s h1 h2
  have ms := (hw.chain.rank_mem hS (by omega : w.k ≤ w.k + 1) (by omega)).2.2
  have c1 := abs_le.1 (Hc hw.test hw.chain w.k le_rfl (by omega))
  have c2 := position_mono w.S.P ms hs hss
  have hY2 : |w.S.P.meas.quantile s - w.cs| ≤ 2 * l := by rw [abs_le]; constructor <;> linarith [c1.1]
  obtain ⟨k1, k2⟩ := Hu w rfl hw l s hl1 h1 h2 hY2 hx
  refine ⟨k1.trans (by gcongr; linarith), ?_⟩
  have k3 := (abs_le.1 (Hp w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.enough hw.test hw.chain)).1
  change _ ≤ w.xk - _ - _ at k3
  have k4 := Hg w.S hS w.Γ hw.data.gauss w.ss ms s hs hss
  have hh := hw.data.step
  rw [barX] at k2
  set lam := (1 - w.h) ^ w.k with hlam
  have g0 : 0 ≤ lam := pow_nonneg (by linarith [hh.2]) _
  have g1 : lam ≤ 1 := pow_le_one₀ (by linarith [hh.2]) (by linarith [hh.1])
  have g2 : lam ≤ w.L⁻¹ := by
    calc lam ≤ (1 / 2) ^ w.k := pow_le_pow_left₀ (by linarith [hh.2]) (by linarith [hh.1]) _
      _ ≤ (1 / 2) ^ w.J := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw.enough
      _ ≤ w.L ^ (-10 : ℤ) := hw.chain.steps.1
      _ ≤ w.L ^ (-1 : ℤ) := zpow_le_zpow_right₀ L1 (by norm_num)
      _ = _ := zpow_neg_one _
  have k5 : lam * (w.Γ.meas.quantile s - w.Γ.meas.quantile w.ss) ≤ δ / 4 * l := by
    calc _ ≤ lam * (Cg * (3 * l)) := mul_le_mul_of_nonneg_left (k4.trans (mul_le_mul_of_nonneg_left (by linarith [c1.1]) hCg.le)) g0
      _ ≤ w.L⁻¹ * (Cg * (3 * l)) := by gcongr
      _ ≤ _ := by
        rw [inv_mul_le_iff₀ L0]
        have : 4 / δ * (3 * Cg) ≤ w.L := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at this
        calc Cg * (3 * l) = 4 * (3 * Cg) * l / 4 := by ring
          _ ≤ w.L * δ * l / 4 := by gcongr
          _ = _ := by ring
  have k6 : (1 - lam) * (w.S.P.meas.quantile s - w.cs) ≤ l + C₂ := by
    calc _ ≤ (1 - lam) * (l + C₂) := mul_le_mul_of_nonneg_left hY (by linarith)
      _ ≤ 1 * (l + C₂) := by gcongr; linarith
      _ = _ := one_mul _
  have k7 : Cp * w.L⁻¹ ≤ Cp := mul_le_of_le_one_right hCp.le Li
  have k8 : C₂ + Cp ≤ δ / 4 * l := by
    have : 4 / δ * (C₂ + Cp + 1) ≤ l := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at this; linarith
  linarith

end RankData
end SGF
