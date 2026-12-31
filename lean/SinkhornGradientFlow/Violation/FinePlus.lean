module
public import SinkhornGradientFlow.Violation.Distance
public import SinkhornGradientFlow.Violation.SharpQuant
public import SinkhornGradientFlow.Admissible.Wide

/-! # The logarithmic correction to the distance: first bounds

Manuscript, Appendix B, lines 14922–14944, (sc:twol), (sc:fineplus). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 14924–14926: density and scale at a target position within `O(L)` of the centre -/
theorem near_stats {A R : ℝ} (hA : 1 ≤ A) (hR : 0 < R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ {c₀ h m L cs ss : ℝ} {Q : ℕ → PTwo ℝ} {ν : PTwo ℝ} {k J : ℕ}
    {uj vj aj bj : ℕ → ℝ}, Chain S A c₀ Q ν h k J m L cs ss uj vj aj bj → ∀ t : ℝ, |t - cs| ≤ R * L →
      C⁻¹ * (m / L) ≤ S.rdens t ∧ S.rdens t ≤ C * (m / L) ∧ C⁻¹ * m ≤ S.mu (S.P.meas.real (Iic t)) ∧ S.mu (S.P.meas.real (Iic t)) ≤ C * m := by
  have A0 : 0 < A := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  obtain ⟨B, hB, He⟩ := chain_ends hA
  obtain ⟨C, hC, Ht⟩ := target_stats hB.le
  set E := C * (1 + R * A + R ^ 2 * (A * G) ^ 2) with hE
  have E0 : 0 < E := by positivity
  have F1 : 1 ≤ Real.exp E := Real.one_le_exp E0.le
  refine ⟨A ^ 2 * Real.exp E, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) F1, ?_⟩
  filter_upwards [big_cells, He, Ht, chain_large A0 (eventually_ge_atTop 1)] with S hc He Ht hL c₀ h m L cs ss Q ν k J uj vj aj bj hch t ht
  obtain ⟨hS, hc⟩ := hc
  have L1 := hL hch
  have L0 : 0 < L := by linarith
  have m0 := hch.m_pos hS A0
  have t0 := hS.tau_pos
  set s₀ := uj k with hs₀
  obtain ⟨m1, m2, L2, L3⟩ := hch.scales k (by omega) (by omega) _ (.inl rfl)
  rw [← hs₀] at m1 m2 L2 L3
  obtain ⟨-, e1⟩ := He hch k (by omega) (by omega)
  have mem := (hch.rank_mem hS (by omega : k ≤ k + 1) (by omega)).1
  have L4 := hS.L_pos s₀
  have m4 := hS.mu_pos s₀
  have e2 : |S.τ * cs - S.pos s₀| ≤ B * S.len s₀ := by
    rw [hS.Y_clip] at e1
    have : S.τ * cs - S.pos s₀ = S.τ * (cs - S.pos s₀ / S.τ) := by field_simp
    rw [this, abs_mul, abs_of_pos t0, hS.len_eq]
    calc _ ≤ S.τ * (B * S.L s₀) := by gcongr
      _ = _ := by ring
  have k2 := (Ht s₀ mem cs e2 t).2
  have T0 := abs_nonneg (t - cs)
  have k3 : C * (1 + |t - cs| / S.L s₀ + S.τ ^ 2 * (t - cs) ^ 2) ≤ E := by
    have a0 : L ≤ A * S.L s₀ := by rwa [inv_mul_le_iff₀ A0] at L2
    have a1 : |t - cs| / S.L s₀ ≤ R * A := by
      rw [div_le_iff₀ L4]
      calc _ ≤ R * (A * S.L s₀) := ht.trans (by gcongr)
        _ = _ := by ring
    have a2 : S.τ * L ≤ A * G := by
      have := hc.L_le hS s₀
      calc _ ≤ S.τ * (A * (G * S.τ⁻¹)) := by gcongr; exact a0.trans (by gcongr)
        _ = _ := by field_simp
    have a3 : S.τ ^ 2 * (t - cs) ^ 2 ≤ R ^ 2 * (A * G) ^ 2 := by
      calc _ = S.τ ^ 2 * |t - cs| ^ 2 := by rw [sq_abs]
        _ ≤ S.τ ^ 2 * (R * L) ^ 2 := by gcongr
        _ = R ^ 2 * (S.τ * L) ^ 2 := by ring
        _ ≤ _ := by gcongr
    rw [hE]; gcongr
  have pp := rdens_pos hS t
  have pr := hS.mu_pos (S.P.meas.real (Iic t))
  have j1 := abs_le.1 (((le_add_of_nonneg_right (abs_nonneg _)).trans k2).trans k3)
  have j2 := abs_le.1 (((le_add_of_nonneg_left (abs_nonneg _)).trans k2).trans k3)
  have r0 : 0 < S.mu s₀ / S.L s₀ := div_pos m4 L4
  have A2 : 0 < A ^ 2 := by positivity
  change _ ≤ Real.log (S.rdens t / _) ∧ Real.log (S.rdens t / _) ≤ _ at j1
  have r1 : S.mu s₀ / S.L s₀ ≤ A ^ 2 * (m / L) := by
    calc _ ≤ A * m / (A⁻¹ * L) := by gcongr
      _ = _ := by field_simp
  have r2 : m / L ≤ A ^ 2 * (S.mu s₀ / S.L s₀) := by
    calc _ = A ^ 2 * (A⁻¹ * m / (A * L)) := by field_simp
      _ ≤ _ := by gcongr
  have r3 : m ≤ A ^ 2 * S.mu s₀ := by
    rw [inv_mul_le_iff₀ A0] at m1
    exact m1.trans (by gcongr; exact le_self_pow₀ hA two_ne_zero)
  have r4 : S.mu s₀ ≤ A ^ 2 * m := m2.trans (by gcongr; exact le_self_pow₀ hA two_ne_zero)
  have key {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (h1 : -E ≤ Real.log (x / a)) (h2 : Real.log (x / a) ≤ E) (h3 : a ≤ A ^ 2 * b) (h4 : b ≤ A ^ 2 * a) :
      (A ^ 2 * Real.exp E)⁻¹ * b ≤ x ∧ x ≤ A ^ 2 * Real.exp E * b := by
    have p : 0 < x / a := div_pos hx ha
    have g1 := (Real.le_log_iff_exp_le p).1 h1
    have g2 := (Real.log_le_iff_le_exp p).1 h2
    rw [le_div_iff₀ ha, Real.exp_neg] at g1
    rw [div_le_iff₀ ha] at g2
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      have : a ≤ Real.exp E * x := by rwa [inv_mul_le_iff₀ (Real.exp_pos _)] at g1
      calc b ≤ A ^ 2 * (Real.exp E * x) := h4.trans (by gcongr)
        _ = _ := by ring
    · calc x ≤ Real.exp E * (A ^ 2 * b) := g2.trans (by gcongr)
        _ = _ := by ring
  obtain ⟨z1, z2⟩ := key pp r0 j1.1 j1.2 r1 r2
  obtain ⟨z3, z4⟩ := key pr m4 j2.1 j2.2 r4 r3
  exact ⟨z1, z2, z3, z4⟩

/-- (sc:wideb) at `x_k` -/
theorem wide_factor {A c₀ c C R₀ R : ℝ} (hA : 1 ≤ A) (hR₀ : 0 < R₀) (hR : 0 < R) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ D : ℝ, 0 < D ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big,
    ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ z, |z - w.xk| ≤ R * w.L → factorSum w.q z ≤ D * √w.m := by
  have A0 : 0 < A := by linarith
  obtain ⟨B, hB, H⟩ := chain_scales hA hR₀ hP
  have B0 : 0 < B := by linarith
  obtain ⟨D, hD, Hw⟩ := wide hR₀ (by omega : 2 ≤ P₂) (by positivity : 0 ≤ R * B)
  refine ⟨D * √B, by positivity, fun a₀ C₀ => ?_⟩
  filter_upwards [big_valid, H, Hw] with S hS H Hw w hwS hw z hz
  subst hwS
  have m0 := hw.chain.m_pos hS A0
  obtain ⟨p, uv⟩ := hw.chain.pos hS (by omega : w.k ≤ w.k + 1) (by omega)
  have mid := hw.chain.mid w.k (by omega) (by omega)
  obtain ⟨-, -, ms⟩ := hw.chain.rank_mem hS (by omega : w.k ≤ w.k + 1) (by omega)
  obtain ⟨H1, -, -⟩ := H hw.test hw.chain w.k le_rfl (by omega)
  obtain ⟨-, -, k2, k3, -⟩ := H1 w.ss ⟨by linarith, by linarith⟩
  have k4 := (Hw w.q (hw.test w.k le_rfl) w.xk z w.ss (isRank_quantile ms) (hz.trans (by
    rw [mul_assoc]; gcongr; rwa [inv_mul_le_iff₀ B0] at k3))).2.1
  refine k4.trans ?_
  rw [mul_assoc, ← Real.sqrt_mul B0.le]
  gcongr

/-- **l. 14922–14928, (sc:twol)** -/
theorem two_ell {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L → let s := w.r y + w.dens (w.t y) / l
        w.q.meas.quantile s - w.xk ≤ 2 * l + C₂ / l ∧ y - w.xk ≤ 3 * l ∧ C₂⁻¹ * (w.m / w.L) ≤ w.dens (w.t y) ∧ w.dens (w.t y) ≤ C₂ * (w.m / w.L) ∧
        C₂⁻¹ * w.m ≤ S.mu (w.r y) ∧ S.mu (w.r y) ≤ C₂ * w.m := by
  have A0 : 0 < A := by linarith
  have R0 : 0 < R := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  obtain ⟨Ct, hCt, Ht⟩ := target_rank hA hc₀ hc hC hR₀ h₁ hC₁ one_pos le_rfl hP
  obtain ⟨D, hD, Hn⟩ := near_stats hA (by positivity : 0 < R + C₁)
  have D0 : 0 < D := by linarith
  obtain ⟨Cs, hCs, Hs⟩ := sharp_quant (R := R + C₁ + Ct) hA hc₀ (by linarith) hR₀ hP
  obtain ⟨cp, _, Hb⟩ := branch_moment (c := c) (C := C) hA hc₀ hR₀ hP
  set C₂ := 2 * D + (2 * C₁ * R + 2 * Ct + Cs * R) with hC₂
  have C20 : 0 < C₂ := by positivity
  have pX : 0 < 2 * C₁ * R + 2 * Ct + Cs * R := by positivity
  refine ⟨C₂, by linarith, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_cells, Ht 1 one_pos a₀ C₀ ha, Hn, Hs a₀ C₀ ha, Hb a₀ C₀ ha, far_large A0 h₁ (eventually_ge_atTop (1 + C₂)),
    chain_large A0 (eventually_ge_atTop (1 + 2 * D * G * Ct * D))] with S hcell Ht Hn Hs Hb Hl hL w hwS hw y l hlong hlR
  subst hwS
  obtain ⟨hS, hcell⟩ := hcell
  obtain ⟨x1, x2, m0, L1, -⟩ := Hb w rfl hw y hlong.right
  obtain ⟨r1, r0, s1, k1, k2, -, -⟩ := Ht w rfl hw y l hlong
  have big := Hl hw.chain l hlong.large
  have bigL := hL hw.chain
  have L0 : 0 < w.L := by linarith
  have l1 : 1 ≤ l := by linarith
  have l0 : 0 < l := by linarith
  have Li : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have Lr : w.L⁻¹ ≤ R / l := by
    rw [le_div_iff₀ l0, inv_mul_le_iff₀ L0]; linarith
  have tg := abs_le.1 hlong.target
  have c1 : C₁ * w.L⁻¹ ≤ C₁ := mul_le_of_le_one_right hC₁.le Li
  have cL : C₁ ≤ C₁ * w.L := le_mul_of_one_le_right hC₁.le L1
  have htc : |w.t y - w.cs| ≤ (R + C₁) * w.L := by rw [abs_le]; constructor <;> linarith [tg.1, tg.2]
  obtain ⟨d1, d2, d3, d4⟩ := Hn hw.chain (w.t y) htc
  change _ ≤ w.dens (w.t y) at d1
  change w.dens (w.t y) ≤ _ at d2
  change _ ≤ w.S.mu (w.Phi (w.t y)) at d3
  change w.S.mu (w.Phi (w.t y)) ≤ _ at d4
  have dp : 0 < w.dens (w.t y) := rdens_pos hS _
  set s := w.r y + w.dens (w.t y) / l with hs
  have p0 : 0 < w.dens (w.t y) / l := div_pos dp l0
  have v1 : w.vj w.k ≤ w.r y := (hw.chain.ranks w.k (by omega) (by omega)).2.trans (measureReal_mono (Iic_subset_Iic.2 x2))
  have k3 := abs_le.1 ((le_add_of_nonneg_left (abs_nonneg _)).trans k1)
  have ct1 : Ct / l ≤ Ct := div_le_self hCt.le l1
  have ct2 : Ct ≤ Ct * w.L := le_mul_of_one_le_right hCt.le L1
  have k5 := Hs w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.enough hw.test hw.chain s (by linarith) s1
    (by rw [abs_le]; constructor <;> linarith [k3.1, k3.2, tg.1, tg.2])
  change w.q.meas.quantile s - w.xk ≤ _ at k5
  have k6 : w.q.meas.quantile s - w.xk ≤ 2 * l + C₂ / l := by
    have e1 : C₁ * w.L⁻¹ ≤ C₁ * (R / l) := by gcongr
    have e2 : Cs * w.L⁻¹ ≤ Cs * (R / l) := by gcongr
    have e3 : (2 * C₁ * R + 2 * Ct + Cs * R) / l ≤ C₂ / l := by gcongr; linarith
    have e4 : (2 * C₁ * R + 2 * Ct + Cs * R) / l = 2 * (C₁ * (R / l)) + 2 * (Ct / l) + Cs * (R / l) := by ring
    linarith [k3.2, tg.2]
  have C2l : C₂ / l ≤ 1 := by rw [div_le_one l0]; linarith
  have invD : C₂⁻¹ ≤ (2 * D)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have invD' : (2 * D)⁻¹ ≤ D⁻¹ := inv_anti₀ D0 (by linarith)
  have mL : 0 < w.m / w.L := by positivity
  have r2 : G * |w.r y - w.Phi (w.t y)| ≤ (2 * D)⁻¹ * w.m := by
    calc _ ≤ G * (Ct * w.dens (w.t y) / l) := by gcongr
      _ ≤ G * (Ct * w.dens (w.t y) / 1) := by gcongr
      _ ≤ G * (Ct * (D * (w.m / w.L)) / 1) := by gcongr
      _ = G * Ct * D * w.m / w.L := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ L0]
        calc G * Ct * D * w.m = (2 * D)⁻¹ * w.m * (2 * D * G * Ct * D) := by field_simp
          _ ≤ _ := by gcongr; linarith
  have r3 := abs_le.1 ((hcell.abs_mu_sub hS (w.r y) (w.Phi (w.t y))).trans r2)
  have half : D⁻¹ * w.m = (2 * D)⁻¹ * w.m + (2 * D)⁻¹ * w.m := by field_simp; norm_num
  have i1 : (2 * D)⁻¹ * w.m ≤ D * w.m := by
    gcongr; exact (invD'.trans (inv_le_one_of_one_le₀ hD)).trans hD
  refine ⟨k6, by linarith, le_trans (mul_le_mul_of_nonneg_right (invD.trans invD') mL.le) d1, d2.trans (by gcongr; linarith), ?_, ?_⟩
  · have : C₂⁻¹ * w.m ≤ (2 * D)⁻¹ * w.m := by gcongr
    linarith [r3.1]
  · have : 2 * D * w.m ≤ C₂ * w.m := by gcongr; linarith
    linarith [r3.2]

/-- **l. 14928–14944, (sc:fineplus)** -/
theorem fine_plus {A c₀ c C R₀ c₁ C₁ R : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR₀ : 0 < R₀) (h₁ : 0 < c₁) (hC₁ : 0 < C₁) (hR : 1 ≤ R)
    {P₂ : ℕ} (hP : 43300 < P₂) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      ∀ y l, w.Long c₁ C₁ 1 y l → l ≤ R * w.L →
        ∫ z in Ioi (y + l), (z - y - l) * wt y z ∂rowFactor w.q ≤ C₂ * √w.m * Real.exp (-l ^ 2 / 2) / l := by
  have A0 : 0 < A := by linarith
  have R0 : 0 < R := by linarith
  obtain ⟨C₂, hC₂, H⟩ := two_ell hA hc₀ hc hC hR₀ h₁ hC₁ hR hP
  obtain ⟨D, hD, Hw⟩ := wide_factor (c₀ := c₀) (c := c) (C := C) hA hR₀ (by positivity : 0 < 4 * R) hP
  obtain ⟨cp, _, Hb⟩ := branch_moment (c := c) (C := C) hA hc₀ hR₀ hP
  refine ⟨D, hD, fun a₀ C₀ ha => ?_⟩
  filter_upwards [H a₀ C₀ ha, Hw a₀ C₀, Hb a₀ C₀ ha, far_large A0 h₁ (eventually_ge_atTop 1)] with S H Hw Hb Hl w hwS hw y l hlong hlR
  have l1 := Hl (hwS ▸ hw.chain) l hlong.large
  have l0 : 0 < l := by linarith
  obtain ⟨x1, x2, -⟩ := Hb w hwS hw y hlong.right
  have k1 := (H w hwS hw y l hlong hlR).2.1
  refine (upper_moment_le w.q y l0).trans ?_
  have k2 := Hw w hwS hw (y + l) (by rw [abs_le]; constructor <;> linarith)
  calc _ ≤ Real.exp (-l ^ 2 / 2) / l * (D * √w.m) := by gcongr
    _ = _ := by ring

end RankData
end SGF
