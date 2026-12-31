module
public import SinkhornGradientFlow.Violation.Comparable
public import SinkhornGradientFlow.Violation.FinePlus
public import SinkhornGradientFlow.Violation.RemoteReflect

/-! # The last cell: no return below the end of the longer interval

Manuscript, Appendix B, lines 14995–15037, (sc:wedgeref). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- (sc:recurrence) and (sc:xposition) for a terminal violation: `x_k` and `I` are within `O(1/L)` of the centre -/
theorem terminal_centre {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) : ∃ D : ℝ, 0 < D ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big,
    ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → w.uj (w.k + 1) = S.cut (S.n - 1) →
      |w.xk - w.cs| ≤ D * w.L⁻¹ ∧ |w.aj (w.k + 1) - w.cs| ≤ D * w.L⁻¹ ∧ |w.bj (w.k + 1) - w.cs| ≤ D * w.L⁻¹ := by
  have A0 : 0 < A := by linarith
  obtain ⟨Cl, hCl, Hl⟩ := x_late hA hc₀ hR hP
  obtain ⟨Cr, hCr, Hr⟩ := recurrence hA hc₀ hR hP
  refine ⟨Cl + Cr + A, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, Hl a₀ C₀ ha, Hr a₀ C₀ ha, chain_large A0 (eventually_ge_atTop 1)] with S hS Hl Hr hL w hwS hw hu
  subst hwS
  have L1 := hL hw.chain
  have L0 : 0 < w.L := by linarith
  have Li : 0 < w.L⁻¹ := inv_pos.2 L0
  have m0 := hw.chain.m_pos hS A0
  have mid := (hw.chain.mid (w.k + 1) le_rfl (by omega)).1
  have p : 0 < A⁻¹ * w.m := by positivity
  have k1 := Hl w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.enough hw.test hw.chain (.inr (.inl (by linarith)))
  change |w.xk - _| ≤ _ at k1
  have k2 := Hr w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain w.k le_rfl (by omega)
  change |_ - (1 - w.h) * w.xk - _| ≤ _ at k2
  have k3 := x_mem A0 m0 hw.chain (w.k + 1) le_rfl (by omega)
  set x' := (orbit w.ν w.q₀ w.h (w.k + 1)).meas.quantile w.ss
  have k4 := hw.chain.last
  have hh := hw.data.step
  have k5 : |x' - w.cs| ≤ (Cl + Cr) * w.L⁻¹ := by
    have e : x' - w.cs = (x' - (1 - w.h) * w.xk - w.h * w.cs) + (1 - w.h) * (w.xk - w.cs) := by ring
    rw [e, add_mul, add_comm (Cl * _)]
    refine (abs_add_le _ _).trans (add_le_add k2 ?_)
    rw [abs_mul, abs_of_nonneg (by linarith [hh.2])]
    calc _ ≤ 1 * |w.xk - w.cs| := by gcongr; linarith [hh.1]
      _ ≤ _ := by rw [one_mul]; exact k1
  have k6 := abs_le.1 k5
  have pA : 0 < A * w.L⁻¹ := by positivity
  have pr : 0 < Cr * w.L⁻¹ := by positivity
  have e : (Cl + Cr + A) * w.L⁻¹ = (Cl + Cr) * w.L⁻¹ + A * w.L⁻¹ := by ring
  have e' : (Cl + Cr) * w.L⁻¹ = Cl * w.L⁻¹ + Cr * w.L⁻¹ := by ring
  rw [e]
  refine ⟨by linarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [k3.1, k3.2]

/-- the scales of a terminal violation, and the distance of the rank `v_k` from one -/
theorem terminal_scales_eq {w : Cfg} (hS : w.S.Valid) {bₑ κ₀ : ℝ} {H₁ : ℕ} (ht : w.Terminal bₑ κ₀ H₁) :
    w.L = w.S.L 1 ∧ w.m = w.S.mu 1 ∧ w.top bₑ κ₀ = w.cs + bₑ * κ₀ * w.L := by
  have h3 := hS.three_le
  have e1 : w.L = w.S.L 1 := ht.scales.2.1.trans (L_last hS le_rfl)
  have e2 : w.S.mu (w.S.cut (w.S.n - 1)) = w.S.mu 1 := by
    rw [hS.mu_eq, hS.mu_eq, third, third, hS.pos_high le_rfl, hS.pos_high (hS.cut_lt_one (by omega)).le]
  exact ⟨e1, ht.scales.1.trans e2, by rw [Cfg.top, ht.scales.2.2, e1]⟩

/-- `1 - v_k` is negligible compared with `m/L²` -/
theorem terminal_rank_small {A c₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) {H₁ : ℕ} (hH : 3 ≤ H₁) : ∀ η > 0, ∀ᶠ S in big, ∀ (w : Cfg) (bₑ κ₀ : ℝ), w.S = S →
    Chain w.S A c₀ (orbit w.ν w.q₀ w.h) w.ν w.h w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj → w.Terminal bₑ κ₀ H₁ → 1 - w.vj w.k ≤ η * (w.m / w.L ^ 2) := by
  intro η hη
  have A0 : 0 < A := by linarith
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  filter_upwards [big_cells, chain_large A0 ((exp_sq_large (2 * A / η) 2 hc₀).and (eventually_ge_atTop (1 + 8 * G / η)))] with S hc hL w bₑ κ₀ hwS hch ht
  subst hwS
  obtain ⟨hS, hc⟩ := hc
  obtain ⟨g1, g2⟩ := hL hch
  have h3 := hS.three_le
  have m0 := hch.m_pos hS A0
  have p1 : 0 < 8 * G / η := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  obtain ⟨e1, e2, -⟩ := terminal_scales_eq hS ht
  have k1 := (hc.mass (w.S.n - 1) (by omega) 1 ⟨(hS.cut_lt_one (by omega)).le, by rw [show w.S.n - 1 + 1 = w.S.n by omega, hS.cut_n]⟩).2
  rw [show w.S.n - 1 + 1 = w.S.n by omega, hS.cut_n, ← e2] at k1
  have k2 := hch.stay w.k (by omega) (by omega) (w.k + 1) le_rfl (by omega)
  have k3 := (abs_le.1 ((le_add_of_nonneg_left (abs_nonneg _)).trans k2)).1
  rw [ht.rank.2, ← e1] at k3
  have k4 : w.L ^ (-(H₁ : ℤ)) ≤ w.L⁻¹ * (w.L ^ 2)⁻¹ := by
    calc _ ≤ w.L ^ (-3 : ℤ) := zpow_le_zpow_right₀ L1 (by omega)
      _ = _ := by rw [zpow_neg, ← mul_inv]; congr 1; norm_cast; ring
  have k5 : 4 * ((1 - w.S.cut (w.S.n - 1)) * w.L ^ (-(H₁ : ℤ))) ≤ η / 2 * (w.m / w.L ^ 2) := by
    calc _ ≤ 4 * ((G * w.m) * (w.L⁻¹ * (w.L ^ 2)⁻¹)) := by gcongr
      _ = 4 * G * w.L⁻¹ * (w.m / w.L ^ 2) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by
        gcongr
        rw [← div_eq_mul_inv, div_le_iff₀ L0]
        have : 8 * G / η ≤ w.L := by linarith
        rw [div_le_iff₀ hη] at this; linarith
  have k6 : A * w.m * Real.exp (-(c₀ * w.L ^ 2)) ≤ η / 2 * (w.m / w.L ^ 2) := by
    have a1 : A * Real.exp (-(c₀ * w.L ^ 2)) ≤ η / 2 / w.L ^ 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      calc A * w.L ^ 2 = η / 2 * (2 * A / η * w.L ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    calc _ = w.m * (A * Real.exp (-(c₀ * w.L ^ 2))) := by ring
      _ ≤ w.m * (η / 2 / w.L ^ 2) := by gcongr
      _ = _ := by ring
  linarith

/-- **l. 14995–15037, (sc:wedgeref)**: the bound `κ₁` for `κ₀` is fixed before `R₀`, l. 13476 and l. 15016 -/
theorem wedge {A c₀ c C : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) : ∃ κ₁ c₂ : ℝ, 0 < κ₁ ∧ 0 < c₂ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∀ bₑ : ℝ, 0 < bₑ → bₑ ≤ 2 →
    ∀ R₀ : ℝ, 0 < R₀ → ∀ P₂ H₁ : ℕ, 43200 < H₁ → H₁ + 100 < P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ →
      w.Terminal bₑ κ₀ H₁ → c₂ * w.L ≤ w.T (w.x + w.L⁻¹) - w.top bₑ κ₀ ∧ ∀ y, w.x + w.L⁻¹ ≤ y → w.Range y → w.top bₑ κ₀ < w.T y := by
  have A0 : 0 < A := by linarith
  obtain ⟨c₁, h₁, Hell⟩ := ell hA hc₀ hc hC
  refine ⟨min (c / 8) (c₁ / 64), c / 4, by positivity, by positivity, fun κ₀ hκ hκ₁ bₑ hb hb2 R₀ hR P₂ H₁ hH hP a₀ C₀ ha => ?_⟩
  have κ1 : κ₀ ≤ c / 8 := hκ₁.trans (min_le_left _ _)
  have κ2 : κ₀ ≤ c₁ / 64 := hκ₁.trans (min_le_right _ _)
  have hP' : 43300 < P₂ := by omega
  obtain ⟨C₁, hC₁, Hell⟩ := Hell R₀ hR P₂ hP'
  obtain ⟨D, hD, Hd⟩ := terminal_centre (c := c) (C := C) hA hc₀ hR hP'
  obtain ⟨_, Cp, _, hCp, Hp⟩ := packet_bounds hA hc₀ hR hP'
  have θ0 : (0 : ℝ) < 3 / 4 := by norm_num
  obtain ⟨R, hR1, Hc⟩ := comparable hA hc₀ hc hC hR h₁ hC₁ (by norm_num : (2 : ℝ) / 3 < 3 / 4) (by norm_num) hP'
  obtain ⟨Ct, hCt, Ht⟩ := target_rank hA hc₀ hc hC hR h₁ hC₁ θ0 (by norm_num) hP'
  obtain ⟨Dn, hDn, Hn⟩ := near_stats hA (by positivity : 0 < R + C₁)
  have Dn0 : 0 < Dn := by linarith
  have R0 : 0 < R := by linarith
  set X := A + 2 * Cp + C₁ + 2 * D with hX
  have X0 : 0 < X := by positivity
  filter_upwards [big_valid, Hell a₀ C₀ ha, Hd a₀ C₀ ha, Hp a₀ C₀ ha, Hc a₀ C₀ ha, Ht 1 one_pos a₀ C₀ ha, Hn, cross_transfer a₀ C₀ 1,
    terminal_rank_small hA hc₀ (by omega : 3 ≤ H₁) (Dn⁻¹ / R) (by positivity),
    chain_large A0 (eventually_ge_atTop (1 + 4 * (C + D) / c + 8 * X / c₁))] with S hS Hell Hd Hp Hc Ht Hn Htr Hrk hL w hwS hw hT
  subst hwS
  have big := hL hw.chain
  have q1 : 0 < 4 * (C + D) / c := by positivity
  have q2 : 0 < 8 * X / c₁ := by positivity
  have L1 : 1 ≤ w.L := by linarith
  have L0 : 0 < w.L := by linarith
  have Li : 0 < w.L⁻¹ := inv_pos.2 L0
  have Li1 : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  obtain ⟨-, d1, d2⟩ := Hd w rfl hw hT.rank.1
  obtain ⟨e1, e2, e3⟩ := terminal_scales_eq hS hT
  have hh := hw.data.step
  have h0 : 0 < w.h := by linarith [hh.1]
  have bκ : bₑ * κ₀ * w.L ≤ 2 * κ₀ * w.L := by gcongr
  have DL : D * w.L⁻¹ ≤ D := mul_le_of_le_one_right hD.le Li1
  have Lc : C + D ≤ c / 4 * w.L := by
    have : 4 * (C + D) / c ≤ w.L := by linarith
    rw [div_le_iff₀ hc] at this; linarith
  constructor
  · have n2 : |w.x + w.L⁻¹ - w.x| ≤ w.L⁻¹ := by rw [add_sub_cancel_left, abs_of_pos Li]
    have b1 := (abs_le.1 (hw.centre.slope (w.x + w.L⁻¹) n2).2).1
    have b2 := hw.centre.ends.1
    have b3 : -C ≤ w.h * selfDisp w.q (w.x + w.L⁻¹) := by nlinarith [hh.1, hh.2]
    have b4 : 2 * κ₀ * w.L ≤ c / 4 * w.L := by gcongr; linarith
    change _ ≤ mapT w.q w.ν w.h (w.x + w.L⁻¹) - _
    rw [mapT, e3]
    have := (abs_le.1 d2).1
    linarith
  intro y hy hr
  by_contra hne
  push Not at hne
  obtain ⟨l1, v1, -⟩ := Hell w rfl hw y hy hr
  set l := w.t y - w.cs - C₁ * w.L⁻¹ with hl
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) l1
  have hle := hw.chain.le w.k (by omega) (by omega)
  have hby : w.bj w.k ≤ y := by
    have := hw.centre.half.2.2
    have e : (2 * w.L)⁻¹ ≤ w.L⁻¹ := inv_anti₀ L0 (by linarith)
    linarith
  -- the self displacement
  have self : 3 / 4 * l ≤ -selfDisp w.q y := by
    obtain ⟨-, -, hp⟩ := Hp w.Γ w.q₀ w.ν w.h hw.data w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj hw.test hw.chain w.k le_rfl (by omega)
    obtain ⟨-, b1, b2⟩ := hp (w.bj w.k) (right_mem_Icc.2 hle)
    change |selfDisp w.q _| ≤ _ at b1
    change |condMean unitCoeff w.q w.ν _ - _| ≤ _ at b2
    have L3 : w.L ^ (-3 : ℤ) ≤ w.L⁻¹ := by
      have := zpow_le_zpow_right₀ L1 (by norm_num : (-3 : ℤ) ≤ -1)
      rwa [zpow_neg_one] at this
    have b1' : |selfDisp w.q (w.bj w.k)| ≤ Cp * w.L⁻¹ := b1.trans (by gcongr)
    have tr := abs_le.1 (Htr w.q w.ν hw.close y hr.inRange (w.uj w.k))
    have tb : (w.S.L (w.uj w.k) ^ 1)⁻¹ ≤ A * w.L⁻¹ := by
      have := inv_anti₀ (by positivity) (hw.chain.scales w.k (by omega) (by omega) _ (.inl rfl)).2.2.1
      rwa [mul_inv, inv_inv, ← pow_one (w.S.L _)] at this
    have t2 := hw.centre.image.2
    change mapT w.q w.ν w.h y ≤ _ at hne
    have t3 : mapT w.q w.ν w.h y - mapT w.q w.ν w.h (w.bj w.k) ≤ 2 * κ₀ * w.L + D * w.L⁻¹ := by
      rw [t2]; rw [e3] at hne
      have := (abs_le.1 d2).1
      linarith
    simp only [mapT, mapH] at t3
    have t4 : 0 ≤ (1 - w.h) * (y - w.bj w.k) := mul_nonneg (by linarith [hh.2]) (by linarith)
    set Z := condMean unitCoeff w.q w.ν y - condMean unitCoeff w.q w.ν (w.bj w.k) + selfDisp w.q y - selfDisp w.q (w.bj w.k) with hZ
    have t5 : w.h * Z ≤ 2 * κ₀ * w.L + D * w.L⁻¹ := by rw [hZ]; linarith
    have t6 : Z ≤ 2 * (2 * κ₀ * w.L + D * w.L⁻¹) := by
      have q0 : 0 < 2 * κ₀ * w.L + D * w.L⁻¹ := by positivity
      by_contra hn
      push Not at hn
      nlinarith [hh.1]
    have t7 := (abs_le.1 b1').2
    have t8 := (abs_le.1 b2).2
    have tl : w.t y = condMean unitCoeff w.q w.S.P y := rfl
    have s1 : l - 4 * κ₀ * w.L - X * w.L⁻¹ ≤ -selfDisp w.q y := by
      have e : X * w.L⁻¹ = A * w.L⁻¹ + 2 * (Cp * w.L⁻¹) + C₁ * w.L⁻¹ + 2 * (D * w.L⁻¹) := by rw [hX]; ring
      have pc : 0 < C₁ * w.L⁻¹ := by positivity
      rw [e, hl, tl]
      linarith [tr.1]
    have s2 : 4 * κ₀ * w.L ≤ l / 8 := by
      calc _ ≤ 4 * (c₁ / 64) * w.L := by gcongr
        _ = c₁ * w.L / 16 := by ring
        _ ≤ _ := by linarith
    have s3 : X * w.L⁻¹ ≤ l / 8 := by
      have a1 : X * w.L⁻¹ ≤ X := mul_le_of_le_one_right X0.le Li1
      have a2 : 8 * X / c₁ ≤ w.L := by linarith
      rw [div_le_iff₀ h₁] at a2
      linarith
    linarith
  have hlong : w.Long c₁ C₁ (3 / 4) y l := ⟨hy, hr, l1, by rw [hl, sub_sub_cancel, abs_of_pos (by positivity)], self⟩
  have hlR := Hc w rfl hw y l hlong
  obtain ⟨-, -, s1, -⟩ := Ht w rfl hw y l hlong
  have htc : |w.t y - w.cs| ≤ (R + C₁) * w.L := by
    have a1 : C₁ * w.L⁻¹ ≤ C₁ * w.L := by gcongr; linarith
    have a2 : 0 < C₁ * w.L⁻¹ := by positivity
    have a3 : w.t y - w.cs = l + C₁ * w.L⁻¹ := by rw [hl]; ring
    rw [a3, abs_of_pos (by linarith)]; linarith
  have n1 := (Hn hw.chain (w.t y) htc).1
  change _ ≤ w.dens (w.t y) at n1
  have m0 := hw.chain.m_pos hS A0
  have k1 := Hrk w bₑ κ₀ rfl hw.chain hT
  have k2 : Dn⁻¹ / R * (w.m / w.L ^ 2) ≤ w.dens (w.t y) / l := by
    calc _ = Dn⁻¹ * (w.m / w.L) / (R * w.L) := by field_simp
      _ ≤ _ := div_le_div₀ (rdens_pos hS _).le n1 l0 hlR
  linarith

end RankData
end SGF
