module
public import SinkhornGradientFlow.Violation.MainBranch
public import SinkhornGradientFlow.Modulus.Modulus

/-! # The width of a violation

Manuscript, Appendix B, lines 14159–14177, (sc:tinywidth). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

theorem eventually_pow_exp (n : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, L ^ n * Real.exp (-(c * L ^ 2)) ≤ ε := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul ((c⁻¹) ^ n)
  rw [mul_zero] at h1
  have h2 : Tendsto (fun L : ℝ => c * L) atTop atTop := tendsto_id.const_mul_atTop hc
  filter_upwards [(h1.comp h2).eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with L hL h1
  simp only [Function.comp] at hL
  have e : (c⁻¹) ^ n * ((c * L) ^ n * Real.exp (-(c * L))) = L ^ n * Real.exp (-(c * L)) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hc.ne']
  rw [e] at hL
  refine le_trans ?_ hL.le
  gcongr
  exact le_self_pow₀ h1 two_ne_zero

theorem eventually_exp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, Real.exp (-(c * L ^ 2)) ≤ ε := by
  simpa using eventually_pow_exp 0 hc hε

namespace RankData

/-- the length `L` at neighbouring ranks -/
theorem CellScales.near_L {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) {k : ℕ} {s t : ℝ} (h : S.Near k s t) : S.L s ≤ C ^ (k + 1) * S.L t := by
  have k1 := hc.near_len hS h
  rw [hS.len_eq, hS.len_eq] at k1
  have ht := hS.tau_pos
  exact le_of_mul_le_mul_left (by linarith : S.τ * S.L s ≤ S.τ * (C ^ (k + 1) * S.L t)) ht

/-- **lines 14159–14177, (sc:tinywidth)** -/
theorem tiny_width : ∃ c C ρ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ u v a b : ℝ,
      0 ≤ u → u < S.cut (S.n - 1) → a ≤ b → b - a ≤ R₀ * S.L u → (out q ν h).real (Iio a) ≤ u → v ≤ (out q ν h).real (Iic b) →
      S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v - S.F u → v - S.F u ≤ 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ)) →
        b - a ≤ C * Real.exp (-(c * S.L u ^ 2)) ∧ 0 < v - S.F u ∧ v - S.F u ≤ C * S.mu u * Real.exp (-(c * S.L u ^ 2)) := by
  obtain ⟨α₀, hα₀, H⟩ := main_branch
  obtain ⟨ϑ, c, C, ρ₀, hϑ, hc, hC, hρ, hρ1, H⟩ := H α₀ hα₀ le_rfl
  obtain ⟨A, δ₀, K₁, hδ, hmod⟩ := modulus
  obtain ⟨M, hM, N₃, h3⟩ := rank_shift_orders
  have C0 : 0 < C := by linarith
  have c1 := one_le_cellConst
  set G := (cellConst ^ (1 + 1)) ^ 2 with hG
  set G₁ := cellConst ^ (1 + 1) with hG₁
  have G0 : 0 < G := by positivity
  have G10 : 0 < G₁ := by positivity
  set B := 2 * (C + |A| * C) with hB
  have B0 : 0 < B := by have := abs_nonneg A; positivity
  refine ⟨c / 8, B, ρ₀, by positivity, B0, hρ, hρ1, fun R₀ hR₀ hR P₂ hP a₀ C₀ ha => ?_⟩
  filter_upwards [big_cells, H R₀ hR₀ hR P₂ hP a₀ C₀ ha, eventually_big.2 ⟨K₁, hmod⟩, eventually_of_large ⟨N₃, h3⟩,
    eventually_L (eventually_ge_atTop (1 + 2 / ϑ + R₀⁻¹ + 2 * (G * G₁ ^ P₂) / c)), eventually_L (eventually_pow_exp (P₂ + 8) (by positivity : 0 < c / 8) one_pos),
    eventually_L (eventually_pow_exp 8 (by positivity : 0 < c / 8) one_pos), eventually_L (eventually_exp hc (by positivity : 0 < min δ₀ (M⁻¹ / 4) / C))]
    with S hS H hmod h3 hL hE1 hE2 hE3 q ν hq hcl h hh u v a b hu0 hucut hab hw hu hv hlow hupp
  obtain ⟨hS, hcc⟩ := hS
  have n3 := hS.three_le
  have cut1 : S.cut (S.n - 1) ≤ 1 := (hS.cut_mem (by omega)).2
  have hu1 : u < 1 := hucut.trans_le cut1
  have l0 := hS.L_pos u
  have m0 := hS.mu_pos u
  have hL := hL
  have big := hL u
  set L := S.L u with hLdef
  set m := S.mu u with hm
  have q1 : 0 < 2 / ϑ := by positivity
  have q2 : 0 < R₀⁻¹ := by positivity
  have q3 : 0 < 2 * (G * G₁ ^ P₂) / c := by positivity
  have L1 : 1 ≤ L := by linarith
  have w0 : 0 ≤ b - a := by linarith
  have z0 : 0 < L ^ (-(P₂ : ℤ)) := by positivity
  have X0 : 0 < v - S.F u := lt_of_le_of_lt (by positivity) hlow
  have hv1 : v ≤ 1 := hv.trans measureReal_le_one
  -- the violation is a packet
  have hp : S.Packet ϑ (out q ν h) u u v a b := by
    refine ⟨⟨hu0, hucut.le⟩, by rw [sub_self, abs_zero]; positivity, ?_, hab, hu, hv⟩
    rw [abs_of_pos X0]
    refine hupp.trans ?_
    have k1 : L ^ (1 - (P₂ : ℤ)) ≤ L⁻¹ := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right₀ L1 (by omega)
    have k2 : 2 * L⁻¹ ≤ ϑ := by
      have : 2 / ϑ ≤ L := by linarith
      rw [div_le_iff₀ hϑ] at this
      rw [← div_eq_mul_inv, div_le_iff₀ l0]; linarith
    calc 2 * m * L ^ (1 - (P₂ : ℤ)) ≤ 2 * m * L⁻¹ := by gcongr
      _ = m * (2 * L⁻¹) := by ring
      _ ≤ m * ϑ := by gcongr
      _ = ϑ * m := mul_comm _ _
  obtain ⟨x, a', b', br⟩ := H q ν hq hcl h hh u u v a b hp hw
  set E := Real.exp (-(c * L ^ 2)) with hE
  have E0 : 0 < E := Real.exp_pos _
  have hCE : C * E ≤ min δ₀ (M⁻¹ / 4) := by
    have := hE3 u; rwa [le_div_iff₀ C0, mul_comm] at this
  have hCE1 : C * E ≤ δ₀ := hCE.trans (min_le_left _ _)
  have hCE2 : C * E ≤ M⁻¹ / 4 := hCE.trans (min_le_right _ _)
  set e := C * m * E with he
  have e0 : 0 < e := by positivity
  have ee : e = C * E * m := by rw [he]; ring
  obtain ⟨⟨f1, -⟩, -⟩ := h3 u hu0 hucut.le
  have e1 : e ≤ M⁻¹ / 4 * m := by rw [ee]; gcongr
  have Mm : 0 < M⁻¹ * m := by positivity
  have huv : u + e < v - e := by linarith
  have ue1 : u + e ≤ 1 := by linarith
  have ueF : u + e ≤ S.F u := by linarith
  have hn : S.Near 1 u (u + e) := hS.near_between (hS.near_F ⟨hu0, hu1.le⟩) ⟨by linarith, ueF⟩
  have mu' : S.mu (u + e) ≤ G * m := hcc.near_mu hS hn.symm
  have L' : L ≤ G₁ * S.L (u + e) := hcc.near_L hS hn
  have l0' := hS.L_pos (u + e)
  have wid : b' - a' ≤ R₀ * S.L (u + e) := by
    have k1 : b' - a' ≤ L⁻¹ := by
      have := br.half
      have e2 : (2 * L)⁻¹ = L⁻¹ / 2 := by rw [mul_inv]; ring
      rw [← hLdef, e2] at this
      linarith [this.1, this.2]
    have k2 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
    have k3 : R₀⁻¹ ≤ S.L (u + e) := by
      have := hL (u + e); linarith
    have k4 : 1 ≤ R₀ * S.L (u + e) := by rwa [inv_le_iff_one_le_mul₀' hR₀] at k3
    linarith
  have test := (hq a' b' (u + e) (v - e) br.lower huv br.upper br.le).1 wid
  -- the modulus of `F`
  have md := hmod (C * E) (by positivity) hCE1 u ⟨hu0, hu1.le⟩ (u + e) ⟨by linarith, ue1⟩ (by rw [add_sub_cancel_left, abs_of_pos e0, ee])
  have md1 : S.F (u + e) - S.F u ≤ |A| * L ^ 8 * m * (C * Real.exp (-(c / 4 * L ^ 2))) := by
    have k1 : S.F (u + e) - S.F u ≤ A * L ^ (8 : ℝ) * m * (C * E) ^ (1 / 4 : ℝ) := by
      linarith [le_abs_self (S.F (u + e) - S.F u), abs_nonneg (S.Fm (u + e) - S.Fm u)]
    have e8 : L ^ (8 : ℝ) = L ^ 8 := by norm_num
    rw [e8] at k1
    refine k1.trans ?_
    have k2 : (C * E) ^ (1 / 4 : ℝ) ≤ C * Real.exp (-(c / 4 * L ^ 2)) := by
      rw [Real.mul_rpow C0.le E0.le, hE, ← Real.exp_mul]
      have k3 : C ^ (1 / 4 : ℝ) ≤ C := by
        calc C ^ (1 / 4 : ℝ) ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
          _ = C := Real.rpow_one C
      have k4 : -(c * L ^ 2) * (1 / 4) = -(c / 4 * L ^ 2) := by ring
      rw [k4]
      gcongr
    have k5 : 0 ≤ (C * E) ^ (1 / 4 : ℝ) := by positivity
    calc _ ≤ |A| * L ^ 8 * m * (C * E) ^ (1 / 4 : ℝ) := by gcongr; exact le_abs_self A
      _ ≤ _ := by gcongr
  -- the last term is absorbed
  have last : S.mu (u + e) * S.L (u + e) ^ (-(P₂ : ℤ)) * (b' - a') ≤ m * L ^ (-(P₂ : ℤ)) * (b - a) / 2 := by
    have k1 : S.L (u + e) ^ (-(P₂ : ℤ)) ≤ G₁ ^ P₂ * L ^ (-(P₂ : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ l0.le L' _
    have k2 := br.width
    have k3 : 0 ≤ b' - a' := by linarith [br.le]
    have k4 : 2 * (G * G₁ ^ P₂) ≤ c * L ^ 2 := by
      have : 2 * (G * G₁ ^ P₂) / c ≤ L ^ 2 := le_trans (by linarith) (le_self_pow₀ L1 two_ne_zero)
      rw [div_le_iff₀ hc] at this; linarith
    have cL : 0 < c * L ^ 2 := by positivity
    calc _ ≤ G * m * (G₁ ^ P₂ * L ^ (-(P₂ : ℤ))) * ((b - a) / (c * L ^ 2)) := by gcongr
      _ = m * L ^ (-(P₂ : ℤ)) * (b - a) * (G * G₁ ^ P₂ / (c * L ^ 2)) := by ring
      _ ≤ m * L ^ (-(P₂ : ℤ)) * (b - a) * (1 / 2) := by
        have : G * G₁ ^ P₂ / (c * L ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ cL]; linarith
        gcongr
      _ = _ := by ring
  set F₄ := Real.exp (-(c / 4 * L ^ 2)) with hF4
  have L8 : 1 ≤ L ^ 8 := one_le_pow₀ L1
  have E4 : e ≤ C * (L ^ 8 * m * F₄) := by
    have k1 : E ≤ F₄ := Real.exp_le_exp.2 (by have : 0 ≤ c * L ^ 2 := by positivity
                                              linarith)
    calc e = C * (1 * m * E) := by rw [he]; ring
      _ ≤ _ := by gcongr
  have X1 : v - S.F u ≤ B * m * (L ^ 8 * F₄) := by
    have k1 : |A| * L ^ 8 * m * (C * F₄) = |A| * C * (L ^ 8 * m * F₄) := by ring
    rw [hB]
    linarith
  have e4 : F₄ = Real.exp (-(c / 8 * L ^ 2)) * Real.exp (-(c / 8 * L ^ 2)) := by rw [hF4, ← Real.exp_add]; congr 1; ring
  set E₈ := Real.exp (-(c / 8 * L ^ 2)) with hE8
  have E80 : 0 < E₈ := Real.exp_pos _
  have s1 : L ^ 8 * F₄ ≤ E₈ := by
    rw [e4, ← mul_assoc]
    exact mul_le_of_le_one_left E80.le (hE2 u)
  refine ⟨?_, X0, X1.trans (by gcongr)⟩
  have w1 : b - a ≤ L ^ P₂ * (v - S.F u) / m := by
    rw [le_div_iff₀ m0]
    have k1 := mul_le_mul_of_nonneg_left hlow.le (by positivity : 0 ≤ L ^ P₂)
    have k2 : L ^ P₂ * (m * L ^ (-(P₂ : ℤ)) * (b - a)) = (b - a) * m := by rw [zpow_neg, zpow_natCast]; field_simp
    linarith
  refine w1.trans ?_
  rw [div_le_iff₀ m0]
  calc L ^ P₂ * (v - S.F u) ≤ L ^ P₂ * (B * m * (L ^ 8 * F₄)) := by gcongr
    _ = B * m * (L ^ (P₂ + 8) * E₈ * E₈) := by rw [e4]; ring
    _ ≤ B * m * (1 * E₈) := by gcongr; exact hE1 u
    _ = _ := by ring

end RankData
end SGF
