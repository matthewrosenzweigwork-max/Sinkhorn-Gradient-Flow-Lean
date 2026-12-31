module
public import SinkhornGradientFlow.Violation.Backward
public import SinkhornGradientFlow.Admissible.Gaussian

/-! # The number of inversions

Manuscript, Appendix B, lines 14200–14208: the inversions do not reach time zero. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the target positions of the trimmed ranks -/
theorem trimmed_position {α C : ℝ} (hα : 0 < α) (hC : 0 < C) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ S in big, ∀ u s : ℝ, s ∈ Ioo (0 : ℝ) 1 → S.Interior α s → S.Near 3 u s →
    S.L s ≤ C * S.L u → |S.P.meas.quantile s - S.P.meas.quantile (max (S.cut 1) (min u (S.cut (S.n - 1))))| ≤ B * S.L u := by
  obtain ⟨V, hV, N₂, h2⟩ := exists_level hα
  have c1 := one_le_cellConst
  set G := cellConst ^ (3 + 1) with hG
  have G0 : 0 < G := by positivity
  refine ⟨V * C + (3 + 1) * G, by positivity, ?_⟩
  filter_upwards [big_cells, eventually_of_large ⟨N₂, h2⟩] with S hS h2 u s s01 hi hn l1
  obtain ⟨hS, hc⟩ := hS
  have y3 := (h2 s s01 hi).1
  have y4 := (hc.near_cells hS hn).2
  have ht := hS.tau_pos
  rw [hS.Y_clip]
  have z3 : |S.P.meas.quantile s - S.pos s / S.τ| ≤ V * S.L s := by
    rw [hS.quantile_P s01.1 s01.2, ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    rw [hS.len_eq] at y3; linarith
  have z4 : |S.pos u / S.τ - S.pos s / S.τ| ≤ (3 + 1) * G * S.L u := by
    rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    rw [hS.len_eq] at y4
    calc _ ≤ _ := y4
      _ = _ := by push_cast; ring
  have e2 : V * S.L s ≤ V * C * S.L u := by rw [mul_assoc]; gcongr
  obtain ⟨p1, p2⟩ := abs_le.1 z3
  obtain ⟨p3, p4⟩ := abs_le.1 z4
  rw [add_mul, abs_le]
  constructor <;> linarith

/-- **l. 14200–14208**: `k > J`, for the population started from the Gaussian law -/
theorem backward_time : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ → ∀ P₂ H₁ : ℕ, 5 ≤ P₂ → 1 ≤ H₁ → ∀ bₑ κ₀ : ℝ, 0 < bₑ → bₑ ≤ 2 →
    ∀ᶠ S in big, ∀ (Γ : PTwo ℝ) (h : ℝ) (k : ℕ), Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → h ∈ Icc (1 / 2 : ℝ) 1 →
      let Q : ℕ → PTwo ℝ := iterate unitCoeff S.P (fun _ => h) Γ
      (∀ j ≤ k, S.TestHigh R₀ P₂ (Q j).meas) → ∀ u v a b : ℝ, Violation S R₀ bₑ κ₀ P₂ H₁ (Q (k + 1)).meas u v a b → backSteps S u < k := by
  obtain ⟨α₁, hα₁, H1⟩ := backward
  obtain ⟨α₂, hα₂, H2⟩ := middle_ranks
  set α := min α₁ α₂
  have α0 : 0 < α := by positivity
  obtain ⟨c, C, ρ₁, hc, hC, hρ₁, hρ₁1, H1⟩ := H1 α α0 (min_le_left _ _)
  obtain ⟨ϑ₀, C₁, hϑ₀, hC₁, H2⟩ := H2 α α0 (min_le_right _ _)
  set ϑ := min ϑ₀ α
  have hϑ : 0 < ϑ := by positivity
  obtain ⟨c₁, C₂, W, ρ₂, hc₁, hC₂, hW, hρ₂, hρ₂1, Hv⟩ := violation_bounds
  have C10 : 0 < C₁ := by linarith
  have C0 : 0 < C := by linarith
  obtain ⟨B, hB, H3⟩ := trimmed_position (by positivity : 0 < α / C₁) C10
  obtain ⟨D, hD, H4⟩ := window_mass (R := B + 1) (by linarith)
  obtain ⟨g, hg, H5⟩ := gaussian_increment
  refine ⟨min ρ₁ ρ₂, by positivity, (min_le_left _ _).trans hρ₁1, fun R₀ hR₀ hR P₂ H₁ hP hH bₑ κ₀ hb0 hb2 => ?_⟩
  filter_upwards [big_valid, H1 R₀ hR₀ (hR.trans (min_le_left _ _)) P₂ H₁ hP hH bₑ κ₀ 1 1 hb0 hb2 one_pos, H2, H3, H4,
    Hv R₀ hR₀ (hR.trans (min_le_right _ _)) P₂ H₁ hP hH bₑ κ₀ 1 1 hb0 hb2 one_pos,
    eventually_L (eventually_exp hc (by positivity : 0 < ϑ / 2 / C)), eventually_L (eventually_ge_atTop (1 + W * (ϑ / 2)⁻¹ + C * (C₁ * D * g⁻¹)))]
    with S hS H1 H2 H3 H4 Hv hE hL Γ h k hΓ hh Q hQ u v a b hv
  by_contra hne
  rw [not_lt] at hne
  have cl (j : ℕ) : S.CloseCross 1 1 (Q j) S.P := .inl rfl
  obtain ⟨⟨hu0, hucut⟩, v1, -, -⟩ := Hv (Q k) S.P (hQ k le_rfl) (cl k) h hh u v a b hv
  obtain ⟨uj, vj, aj, bj, xj, -, -, -, -, hj⟩ := H1 Γ S.P h k hh (fun j hj => ⟨hQ j hj, cl j⟩) u v a b hv
  obtain ⟨br, -, -, -, w0, r0, i1, i2, -⟩ := hj 0 (Nat.zero_le _) (by omega)
  have e0 : iterate unitCoeff S.P (fun _ => h) Γ 0 = Γ := rfl
  rw [e0] at i1 i2
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have big := hL u
  have hE := hE u
  set L := S.L u
  set m := S.mu u
  have q1 : 0 < W * (ϑ / 2)⁻¹ := by positivity
  have q2 : 0 < C * (C₁ * D * g⁻¹) := by positivity
  have L1 : 1 ≤ L := by linarith
  -- the ranks at time zero
  have r1 : |uj 0 - u| + |vj 0 - v| ≤ ϑ / 2 * m := by
    refine r0.trans ?_
    rw [le_div_iff₀ C0] at hE
    calc C * m * Real.exp (-(c * L ^ 2)) = Real.exp (-(c * L ^ 2)) * C * m := by ring
      _ ≤ _ := by gcongr
  have v2 : |v - S.F u| ≤ ϑ / 2 * m := by
    refine v1.trans ?_
    have k1 : W * L⁻¹ ≤ ϑ / 2 := by
      have : W * (ϑ / 2)⁻¹ ≤ L := by linarith
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
      rw [← div_eq_mul_inv, div_le_iff₀ l0]; linarith
    calc W * m * L⁻¹ = W * L⁻¹ * m := by ring
      _ ≤ _ := by gcongr
  have pϑ : 0 < ϑ * m := by positivity
  have a1 := abs_nonneg (uj 0 - u)
  have a2 := abs_nonneg (vj 0 - v)
  have hu' : |uj 0 - u| ≤ ϑ * m := by linarith
  have hv' : |vj 0 - S.F u| ≤ ϑ * m := by linarith [abs_sub_le (vj 0) v (S.F u)]
  have u00 : 0 ≤ uj 0 := measureReal_nonneg.trans i1
  have v01 : vj 0 ≤ 1 := i2.trans measureReal_le_one
  obtain ⟨len, -, -, hmid⟩ := H2 u (uj 0) (vj 0) ⟨hu0, hucut⟩ u00 v01 (hu'.trans (by gcongr; exact min_le_left _ _)) (hv'.trans (by gcongr; exact min_le_left _ _))
  have pm : 0 < C₁⁻¹ * m := by positivity
  have pα : 0 < α * m := by positivity
  set s₁ := uj 0 + α * m with hs₁
  set s₂ := vj 0 - α * m with hs₂
  have m1 : s₁ ∈ trimmed S α u (uj 0) (vj 0) := ⟨le_rfl, by linarith⟩
  have m2 : s₂ ∈ trimmed S α u (uj 0) (vj 0) := ⟨by linarith, le_rfl⟩
  obtain ⟨o1, I1, -, -, k1, -⟩ := hmid s₁ m1
  obtain ⟨o2, I2, -, -, k2, -⟩ := hmid s₂ m2
  have cut1 : u < 1 := hucut.trans_lt (hS.cut_lt_one (by have := hS.three_le; omega))
  -- the trimmed ranks are near `u`
  have near : ∀ s ∈ trimmed S α u (uj 0) (vj 0), S.Interior (α / C₁) s → S.L s ≤ C₁ * L → s ∈ Ioo (0 : ℝ) 1 →
      |S.P.meas.quantile s - S.P.meas.quantile (max (S.cut 1) (min u (S.cut (S.n - 1))))| ≤ B * L := fun s hs hi hl h01 => by
    have k3 : ϑ * m ≤ α * m := by gcongr; exact min_le_right _ _
    obtain ⟨b1, b2⟩ := abs_le.1 hu'
    obtain ⟨b3, b4⟩ := abs_le.1 hv'
    exact H3 u s h01 hi ((hS.near_between (hS.near_F ⟨hu0, cut1.le⟩) ⟨by linarith [hs.1], by linarith [hs.2]⟩).mono (by norm_num)) hl
  have n1 := abs_le.1 (near s₁ m1 I1 k1 o1)
  have n2 := abs_le.1 (near s₂ m2 I2 k2 o2)
  have Ym := Measure.monotoneOn_quantile S.P.meas o1 o2 (by linarith : s₁ ≤ s₂)
  have eB : (B + 1) * L = B * L + L := by ring
  have mass := H4 u (S.P.meas.quantile s₁) (S.P.meas.quantile s₂) Ym (by rw [eB]; linarith) (by rw [eB]; linarith)
  have rk := rank_mass_le S.P (A := Icc (S.P.meas.quantile s₁) (S.P.meas.quantile s₂)) measurableSet_Icc o1.1 o2.2 fun t ht =>
    ⟨Measure.monotoneOn_quantile S.P.meas o1 ⟨o1.1.trans_le ht.1, ht.2.trans_lt o2.2⟩ ht.1, Measure.monotoneOn_quantile S.P.meas ⟨o1.1.trans_le ht.1, ht.2.trans_lt o2.2⟩ o2 ht.2⟩
  have y1 : L ≤ C₁ * D * (S.P.meas.quantile s₂ - S.P.meas.quantile s₁) := by
    have k3 : C₁⁻¹ * m ≤ D * (m / L) * (S.P.meas.quantile s₂ - S.P.meas.quantile s₁) := by linarith
    have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ C₁ * L / m)
    have e1 : C₁ * L / m * (C₁⁻¹ * m) = L := by field_simp
    have e2 : C₁ * L / m * (D * (m / L) * (S.P.meas.quantile s₂ - S.P.meas.quantile s₁)) = C₁ * D * (S.P.meas.quantile s₂ - S.P.meas.quantile s₁) := by field_simp
    rwa [e1, e2] at k4
  have y2 := H5 S hS Γ hΓ s₁ o1 s₂ o2 (by linarith)
  have x1 : aj 0 ≤ Γ.meas.quantile s₁ := (isRank_Iio _).le_quantile (lt_of_le_of_lt i1 (by linarith)) o1.2
  have x2 : Γ.meas.quantile s₂ ≤ bj 0 := (isRank_Iic _).quantile_le (by linarith) o2.1 o2.2
  have w1 : bj 0 - aj 0 ≤ C := by
    refine w0.trans (mul_le_of_le_one_right C0.le ?_)
    exact zpow_le_one_of_nonpos₀ L1 (by norm_num)
  have fin : L ≤ C * (C₁ * D * g⁻¹) := by
    have k3 : S.P.meas.quantile s₂ - S.P.meas.quantile s₁ ≤ g⁻¹ * C := by
      rw [inv_mul_eq_div, le_div_iff₀ hg]; linarith
    calc L ≤ C₁ * D * (S.P.meas.quantile s₂ - S.P.meas.quantile s₁) := y1
      _ ≤ C₁ * D * (g⁻¹ * C) := by gcongr
      _ = _ := by ring
  linarith

/-- **l. 14207–14208**: for the samples, `J < J_τ = ⌈τ^{-2}⌉`, and more -/
theorem backSteps_lt : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ u : ℝ, (backSteps S u : ℝ) ≤ C * Real.log (1 / S.τ) ∧ backSteps S u < ⌈1 / S.τ ^ 2⌉₊ := by
  have c1 := one_le_cellConst
  refine ⟨40, by norm_num, ?_⟩
  filter_upwards [big_cells, eventually_L (eventually_ge_atTop 1), tendsto_inv_tau.eventually_ge_atTop (max 41 (max cellConst (Real.exp 1)))] with S hS hL hu u
  obtain ⟨hS, hc⟩ := hS
  have ht := hS.tau_pos
  have L1 := hL u
  have k1 := hc.L_le hS u
  have y0 : 0 < S.τ⁻¹ := by positivity
  have u1 : 41 ≤ S.τ⁻¹ := (le_max_left _ _).trans hu
  have u2 : cellConst ≤ S.τ⁻¹ := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have u3 : Real.exp 1 ≤ S.τ⁻¹ := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have l1 : 1 ≤ Real.log S.τ⁻¹ := (Real.le_log_iff_exp_le y0).2 u3
  have k2 : Real.log (S.L u) ≤ 2 * Real.log S.τ⁻¹ := by
    calc Real.log (S.L u) ≤ Real.log (S.τ⁻¹ * S.τ⁻¹) := Real.log_le_log (by linarith) (k1.trans (by gcongr))
      _ = _ := by rw [Real.log_mul y0.ne' y0.ne']; ring
  have k3 : (backSteps S u : ℝ) ≤ 40 * Real.log S.τ⁻¹ := by
    have a0 : 0 ≤ Real.logb 2 (S.L u) := Real.logb_nonneg (by norm_num) L1
    have a1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * Real.logb 2 (S.L u))
    have a2 := Real.log_two_gt_d9
    have a3 : Real.logb 2 (S.L u) ≤ 3.9 * Real.log S.τ⁻¹ := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    rw [backSteps]
    linarith
  refine ⟨by rwa [one_div], ?_⟩
  have k4 : (backSteps S u : ℝ) < 1 / S.τ ^ 2 := by
    have a1 := Real.log_le_sub_one_of_pos y0
    have e : 1 / S.τ ^ 2 = S.τ⁻¹ * S.τ⁻¹ := by field_simp
    rw [e]
    nlinarith
  exact_mod_cast k4.trans_le (Nat.le_ceil _)

end RankData
end SGF
