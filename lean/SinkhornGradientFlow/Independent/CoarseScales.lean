module

public import SinkhornGradientFlow.Violation.UpperTail
public import SinkhornGradientFlow.Violation.Out
public import SinkhornGradientFlow.Admissible.Close

/-! # Bounds for the quantiles before the first violation: the scales

Manuscript, Appendix B, lines 14269 to 14311. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.QuantileText
open SGF.RankData

/-- the ranks up to `μ(s) e^{-c₁ L(s)²}` above an interior rank `s` -/
lemma shift_ranks {α c₁ : ℝ} (hα : 0 < α) (hc : 0 < c₁) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s : ℝ, S.Interior α s →
    let s' := s + S.mu s * Real.exp (-(c₁ * S.L s ^ 2))
    Real.exp (-(c₁ * S.L s ^ 2)) ≤ min (α / 4) (1 / (4 * cellConst)) ∧ s ∈ Ioo (0 : ℝ) 1 ∧ s ≤ s' ∧ s' ∈ Ioo (0 : ℝ) 1 ∧
      S.Interior (α / 2) s' ∧ S.mu s' ≤ 5 / 4 * S.mu s ∧ S.L s' ≤ 3 / 2 * S.L s ∧
      S.P.meas.quantile s' - S.P.meas.quantile s ≤ C * S.L s * Real.exp (-(c₁ * S.L s ^ 2)) := by
  obtain ⟨C₀, C01, N₀, level⟩ := exists_level (half_pos hα)
  have G1 := one_le_cellConst
  have C00 : 0 < C₀ := zero_lt_one.trans_le C01
  set δ := min (α / 4) (1 / (4 * cellConst)) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨27 * C₀ / 8, by positivity, ?_⟩
  have ev : ∀ᶠ L in atTop, Real.exp (-(c₁ * L ^ 2)) ≤ δ := by
    have t : Tendsto (fun L : ℝ => Real.exp (-(c₁ * L ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc)
    exact t.eventually_le_const δ0
  filter_upwards [big_cells, eventually_L ev, eventually_of_large (P := fun S => N₀ ≤ S.n) ⟨N₀, fun _ _ h => h⟩]
    with S hS hL hn s hi
  obtain ⟨hS, hc'⟩ := hS
  have m0 := hS.mu_pos s
  set e := Real.exp (-(c₁ * S.L s ^ 2)) with he
  have e0 : 0 < e := Real.exp_pos _
  have eδ : e ≤ δ := hL s
  have e1 : e ≤ α / 4 := eδ.trans (min_le_left _ _)
  have mi : α * S.mu s ≤ min s (1 - s) := hi
  have s01 : s ∈ Ioo (0 : ℝ) 1 := by
    have := mul_pos hα m0
    exact ⟨this.trans_le (mi.trans (min_le_left _ _)), by linarith [mi.trans (min_le_right _ _)]⟩
  have Gδ : cellConst * δ ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans G1)).trans_eq ?_
    have : cellConst ≠ 0 := by positivity
    field_simp
  have near : ∀ u ∈ Icc s (s + S.mu s * e), u ∈ Ioo (0 : ℝ) 1 ∧ S.Interior (α / 2) u ∧ S.mu u ≤ 5 / 4 * S.mu s ∧
      S.L u ≤ 3 / 2 * S.L s ∧ 2 / 3 * S.third s ≤ S.third u := by
    intro u hu
    have d : |u - s| ≤ δ * S.mu s := by
      rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
      have h1 := mul_le_mul_of_nonneg_left eδ m0.le
      rw [mul_comm δ]
      linarith [hu.2]
    obtain ⟨a, b, -⟩ := hc'.small_change hS (Gδ.trans (by norm_num)) d
    have a' := (abs_le.1 a).2
    have b' := (abs_le.1 b).2
    have l0 := hS.L_pos s
    have mu' : S.mu u ≤ 5 / 4 * S.mu s := by
      have : S.mu u / S.mu s ≤ 5 / 4 := by linarith
      rwa [div_le_iff₀ m0] at this
    have L' : S.L u ≤ 3 / 2 * S.L s := by
      have : S.L u / S.L s ≤ 3 / 2 := by linarith
      rwa [div_le_iff₀ l0] at this
    have third' : 2 / 3 * S.third s ≤ S.third u := by
      have q1 := hS.third_pos s
      have q2 := hS.third_pos u
      have K0 := hS.K_pos
      rw [hS.L_eq, hS.L_eq, mul_div_assoc', div_le_div_iff₀ q2 q1] at L'
      have : S.K * (2 * S.third s) ≤ S.K * (3 * S.third u) := by linear_combination 2 * L'
      have := le_of_mul_le_mul_left this K0
      linarith
    have dm : u - s ≤ α / 4 * S.mu s := by
      have h1 := mul_le_mul_of_nonneg_left e1 m0.le
      rw [mul_comm (α / 4)]
      linarith [hu.2]
    have i' : α / 2 * S.mu u ≤ min u (1 - u) := by
      have h1 := mul_le_mul_of_nonneg_left mu' (half_pos hα).le
      have h2 := mi.trans (min_le_left _ _)
      have h3 := mi.trans (min_le_right _ _)
      have h4 := mul_pos hα m0
      refine le_min ?_ ?_
      · linarith [hu.1]
      · linarith
    refine ⟨?_, i', mu', L', third'⟩
    have p := mul_pos (half_pos hα) (hS.mu_pos u)
    exact ⟨p.trans_le (i'.trans (min_le_left _ _)), by linarith [i'.trans (min_le_right _ _)]⟩
  have le : s ≤ s + S.mu s * e := le_add_of_nonneg_right (mul_pos m0 e0).le
  obtain ⟨u01, ui, um, uL, -⟩ := near _ (right_mem_Icc.2 le)
  refine ⟨eδ, s01, le, u01, ui, um, uL, ?_⟩
  have q1 := hS.third_pos s
  have hT := hS.target
  set M := 27 * C₀ / (8 * S.third s ^ 3) with hM
  have mvt : ‖S.p.meas.quantile (s + S.mu s * e) - S.p.meas.quantile s‖ ≤ M * ‖s + S.mu s * e - s‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u => (lineDensity S.U (S.p.meas.quantile u))⁻¹)
      (fun u hu => (hT.hasDerivAt_quantile (near u hu).1).hasDerivWithinAt) (fun u hu => ?_) (convex_Icc _ _)
      (left_mem_Icc.2 le) (right_mem_Icc.2 le)
    obtain ⟨u1, ui', -, -, t'⟩ := near u hu
    have d0 := hT.density_pos (S.p.meas.quantile u)
    have l := (level S hS hn u u1 ui').2
    have c : (2 / 3 * S.third s) ^ 3 ≤ S.third u ^ 3 := by
      gcongr
    have k : 8 * S.third s ^ 3 ≤ 27 * C₀ * lineDensity S.U (S.p.meas.quantile u) := by
      linear_combination 27 * (c.trans l)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 d0), hM, inv_eq_one_div, div_le_div_iff₀ d0 (by positivity), one_mul]
    exact k
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos m0 e0)] at mvt
  rw [hS.quantile_P u01.1 u01.2, hS.quantile_P s01.1 s01.2, ← sub_div]
  have t0 := hS.tau_pos
  rw [div_le_iff₀ t0]
  refine (le_abs_self _).trans (mvt.trans_eq ?_)
  have n0 := hS.n_pos
  rw [hM, hS.mu_eq, hS.L_eq, RankData.K]
  field_simp

/-- **l. 14269–14280**: the ranks with `α μ(1) ≤ 1 - s ≤ 2 α μ(1)`: they lie in the last cell, and the upper averages exceed the quantiles by at most
`C L(1)`. `C₁` is the constant of (sc:globalupper) -/
theorem last_ranks : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ Γ : PTwo ℝ,
    Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ s : ℝ, α * S.mu 1 ≤ 1 - s → 1 - s ≤ 2 * α * S.mu 1 →
      S.cut (S.n - 1) ≤ s ∧ upAvg Γ.meas.quantile s - Γ.meas.quantile s ≤ C * (upAvg S.P.meas.quantile s - S.P.meas.quantile s) ∧
      upAvg S.P.meas.quantile s - S.P.meas.quantile s ≤ C * S.L 1 ∧ √(Real.log (C₁ / (1 - s))) ≤ C * S.L 1 ∧
      S.L 1 ≤ C * S.L s ∧ Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by
  have G1 := one_le_cellConst
  have G0 : 0 < cellConst := zero_lt_one.trans_le G1
  obtain ⟨Cg, Cg0, gauss⟩ := gaussian_excess
  obtain ⟨Cu, Cu0, upper⟩ := upper_excess
  refine ⟨1 / (2 * cellConst), by positivity, fun α hα hαle C₁ hC₁ => ?_⟩
  refine ⟨max Cg (max Cu (max (2 * cellConst) 1)), by positivity, ?_⟩
  set C := max Cg (max Cu (max (2 * cellConst) 1)) with hC
  have C1 : 1 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have C2 : 2 * cellConst ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have CC1 : 0 < α / cellConst ^ 2 := by positivity
  have small : ∀ᶠ x : ℝ in atTop, x ^ 3 * Real.exp (-x) ≤ α / cellConst ^ 2 :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually_le_const CC1
  have logn : ∀ᶠ x : ℝ in atTop, Real.log (C₁ * cellConst ^ 2 / α) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [big_cells, upper, tendsto_K.eventually_ge_atTop 1, tendsto_n.eventually logn,
    tendsto_inv_tau.eventually small, tendsto_inv_tau.eventually_ge_atTop 1] with S hS up hK hlog hτ hτ1 Γ hΓ s low high
  obtain ⟨hS, hc⟩ := hS
  have h3 := hS.three_le
  have n3 : (3 : ℝ) ≤ S.n := by exact_mod_cast h3
  have n0 := hS.n_pos
  have t0 := hS.tau_pos
  have m1 := hS.mu_pos 1
  have q0 := hS.third_pos 1
  -- the last cell
  have c1 : S.cut (S.n - 1) < 1 := hS.cut_lt_one (by omega)
  have mass : S.mu 1 ≤ cellConst * (1 - S.cut (S.n - 1)) := by
    have e : S.n - 1 + 1 = S.n := by omega
    have h := (hc.mass (S.n - 1) (by omega) 1 (by rw [e, hS.cut_n]; exact ⟨c1.le, le_rfl⟩)).1
    rw [e, hS.cut_n, inv_mul_le_iff₀ G0] at h
    exact h
  have scut : S.cut (S.n - 1) ≤ s := by
    have h1 : 2 * α * S.mu 1 ≤ 1 - S.cut (S.n - 1) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hαle two_pos.le) mass m1.le (by positivity)).trans_eq ?_
      field_simp
    linarith
  have s0 : 0 < s := (hS.cut_pos (by omega) (by omega)).trans_le scut
  have s1 : s < 1 := by
    have := mul_pos hα m1
    linarith
  have s01 : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, s1⟩
  have eL : S.L s = S.L 1 := by
    have e : S.third s = S.third 1 := by
      rw [RankData.third, RankData.third, hS.pos_high scut, hS.pos_high c1.le]
    rw [hS.L_eq, hS.L_eq, e]
  -- the orders of `q`
  have ends : S.n * S.third 1 ≤ cellConst * √(Real.log S.n) := hc.ends 1 (.inr c1.le)
  have low1 : √(Real.log S.n) ≤ cellConst * (S.n * S.third 1) := hc.low 1
  have one : 1 ≤ cellConst * (S.n * S.third 1) := hc.one_le_nq hS 1
  have sl1 : 1 ≤ √(Real.log S.n) := hc.one_le_log hS
  have logn0 : 0 ≤ Real.log S.n := Real.log_nonneg (by linarith)
  have L1 : (S.n : ℝ) ≤ cellConst * √(Real.log S.n) * S.L 1 := by
    have h1 : 1 / S.third 1 ≤ S.L 1 := by
      rw [hS.L_eq]
      gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [mul_one_div, le_div_iff₀ q0]
    exact ends
  have sqL : √(Real.log S.n) ≤ cellConst * S.L 1 := by
    have h1 : √(Real.log S.n) * √(Real.log S.n) ≤ √(Real.log S.n) * (cellConst * S.L 1) := by
      rw [Real.mul_self_sqrt logn0]
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans (L1.trans_eq ?_)
      ring
    exact le_of_mul_le_mul_left h1 (zero_lt_one.trans_le sl1)
  -- the mass above `s`
  have mass3 : α / (cellConst ^ 2 * S.n ^ 3) ≤ 1 - s := by
    refine le_trans ?_ low
    have h1 : 1 ≤ (cellConst * (S.n * S.third 1)) ^ 2 := one_le_pow₀ one
    rw [hS.mu_eq, mul_div_assoc', div_le_div_iff₀ (by positivity) n0]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ α * S.n from mul_nonneg hα.le n0.le)
    linear_combination h2
  have d0 : 0 < 1 - s := sub_pos.2 s1
  have C₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  have logb : √(Real.log (C₁ / (1 - s))) ≤ C * S.L 1 := by
    have h1 : C₁ / (1 - s) ≤ C₁ * cellConst ^ 2 / α * S.n ^ 3 := by
      refine (div_le_div_of_nonneg_left C₁0.le (by positivity) mass3).trans_eq ?_
      field_simp
    have h2 : Real.log (C₁ / (1 - s)) ≤ 4 * Real.log S.n := by
      refine (Real.log_le_log (div_pos C₁0 d0) h1).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    refine (Real.sqrt_le_sqrt h2).trans ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    refine (mul_le_mul_of_nonneg_left sqL two_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right C2 (hS.L_pos 1).le
  have tau : Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by
    set x := S.τ⁻¹ with hx
    have x0 : 0 < x := inv_pos.2 t0
    have e1 : 1 / S.τ ^ 30 = x ^ 30 := by rw [hx, inv_pow, one_div]
    have nx : (S.n : ℝ) ≤ x := by
      rw [hx, ← one_div, le_div_iff₀ t0]
      have h := hS.K_eq
      have := mul_le_mul_of_nonneg_right hK (mul_nonneg n0.le t0.le)
      rw [h, one_mul] at this
      exact this
    have h1 : Real.exp (-x) ≤ α / cellConst ^ 2 / x ^ 3 := by
      rw [le_div_iff₀ (pow_pos x0 3), mul_comm]
      exact hτ
    have h2 : α / cellConst ^ 2 / x ^ 3 ≤ α / (cellConst ^ 2 * S.n ^ 3) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hα.le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n0.le nx 3) (sq_nonneg _))
    rw [e1]
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) ((h1.trans h2).trans mass3)
    exact le_self_pow₀ hτ1 (by norm_num)
  have ue := up s scut s1
  have P0 : 0 ≤ upAvg S.P.meas.quantile s - S.P.meas.quantile s := by
    have I : IntervalIntegrable S.P.meas.quantile volume s 1 :=
      intervalIntegrable_quantile S.P ⟨s0.le, s1.le⟩ ⟨zero_le_one, le_rfl⟩
    have h : ∫ _ in s..1, S.P.meas.quantile s ≤ ∫ t in s..1, S.P.meas.quantile t :=
      intervalIntegral.integral_mono_on_of_le_Ioo s1.le (by simp) I fun t ht =>
        Measure.monotoneOn_quantile _ s01 ⟨s0.trans ht.1, ht.2⟩ ht.1.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have := mul_le_mul_of_nonneg_left h (inv_pos.2 d0).le
    rw [← mul_assoc, inv_mul_cancel₀ d0.ne', one_mul] at this
    rw [upAvg]
    linarith
  refine ⟨scut, ?_, ?_, logb, ?_, tau⟩
  · exact (gauss S hS Γ hΓ s s01).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0)
  · exact ue.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hS.L_pos 1).le)
  · rw [eL]
    exact le_mul_of_one_le_left (hS.L_pos 1).le C1

/-- **l. 14304–14311**: the change of the two quantile functions between `s` and `s' = s + μ(s) e^{-c₁ L(s)²}` -/
theorem shift_small {c₁ : ℝ} (hc : 0 < c₁) : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ Γ : PTwo ℝ,
    Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) → ∀ s : ℝ, S.Interior α s → 2 * α * S.mu 1 < 1 - s →
      let s' := s + S.mu s * Real.exp (-(c₁ * S.L s ^ 2))
      Γ.meas.quantile s' - Γ.meas.quantile s ≤ C * (S.P.meas.quantile s' - S.P.meas.quantile s) ∧
        S.P.meas.quantile s' - S.P.meas.quantile s ≤ C * S.L s * Real.exp (-(c₁ * S.L s ^ 2)) := by
  obtain ⟨Cg, Cg0, gauss⟩ := gaussian_increment_le
  refine ⟨1, one_pos, fun α hα _ => ?_⟩
  obtain ⟨C, C0, h⟩ := shift_ranks hα hc
  refine ⟨max C Cg, lt_max_of_lt_left C0, ?_⟩
  filter_upwards [h, big_valid] with S h hS Γ hΓ s hi _
  intro s'
  obtain ⟨-, s01, le, u01, -, -, -, P⟩ := h s hi
  have mono : 0 ≤ S.P.meas.quantile s' - S.P.meas.quantile s :=
    sub_nonneg.2 (Measure.monotoneOn_quantile _ s01 u01 le)
  refine ⟨(gauss S hS Γ hΓ s s01 s' u01 le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) mono),
    P.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hS.L_pos s).le) (Real.exp_pos _).le

/-- **l. 14282–14303**: the recursion for the quantiles, away from the top ranks -/
theorem coarse_step : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ s : ℝ, S.Interior α s →
      2 * α * S.mu 1 < 1 - s → let s' := s + S.mu s * Real.exp (-(c₁ * S.L s ^ 2))
        S.Interior α s' ∧ (out q ν h).quantile s ≤ (1 - h) * q.meas.quantile s' + h * S.P.meas.quantile s + C * S.L s := by
  have G1 := one_le_cellConst
  have G0 : 0 < cellConst := zero_lt_one.trans_le G1
  obtain ⟨c, Cs, c0, Cs0, spill⟩ := spill
  refine ⟨1 / (4 * cellConst), by positivity, fun α hα hαle => ?_⟩
  have αG : α * cellConst ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right hαle G0.le).trans_eq ?_
    field_simp
  have c20 : 0 < c / 2 := half_pos c0
  obtain ⟨Cq, Cq0, shift⟩ := shift_ranks hα c20
  obtain ⟨Cm, Cm0, Nm, means⟩ := interior_means hα
  refine ⟨c / 2, Cq + 2 * Cm + 1 + 2, c20, by positivity, fun a₀ C₀ R₀ ha₀ hR P₂ hP => ?_⟩
  -- the constant of the cross bound depends on `R₀`; its error `C/L` is at most one for large `K`
  obtain ⟨Cr, Cr0, cross⟩ := cross_bound_high hR hP
  set δ₁ := min (min (α / 16) (1 / (16 * cellConst))) (1 / (2 * Cs)) with hδ
  have δ0 : 0 < δ₁ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ev : ∀ᶠ L in atTop, Real.exp (-(c / 2 * L ^ 2)) ≤ δ₁ ∧ 1 ≤ L := by
    have t : Tendsto (fun L : ℝ => Real.exp (-(c / 2 * L ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop c20)
    exact (t.eventually_le_const δ0).and (eventually_ge_atTop 1)
  filter_upwards [big_cells, eventually_L ev, shift, spill a₀ C₀ R₀ ha₀ hR P₂ hP, cross a₀ C₀,
    interior_inRange ha₀ C₀ hα, eventually_L (eventually_ge_atTop Cr), eventually_of_large (P := fun S => Nm ≤ S.n) ⟨Nm, fun _ _ h => h⟩] with S hS hL sh sp cr ir Lr hn q ν ht hcl h hh s hi top s'
  obtain ⟨hS, hc⟩ := hS
  obtain ⟨-, s01, le, u01, ui2, um, uL, P⟩ := sh s hi
  have m0 := hS.mu_pos s
  set e := Real.exp (-(c / 2 * S.L s ^ 2)) with he
  have e0 : 0 < e := Real.exp_pos _
  have eδ : e ≤ δ₁ := (hL s).1
  have L1 : 1 ≤ S.L s := (hL s).2
  have e16 : e ≤ α / 16 := eδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have eG : cellConst * e ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left (eδ.trans ((min_le_left _ _).trans (min_le_right _ _))) G0.le).trans_eq ?_
    field_simp
  have es : Cs * e ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (eδ.trans (min_le_right _ _)) Cs0.le).trans_eq ?_
    field_simp
  -- `s'` is interior at the level `α`
  have d0 : 0 < 1 - s := sub_pos.2 s01.2
  have mi : α * S.mu s ≤ min s (1 - s) := hi
  have mus : S.mu s ≤ S.mu 1 + cellConst * (1 - s) := by
    have h := (abs_le.1 (hc.abs_mu_sub hS s 1)).2
    rw [abs_sub_comm, abs_of_pos d0] at h
    linarith
  have m1 := hS.mu_pos 1
  have s'i : S.Interior α s' := by
    have d : s' - s = S.mu s * e := add_sub_cancel_left _ _
    have dn : 0 ≤ s' - s := sub_nonneg.2 le
    have dle : s' - s ≤ (1 - s) / 8 := by
      have h1 : α * (S.mu s * e) ≤ α * ((1 - s) / 8) := by
        have a1 : α * S.mu s ≤ (1 / 2 + α * cellConst) * (1 - s) := by
          have h := mul_le_mul_of_nonneg_left mus hα.le
          linear_combination h + (1 / 2 : ℝ) * top.le
        have a2 : α * S.mu s ≤ 1 - s := by
          refine a1.trans (mul_le_of_le_one_left d0.le ?_)
          linarith
        have h2 := mul_le_mul a2 e16 e0.le d0.le
        have h3 : 0 ≤ α * (1 - s) := mul_nonneg hα.le d0.le
        linear_combination h2 + (1 / 16 : ℝ) * h3
      rw [d]
      exact le_of_mul_le_mul_left h1 hα
    have mus' : S.mu s' ≤ S.mu s + cellConst * (s' - s) := by
      have h := (abs_le.1 (hc.abs_mu_sub hS s' s)).2
      rw [abs_of_nonneg dn] at h
      linarith
    have slack : (1 - s) / 4 ≤ 1 - s - α * S.mu s := by
      have h := mul_le_mul_of_nonneg_left mus hα.le
      have h2 := mul_le_mul_of_nonneg_right αG d0.le
      linear_combination h + h2 + (1 / 2 : ℝ) * top.le
    have am := mul_le_mul_of_nonneg_left mus' hα.le
    have aG := mul_le_mul_of_nonneg_right αG dn
    refine le_min ?_ ?_
    · have h1 := mi.trans (min_le_left _ _)
      linear_combination am + aG + h1 + (3 / 4 : ℝ) * dn
    · linear_combination am + aG + slack + (5 / 4 : ℝ) * dle + (3 / 32 : ℝ) * d0.le
  refine ⟨s'i, ?_⟩
  set x' := q.meas.quantile s' with hx'
  have rk : IsRank q.meas x' s' := isRank_quantile u01
  have hh' : h ∈ Ioc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hh.1, hh.2⟩
  have l0 := hS.L_pos s
  have spl := sp q ν (1 / 2) le_rfl (.inr ht) hcl h hh' x' s' (S.L s) rk l0.le
  -- the mass of the ranks below `s'` which are sent above the level
  set y := mapH q ν h x' + h * S.L s with hy
  have first : volume.real {t ∈ Ioo 0 s' | y ≤ mapT q ν h (q.meas.quantile t)} ≤ s' - s := by
    refine (le_add_of_nonneg_right measureReal_nonneg).trans (spl.trans ?_)
    have e2 : Real.exp (-c * S.L s ^ 2) = e * e := by
      rw [he, ← Real.exp_add]
      congr 1
      ring
    have d : s' - s = S.mu s * e := add_sub_cancel_left _ _
    rw [e2, d]
    have h1 : Cs * S.mu s' * e ≤ S.mu s := by
      have a := mul_le_mul_of_nonneg_left um (mul_nonneg Cs0.le e0.le)
      have b := mul_le_mul_of_nonneg_right es m0.le
      have p := mul_pos m0 (show (0 : ℝ) < 1 by norm_num)
      linear_combination a + (5 / 4 : ℝ) * b + (3 / 8 : ℝ) * p.le
    have := mul_le_mul_of_nonneg_right h1 e0.le
    linear_combination this
  have quant : (out q ν h).quantile s ≤ y := by
    rw [Measure.quantile_le_iff _ s01.1 s01.2, cdf_eq_real, out_real q ν h measurableSet_Iic]
    set A := {t ∈ Ioo (0 : ℝ) s' | y ≤ mapT q ν h (q.meas.quantile t)} with hA
    have fin : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by simp
    have sub : Ioo 0 s' \ A ⊆ {t ∈ Ioo (0 : ℝ) 1 | mapT q ν h (q.meas.quantile t) ∈ Iic y} := by
      rintro t ⟨h1, h2⟩
      refine ⟨⟨h1.1, h1.2.trans u01.2⟩, le_of_lt (not_le.1 fun k => h2 ⟨h1, k⟩)⟩
    have m1 : volume.real (Ioo 0 s' \ A) ≤ volume.real {t ∈ Ioo (0 : ℝ) 1 | mapT q ν h (q.meas.quantile t) ∈ Iic y} :=
      measureReal_mono sub (measure_ne_top_of_subset (fun t ht => ht.1) fin)
    have m2 := le_measureReal_sdiff (μ := volume) (s₁ := Ioo (0 : ℝ) s') (s₂ := A)
      (measure_ne_top_of_subset (fun t (ht : t ∈ A) => ht.1) (by simp))
    rw [Real.volume_real_Ioo_of_le u01.1.le, sub_zero] at m2
    linarith
  -- the cross mean at `x'`
  have cm : condMean unitCoeff q ν x' ≤ S.P.meas.quantile s + (Cq + 2 * Cm + 1) * S.L s := by
    have h1 : condMean unitCoeff q ν x' ≤ S.A s' + 1 := by
      have hr : S.InRange ν x' := by
        exact ir q ν hcl x' s' rk s'i
      refine ((cr q ν ht hcl x' s' rk hr).1 u01.2).trans (add_le_add le_rfl ?_)
      exact div_le_one_of_le₀ (Lr s') (hS.L_pos s').le
    have h2 := ((means S hS hn s' s'i).1).2
    have h3 : S.P.meas.quantile s' - S.P.meas.quantile s ≤ Cq * S.L s := by
      refine P.trans (mul_le_of_le_one_right (mul_nonneg Cq0.le l0.le) ?_)
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg c20.le (sq_nonneg _)))
    have h4 : Cm * S.L s' ≤ 2 * Cm * S.L s := by
      have h := mul_le_mul_of_nonneg_left uL Cm0.le
      have p := mul_nonneg Cm0.le l0.le
      linear_combination h + (1 / 2 : ℝ) * p
    have h5 : (1 : ℝ) ≤ 1 * S.L s := by rwa [one_mul]
    linear_combination h1 + h2 + h3 + h4 + h5
  refine quant.trans ?_
  rw [hy, mapH]
  have h0 : 0 ≤ h := hh'.1.le
  have a := mul_le_mul_of_nonneg_left cm h0
  have p : 0 ≤ (1 - h) * S.L s := mul_nonneg (sub_nonneg.2 hh.2) l0.le
  have p2 : 0 ≤ (1 - h) * ((Cq + 2 * Cm + 1) * S.L s) := by
    have : 0 ≤ Cq + 2 * Cm + 1 := by positivity
    exact mul_nonneg (sub_nonneg.2 hh.2) (mul_nonneg this l0.le)
  have p3 : 0 ≤ (1 - h) * S.L s := p
  have q : 0 ≤ Cq + 2 * Cm + 1 := by positivity
  have p4 : 0 ≤ S.L s := l0.le
  linear_combination a + p2 + 2 * p3 + mul_nonneg h0 p4

end SGF.QuantileText
