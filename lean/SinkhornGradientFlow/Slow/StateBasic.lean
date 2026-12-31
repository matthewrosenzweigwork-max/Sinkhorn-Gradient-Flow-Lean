module

public import SinkhornGradientFlow.Slow.Bregman
public import SinkhornGradientFlow.Slow.SiteRank
public import SinkhornGradientFlow.Slow.PolyLog

/-! # Proposition C.11: the region at one time: the size of the positions and of their moments (l. 17727–17728 and 17764) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

/-- the cutoff radius is large -/
theorem cut_large {Ccut : ℝ} (hC : 0 < Ccut) (K : ℝ) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t ∈ Ioo 0 t₀, K ≤ EndText.cutL Ccut t := by
  refine ⟨Real.exp (-(K / Ccut) ^ 2), Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)), fun t ht => ?_⟩
  have h1 : (K / Ccut) ^ 2 ≤ Real.log (1 / t) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log ht.1 ht.2
    rw [Real.log_exp] at this
    linarith
  have h2 : K / Ccut ≤ √(Real.log (1 / t)) := Real.le_sqrt_of_sq_le h1
  rw [div_le_iff₀ hC] at h2
  rw [EndText.cutL, mul_comm]
  exact h2

/-- the powers of a function bounded in `L^400` -/
theorem moment_of_norm400 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ℝ} (hH : Measurable H) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm H 400 P ≤ ENNReal.ofReal M) {j : ℕ} (hj : j ≤ 400) : Integrable (fun w => |H w| ^ j) P ∧ ∫ w, |H w| ^ j ∂P ≤ M ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · simp
  have h1 : eLpNorm H ((j : ℝ≥0) : ℝ≥0∞) P ≤ ENNReal.ofReal M := (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hj)).trans h
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := H) (μ := P) (p := (j : ℝ≥0)) (by exact_mod_cast j0.ne') hH.aestronglyMeasurable
  have h3 : ∫⁻ w, ENNReal.ofReal (|H w| ^ j) ∂P ≤ ENNReal.ofReal (M ^ j) := by
    rw [ENNReal.ofReal_pow hM]
    have e : ∀ w, ENNReal.ofReal (|H w| ^ j) = ‖H w‖ₑ ^ (((j : ℝ≥0) : ℝ)) := fun w => by
      rw [NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
    simp only [e]
    rw [← h2, NNReal.coe_natCast, ENNReal.rpow_natCast]
    exact pow_le_pow_left h1 j
  have m : AEStronglyMeasurable (fun w => |H w| ^ j) P := (hH.abs.pow_const j).aestronglyMeasurable
  have pos : 0 ≤ᵐ[P] fun w => |H w| ^ j := .of_forall fun w => pow_nonneg (abs_nonneg _) _
  have i : Integrable (fun w => |H w| ^ j) P := (lintegral_ofReal_ne_top_iff_integrable m pos).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i pos] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hM j)).1 h3

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

/-- the bound for the `L^400` norm -/
def top (D : Data J e e') : ℝ := max 1 (1 + D.top400)

theorem one_le_top : 1 ≤ D.top := le_max_left _ _

/-- a bound for the site pairs -/
def Kz (D : Data J e e') : ℝ := 1 + ∑ ij, ‖D.site ij‖

theorem one_le_Kz : 1 ≤ D.Kz := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_site_le (ij) : ‖D.site ij‖ ≤ D.Kz :=
  (Finset.single_le_sum (f := fun ij => ‖D.site ij‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ ij)).trans (le_add_of_nonneg_left zero_le_one)

section region

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space}

theorem IsLast.moment {H : Λ.Ω → ℝ} (h : IsLast Λ s cs Ccut t H) {j : ℕ} (hj : j ≤ 400) : Integrable (fun w => |H w| ^ j) Λ.P ∧ ∫ w, |H w| ^ j ∂Λ.P ≤ D.top ^ j :=
  moment_of_norm400 h.meas (zero_le_one.trans one_le_top) (h.norm400.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hj

/-- the cutoff constant is positive if there is a position in the region -/
theorem IsLast.cut_pos {H : Λ.Ω → ℝ} (h : IsLast Λ s cs Ccut t H) (hcs : 0 < cs) : 0 < Ccut := by
  classical
  by_contra c
  have hL : D.L Ccut t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (Real.sqrt_nonneg _)
  have h0 : ∀ᵐ w ∂Λ.P, H w = 0 := h.sup.mono fun w hw => abs_nonpos_iff.1 (hw.trans (by linarith))
  have mem : mkIx 0 2 ∈ s.idxR := s.mem_idxR.2 ⟨mem_orders.2 (by rw [degree_eq, zPart_mkIx, hPart_mkIx, map_zero]; norm_num), by rw [zPart_mkIx]; exact s.zero_mem, by rw [hPart_mkIx]; norm_num⟩
  have h1 := h.gram (Pi.single ⟨mkIx 0 2, mem⟩ 1)
  have h2 : ∫ w, Λ.colMap s H (Pi.single ⟨mkIx 0 2, mem⟩ 1) w ^ 2 ∂Λ.P = 0 := by
    refine integral_eq_zero_of_ae (h0.mono fun w hw => ?_)
    change (∑ γ, _) ^ 2 = 0
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (⟨mkIx 0 2, mem⟩ : s.idxR)) fun γ _ ne => by rw [Pi.single_eq_of_ne ne, zero_mul]]
    rw [Pi.single_eq_same, Space.col, Space.pos, dLast, lastCoord_at', hw, hPart_mkIx]
    norm_num
  rw [h2] at h1
  have h3 : ∑ γ, (Pi.single (⟨mkIx 0 2, mem⟩ : s.idxR) (1 : ℝ) : s.idxR → ℝ) γ ^ 2 = 1 := by
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (⟨mkIx 0 2, mem⟩ : s.idxR)) fun γ _ ne => by rw [Pi.single_eq_of_ne ne, zero_pow two_ne_zero], Pi.single_eq_same, one_pow]
  rw [h3] at h1
  linarith

/-- the positions of a state lie in the ball of radius `3L`, the blocks in a fixed ball -/
theorem state_ball (hcs : 0 < cs) (Ccut : ℝ) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t ∈ Ioo 0 t₀, ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    1 ≤ EndText.cutL Ccut t ∧ ∀ᵐ w ∂Λ.P, ‖Z.X w‖ ≤ 3 * D.L Ccut t ∧ ‖Z.zeta w‖ ≤ 1 ∧ ‖Z.zeta w‖ ≤ t ^ (17 / 4 : ℝ) ∧ ‖blocks (Z.X w)‖ ≤ D.Kz + 1 ∧ |Z.H w| ≤ 2 * D.L Ccut t := by
  by_cases hC : 0 < Ccut
  · obtain ⟨t₀, t0, t1, h⟩ := cut_large hC (D.Kz + 1)
    refine ⟨t₀, t0, t1, fun t ht Λ Z => ?_⟩
    have hL := h t ht
    have K1 := one_le_Kz (D := D)
    refine ⟨by linarith, ?_⟩
    filter_upwards [Z.block, Z.last.sup] with w h1 h2
    have h3 : ‖Z.zeta w‖ ≤ 1 := h1.trans (Real.rpow_le_one ht.1.le (ht.2.le.trans t1) (by norm_num))
    have h4 : ‖blocks (Z.X w)‖ ≤ D.Kz + 1 := by
      have e : blocks (Z.X w) = D.site (Λ.lab w).1 + Z.zeta w := by rw [State.zeta, add_sub_cancel]
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (norm_site_le _) h3)
    refine ⟨?_, h3, h1, h4, h2⟩
    have h5 := norm_le_blocks_add (Z.X w)
    change |lastCoord (Z.X w)| ≤ 2 * EndText.cutL Ccut t at h2
    change ‖Z.X w‖ ≤ 3 * EndText.cutL Ccut t
    linarith
  · exact ⟨1, one_pos, le_rfl, fun t _ Λ Z => absurd (Z.last.cut_pos hcs) hC⟩

theorem State.measZeta (Z : State s cs Ccut t Λ) : Measurable fun w => blocks (Z.X w) := continuous_blocks.measurable.comp Z.measX

theorem State.measH (Z : State s cs Ccut t Λ) : Measurable Z.H := continuous_lastCoord.measurable.comp Z.measX

/-- a function of the position with polynomial growth in the last coordinate -/
theorem State.integral_growth (Z : State s cs Ccut t Λ) {f : Λ.Ω → ℝ} (hf : AEStronglyMeasurable f Λ.P) {K : ℝ} {j : ℕ} (hj : j ≤ 400)
    (h : ∀ᵐ w ∂Λ.P, |f w| ≤ K * |Z.H w| ^ j) (hK : 0 ≤ K) : Integrable f Λ.P ∧ ∫ w, |f w| ∂Λ.P ≤ K * D.top ^ j := by
  have m := Z.last.moment hj
  have i : Integrable (fun w => K * |Z.H w| ^ j) Λ.P := m.1.const_mul K
  refine ⟨i.mono' hf (h.mono fun w hw => by rwa [Real.norm_eq_abs]), ?_⟩
  have i2 : Integrable f Λ.P := i.mono' hf (h.mono fun w hw => by rwa [Real.norm_eq_abs])
  refine (integral_mono_ae i2.abs i h).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left m.2 hK

end region

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 17727–17728 and 17764**: the moments of a state are bounded, uniformly in `t` and in the label space -/
theorem state_moments (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    (∀ α ∈ orders J e e' 1 49, |Λ.dRaw Z.X α| ≤ C) ∧ |Z.Q| ≤ C := by
  obtain ⟨t₀, t0, t1, hball⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨M, hM⟩ := D.moments_bounded (orders J e e' 1 49)
  set C := (D.Kz + 1) ^ 49 * D.top ^ 49 + M with hC
  obtain ⟨C', hC'⟩ := top_bounded (D := D) C
  refine ⟨max C C', t₀, t0, fun t ht ht₁ Λ Z => ?_⟩
  have K1 := one_le_Kz (D := D)
  have T1 := one_le_top (D := D)
  have b : ∀ α ∈ orders J e e' 1 49, |Λ.dRaw Z.X α| ≤ C := fun α hα => by
    have hd := (mem_orders.1 hα).2
    rw [degree_eq] at hd
    have h := Z.integral_growth (f := fun w => monomialAt α (Z.X w)) ((continuous_monomialAt α).measurable.comp Z.measX).aestronglyMeasurable (K := (D.Kz + 1) ^ 49) (j := hPart α) (by omega)
      ((hball t ht Λ Z).2.mono fun w hw => by
        rw [monomialAt_eq, abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) _)
        exact (abs_monomialAt_le _ fun i => (abs_apply_le _ i).trans hw.2.2.2.1).trans (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity)
    have h2 : D.top ^ hPart α ≤ D.top ^ 49 := pow_le_pow_right₀ T1 (by omega)
    have h3 := (hM t ⟨ht.1, ht₁⟩ α hα).2.2.2.1
    rw [Space.dRaw]
    refine (abs_sub _ _).trans (add_le_add ((abs_integral_le_integral_abs).trans (h.2.trans ?_)) h3)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact ⟨fun α hα => (b α hα).trans (le_max_left _ _), ((hC' t ⟨ht.1, ht₁⟩ _ b).1).trans (le_max_right _ _)⟩

end Data

end SGF.SlowText
