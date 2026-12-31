module

public import SinkhornGradientFlow.Independent.CoarseEvents
public import SinkhornGradientFlow.Independent.CoarseSamples
public import SinkhornGradientFlow.Independent.CoarseScales

/-! # The coarse bound for the quantiles before the first violation

Manuscript, Appendix B, lines 14218 to 14223 and 14269 to 14327, (sc:coarsequant). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.QuantileText
open SGF.RankData

/-- the upper bound of (sc:coarsequant), lines 14269 to 14327 -/
lemma coarse_upper : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ j : ℕ, (∀ i < j, S.TestHigh R₀ P₂ (orbit ν q₀ h i).meas) →
      ∀ s, S.Interior α s → (orbit ν q₀ h j).meas.quantile s - barX S Γ h j s ≤ C * S.L s := by
  have G1 := one_le_cellConst
  have G0 : 0 < cellConst := zero_lt_one.trans_le G1
  obtain ⟨α₁, α10, last⟩ := last_ranks
  obtain ⟨α₂, α20, stp⟩ := coarse_step
  obtain ⟨C₁, C11, global⟩ := global_upper
  refine ⟨min (min α₁ α₂) (1 / (2 * cellConst)), lt_min (lt_min α10 α20) (by positivity), fun α hα hαle => ?_⟩
  have h1 : α ≤ α₁ := hαle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : α ≤ α₂ := hαle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : α ≤ 1 / (2 * cellConst) := hαle.trans (min_le_right _ _)
  obtain ⟨Cl, Cl0, lastb⟩ := last α hα h1 C₁ C11
  obtain ⟨c₁, Cs, c10, Cs0, stepb⟩ := stp α hα h2
  obtain ⟨α₃, α30, small⟩ := shift_small (c₁ := c₁) c10
  obtain ⟨Ch, Ch0, shift⟩ := small (min α α₃) (lt_min hα α30) (min_le_right _ _)
  obtain ⟨Cr, Cr0, ranks⟩ := shift_ranks hα c10
  set Kh := (Ch + 1) * Ch with hKh
  have Kh0 : 0 ≤ Kh := mul_nonneg (by linarith) Ch0.le
  set CA := Cl ^ 2 + Cl + C₁ * Cl + 1 with hCA
  have C10 : 0 ≤ C₁ := zero_le_one.trans C11
  have CA0 : 0 < CA := by positivity
  set M := CA + 2 * Kh + 4 * Cs with hM
  have M0 : 0 < M := by positivity
  refine ⟨M, M0, fun a₀ C₀ R₀ ha₀ hR P₂ hP => ?_⟩
  -- the level of `shift_small` may be smaller than `α`
  obtain ⟨Ch', Ch'0, shift'⟩ := shift_ranks (lt_min hα α30) c10
  filter_upwards [lastb, stepb a₀ C₀ R₀ ha₀ hR P₂ hP, ranks, average_errors a₀ C₀, big_cells, tendsto_K.eventually_ge_atTop 1,
    tendsto_inv_tau.eventually_ge_atTop (max (cellConst ^ 2 / α) 1), eventually_L (eventually_ge_atTop (max 1 Ch)),
    shift] with S lS sS rS aS cS hK hτ hL shS Γ q₀ ν h hd
  obtain ⟨hS, hc⟩ := cS
  have n3 : (3 : ℝ) ≤ S.n := by exact_mod_cast hS.three_le
  have n0 := hS.n_pos
  have t0 := hS.tau_pos
  have h01 : h ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hd.step.1, hd.step.2⟩
  have hν : HasGaussianMoment ν.meas := by
    rcases hd.laws with ⟨-, rfl⟩ | ⟨hν, -⟩
    exacts [hS.hasGaussianMoment, hν]
  have m1 := hS.mu_pos 1
  have L1 : ∀ s, 1 ≤ S.L s := fun s => (le_max_left _ _).trans (hL s)
  -- the ranks near the top
  have caseA : ∀ j s, S.Interior α s → 1 - s ≤ 2 * α * S.mu 1 →
      (orbit ν q₀ h j).meas.quantile s - barX S Γ h j s ≤ M * S.L s := by
    intro j s hi top
    have hn3 := hS.three_le
    have c1 : S.cut (S.n - 1) < 1 := hS.cut_lt_one (by omega)
    have mass : S.mu 1 ≤ cellConst * (1 - S.cut (S.n - 1)) := by
      have e : S.n - 1 + 1 = S.n := by omega
      have h := (hc.mass (S.n - 1) (by omega) 1 (by rw [e, hS.cut_n]; exact ⟨c1.le, le_rfl⟩)).1
      rw [e, hS.cut_n, inv_mul_le_iff₀ G0] at h
      exact h
    have scut : S.cut (S.n - 1) ≤ s := by
      have h1 : 2 * α * S.mu 1 ≤ 1 - S.cut (S.n - 1) := by
        refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 two_pos.le) mass m1.le (by positivity)).trans_eq ?_
        field_simp
      linarith
    have e3 : S.third s = S.third 1 := by
      rw [RankData.third, RankData.third, hS.pos_high scut, hS.pos_high c1.le]
    have eμ : S.mu s = S.mu 1 := by rw [hS.mu_eq, hS.mu_eq, e3]
    have eL : S.L 1 = S.L s := by rw [hS.L_eq, hS.L_eq, e3]
    have low : α * S.mu 1 ≤ 1 - s := by
      rw [← eμ]
      exact hi.trans (min_le_right _ _)
    have s01 : s ∈ Ioo (0 : ℝ) 1 := by
      have := mul_pos hα (hS.mu_pos s)
      exact ⟨this.trans_le (hi.trans (min_le_left _ _)), by linarith [hi.trans (min_le_right _ _)]⟩
    obtain ⟨-, b1, b2, b3, -, b5⟩ := lS Γ hd.gauss s low top
    rw [eL] at b2 b3
    have G := global q₀ ν hν h h01 j s s01
    have E := aS Γ q₀ ν h hd s s01 b5
    have e1 : Real.exp (-(1 / (2 * S.τ ^ 40))) ≤ 1 := by
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
      positivity
    have d1 := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (E.trans e1))
    have d2 := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (E.trans e1))
    have E' : |upAvg q₀.meas.quantile s - upAvg Γ.meas.quantile s| + |upAvg ν.meas.quantile s - upAvg S.P.meas.quantile s| ≤ 1 :=
      E.trans e1
    have l0 : 0 ≤ (1 - h) ^ j := pow_nonneg (sub_nonneg.2 h01.2) _
    have l1 : (1 - h) ^ j ≤ 1 := pow_le_one₀ (sub_nonneg.2 h01.2) (by linarith [h01.1])
    have a1 := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg (upAvg ν.meas.quantile s - upAvg S.P.meas.quantile s)) |>.trans E')
    have a2 := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg (upAvg q₀.meas.quantile s - upAvg Γ.meas.quantile s)) |>.trans E')
    have L0 := (hS.L_pos s).le
    have P2 : upAvg S.P.meas.quantile s - S.P.meas.quantile s ≤ Cl * S.L s := b2
    have Γ2 : upAvg Γ.meas.quantile s - Γ.meas.quantile s ≤ Cl ^ 2 * S.L s := by
      refine b1.trans ?_
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left P2 Cl0.le
    have G2 : C₁ * √(Real.log (C₁ / (1 - s))) ≤ C₁ * Cl * S.L s := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left b3 C10
    have X : (orbit ν q₀ h j).meas.quantile s - barX S Γ h j s ≤ CA * S.L s := by
      rw [barX]
      set l := (1 - h) ^ j with hl
      have m1 := mul_le_mul_of_nonneg_left (show upAvg q₀.meas.quantile s ≤ Γ.meas.quantile s + Cl ^ 2 * S.L s + 1 by linarith) l0
      have m2 := mul_le_mul_of_nonneg_left (show upAvg ν.meas.quantile s ≤ S.P.meas.quantile s + Cl * S.L s + 1 by linarith)
        (sub_nonneg.2 l1)
      have m3 := mul_le_of_le_one_left (mul_nonneg (sq_nonneg Cl) L0) l1
      have m4 := mul_le_of_le_one_left (mul_nonneg Cl0.le L0) (show 1 - l ≤ 1 by linarith)
      have m5 := L1 s
      rw [hCA]
      linear_combination G + G2 + m1 + m2 + m3 + m4 + m5
    refine X.trans (mul_le_mul_of_nonneg_right ?_ L0)
    linarith
  intro j
  induction j with
  | zero =>
    intro _ s hi
    by_cases top : 1 - s ≤ 2 * α * S.mu 1
    · exact caseA 0 s hi top
    have L0 := (hS.L_pos s).le
    have MA : 1 ≤ M := by
      have : 1 ≤ CA := by
        rw [hCA]
        exact le_add_of_nonneg_left (by positivity)
      linarith
    have one : 1 ≤ M * S.L s := one_le_mul_of_one_le_of_one_le MA (L1 s)
    have e : barX S Γ h 0 s = Γ.meas.quantile s := by simp [barX]
    rw [e, show orbit ν q₀ h 0 = q₀ from rfl]
    rcases hd.laws with ⟨rfl, -⟩ | ⟨-, -, -, hq⟩
    · rw [sub_self]
      exact zero_le_one.trans one
    have τ1 : S.τ⁻¹ ≥ 1 := (le_max_right _ _).trans hτ
    have t1 : S.τ ≤ 1 := by
      have h := inv_anti₀ one_pos τ1
      rwa [inv_inv, inv_one] at h
    have tα : S.τ ≤ α / cellConst ^ 2 := by
      have h := inv_anti₀ (by positivity) ((le_max_left _ _).trans hτ)
      rwa [inv_inv, inv_div] at h
    have nt : (S.n : ℝ) * S.τ ≤ 1 := by
      have h := hS.K_eq
      have := mul_le_mul_of_nonneg_right hK (mul_nonneg n0.le t0.le)
      rwa [h, one_mul] at this
    have μlow : 1 ≤ cellConst ^ 2 * S.n ^ 3 * S.mu s := by
      have one := one_le_pow₀ (n := 2) (hc.one_le_nq hS s)
      refine one.trans_eq ?_
      rw [hS.mu_eq]
      field_simp
    have t5 : S.τ ^ 5 ≤ α * S.mu s := by
      have h1 : S.τ ^ 2 ≤ α / cellConst ^ 2 := (pow_le_of_le_one t0.le t1 two_ne_zero).trans tα
      have h2 : S.τ ^ 2 * cellConst ^ 2 ≤ α := (le_div_iff₀ (by positivity)).1 h1
      have h3 : (S.n * S.τ) ^ 3 ≤ 1 := pow_le_one₀ (mul_nonneg n0.le t0.le) nt
      have m0 := hS.mu_pos s
      calc S.τ ^ 5 ≤ S.τ ^ 5 * (cellConst ^ 2 * S.n ^ 3 * S.mu s) := le_mul_of_one_le_right (pow_nonneg t0.le _) μlow
        _ = (S.τ ^ 2 * cellConst ^ 2) * ((S.n * S.τ) ^ 3 * S.mu s) := by ring
        _ ≤ α * (1 * S.mu s) := mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 m0.le)
            (mul_nonneg (pow_nonneg (mul_nonneg n0.le t0.le) _) m0.le) hα.le
        _ = α * S.mu s := by rw [one_mul]
    have mem : s ∈ Icc (S.τ ^ 5) (1 - S.τ ^ 5) := by
      have a := t5.trans (hi.trans (min_le_left _ _))
      have b := t5.trans (hi.trans (min_le_right _ _))
      exact ⟨a, by linarith⟩
    refine (le_abs_self _).trans ((hq s mem).1.trans (le_trans ?_ one))
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
    positivity
  | succ j ih =>
    intro test s hi
    by_cases top : 1 - s ≤ 2 * α * S.mu 1
    · exact caseA (j + 1) s hi top
    push Not at top
    have IH := ih fun i hi' => test i (hi'.trans (Nat.lt_succ_self j))
    obtain ⟨s'i, q⟩ := sS (orbit ν q₀ h j) ν (test j (Nat.lt_succ_self j)) (hd.close j) h hd.step s hi top
    obtain ⟨-, s01, le, u01, -, -, uL, P⟩ := rS s hi
    set s' := s + S.mu s * Real.exp (-(c₁ * S.L s ^ 2)) with hs'
    have hi3 : S.Interior (min α α₃) s :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hS.mu_pos s).le) hi
    have top3 : 2 * min α α₃ * S.mu 1 < 1 - s :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le) m1.le) top
    have sh := shS Γ hd.gauss s hi3 top3
    change _ ∧ _ at sh
    obtain ⟨sΓ, sP⟩ := sh
    have X := IH s' s'i
    have e : orbit ν q₀ h (j + 1) = step unitCoeff ν h (orbit ν q₀ h j) := rfl
    have q' : (orbit ν q₀ h (j + 1)).meas.quantile s ≤ (1 - h) * (orbit ν q₀ h j).meas.quantile s'
        + h * S.P.meas.quantile s + Cs * S.L s := by
      rw [e]
      exact q
    have L0 := (hS.L_pos s).le
    have mono : 0 ≤ S.P.meas.quantile s' - S.P.meas.quantile s :=
      sub_nonneg.2 (Measure.monotoneOn_quantile _ s01 u01 le)
    have sP' : S.P.meas.quantile s' - S.P.meas.quantile s ≤ Ch * S.L s := by
      refine sP.trans (mul_le_of_le_one_right (mul_nonneg Ch0.le L0) ?_)
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg c10.le (sq_nonneg _)))
    have l0 : 0 ≤ (1 - h) ^ j := pow_nonneg (sub_nonneg.2 h01.2) _
    have l1 : (1 - h) ^ j ≤ 1 := pow_le_one₀ (sub_nonneg.2 h01.2) (by linarith [h01.1])
    have bar : barX S Γ h j s' ≤ barX S Γ h j s + Kh * S.L s := by
      rw [barX, barX]
      have m1 := mul_le_mul_of_nonneg_left sΓ l0
      have m2 := mul_le_of_le_one_left (mul_nonneg Ch0.le mono) l1
      have m3 := mul_le_of_le_one_left mono (show 1 - (1 - h) ^ j ≤ 1 by linarith)
      have m4 := mul_le_mul_of_nonneg_left sP' (show 0 ≤ Ch + 1 by linarith)
      rw [hKh]
      linear_combination m1 + m2 + m3 + m4
    have eb : barX S Γ h (j + 1) s = (1 - h) * barX S Γ h j s + h * S.P.meas.quantile s := by
      rw [barX, barX, pow_succ]
      ring
    have X' : (orbit ν q₀ h j).meas.quantile s' ≤ barX S Γ h j s + Kh * S.L s + M * (3 / 2 * S.L s) := by
      have := mul_le_mul_of_nonneg_left uL M0.le
      linarith
    have h0 : 0 ≤ 1 - h := sub_nonneg.2 h01.2
    have half : 1 - h ≤ 1 / 2 := by linarith [hd.step.1]
    have m1 := mul_le_mul_of_nonneg_left X' h0
    have m2 := mul_le_mul_of_nonneg_right half (show 0 ≤ (Kh + 3 / 2 * M) * S.L s from
      mul_nonneg (by positivity) L0)
    have m3 : (Kh / 2 + Cs + 3 / 4 * M) * S.L s ≤ M * S.L s := by
      refine mul_le_mul_of_nonneg_right ?_ L0
      linarith
    rw [eb]
    linear_combination q' + m1 + m2 + m3

/-- **l. 14218–14223 and 14269–14327, (sc:coarsequant)**: for every rank interior at level `α`. The bound at time `j` needs (sc:test) at the times before `j`
only. The constant depends on `α`, not on `R₀` -/
theorem coarse_quant : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (Γ q₀ ν : PTwo ℝ) (h : ℝ), Data S a₀ C₀ Γ q₀ ν h → ∀ j : ℕ, (∀ i < j, S.TestHigh R₀ P₂ (orbit ν q₀ h i).meas) →
      ∀ s, S.Interior α s → |(orbit ν q₀ h j).meas.quantile s - barX S Γ h j s| ≤ C * S.L s := by
  obtain ⟨α₀, α00, upper⟩ := coarse_upper
  have G1 := one_le_cellConst
  have G0 : 0 < cellConst := zero_lt_one.trans_le G1
  refine ⟨α₀, α00, fun α hα hαle => ?_⟩
  obtain ⟨C, C0, up⟩ := upper α hα hαle
  obtain ⟨C', C'0, lo⟩ := upper (α / 2) (half_pos hα) (by linarith)
  refine ⟨C + 2 * C', by positivity, fun a₀ C₀ R₀ ha₀ hR P₂ hP => ?_⟩
  set δ := min (α / 4) (1 / (4 * cellConst)) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have l := lo a₀ C₀ R₀ ha₀ hR P₂ hP
  filter_upwards [up a₀ C₀ R₀ ha₀ hR P₂ hP, big_reflect l, big_cells] with S uS lS cS Γ q₀ ν h hd j test s hi
  obtain ⟨hS, hc⟩ := cS
  obtain ⟨S', hS', hr⟩ := hS.exists_reflection
  have up1 := uS Γ q₀ ν h hd j test s hi
  have L0 := (hS.L_pos s).le
  have m0 := hS.mu_pos s
  have mi : α * S.mu s ≤ min s (1 - s) := hi
  have s01 : s ∈ Ioo (0 : ℝ) 1 := by
    have := mul_pos hα m0
    exact ⟨this.trans_le (mi.trans (min_le_left _ _)), by linarith [mi.trans (min_le_right _ _)]⟩
  obtain ⟨cΓ, nΓ, upΓ⟩ := gauss_quantile hS.tau_pos hd.gauss
  -- the quantile function of the target is continuous
  have cP : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt S.P.meas.quantile u := by
    intro u hu
    have h1 := (hS.target.hasDerivAt_quantile hu).continuousAt.div_const S.τ
    refine h1.congr ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    rw [hS.quantile_P hv.1 hv.2]
  have lower : barX S Γ h j s - 2 * C' * S.L s ≤ (orbit ν q₀ h j).meas.quantile s := by
    have lim : Tendsto (fun u => barX S Γ h j u - 2 * C' * S.L s) (𝓝[<] s) (𝓝 (barX S Γ h j s - 2 * C' * S.L s)) := by
      refine Tendsto.sub_const (ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds) _
      exact ((cΓ.continuousAt (Ioo_mem_nhds s01.1 s01.2)).const_mul _).add ((cP s s01).const_mul _)
    refine le_of_tendsto lim ?_
    have near : ∀ᶠ u in 𝓝[<] s, s - δ * S.mu s < u ∧ u < s := by
      have : s - δ * S.mu s < s := by linarith [mul_pos δ0 m0]
      filter_upwards [Ioo_mem_nhdsLT this] with u hu
      exact ⟨hu.1, hu.2⟩
    filter_upwards [near] with u hu
    have d : |u - s| ≤ δ * S.mu s := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2.le)]
      linarith [hu.1]
    have Gδ : cellConst * δ ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) G0.le).trans_eq ?_
      field_simp
    obtain ⟨a, b, -⟩ := hc.small_change hS (Gδ.trans (by norm_num)) d
    have mu' : S.mu u ≤ 5 / 4 * S.mu s := by
      have : S.mu u / S.mu s ≤ 5 / 4 := by linarith [(abs_le.1 a).2]
      rwa [div_le_iff₀ m0] at this
    have L' : S.L u ≤ 3 / 2 * S.L s := by
      have : S.L u / S.L s ≤ 3 / 2 := by linarith [(abs_le.1 b).2]
      rwa [div_le_iff₀ (hS.L_pos s)] at this
    have i' : S.Interior (α / 2) u := by
      have dm : s - u ≤ α / 4 * S.mu s := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_left (α / 4) (1 / (4 * cellConst))) m0.le
        rw [← hδ] at h1
        linarith [hu.1]
      have h1 := mul_le_mul_of_nonneg_left mu' (half_pos hα).le
      have h2 := mi.trans (min_le_left _ _)
      have h3 := mi.trans (min_le_right _ _)
      have h4 := mul_pos hα m0
      refine le_min ?_ ?_
      · linarith
      · linarith [hu.2]
    have u01 : u ∈ Ioo (0 : ℝ) 1 := by
      have p := mul_pos (half_pos hα) (hS.mu_pos u)
      exact ⟨p.trans_le (i'.trans (min_le_left _ _)), by linarith [i'.trans (min_le_right _ _)]⟩
    have r01 : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 u01.2, by linarith [u01.1]⟩
    have test' : ∀ i < j, S'.TestHigh R₀ P₂ (orbit (negLaw ν) (negLaw q₀) h i).meas := fun i hi' => by
      rw [orbit_neg]
      exact TestHigh.neg hS hS' hr (test i hi')
    have R := lS S' hS' hr Γ (negLaw q₀) (negLaw ν) h (data_neg hS hS' hr hd) j test' (1 - u) (Interior.neg hS hS' hr i')
    have e1 : (orbit (negLaw ν) (negLaw q₀) h j).meas.quantile (1 - u) = -(orbit ν q₀ h j).meas.upperQuantile u := by
      rw [orbit_neg, negLaw_quantile _ u01]
    have e2 : Γ.meas.quantile (1 - u) = -Γ.meas.quantile u := by
      have h := negLaw_quantile Γ u01
      rwa [nΓ, upΓ u u01] at h
    have e3 : S'.P.meas.quantile (1 - u) = -S.P.meas.quantile u := by
      rw [hr.P_eq, negLaw_quantile _ u01,
        Measure.upperQuantile_eq_quantile_of_continuousWithinAt _ (cP u u01).continuousWithinAt]
    have e4 : barX S' Γ h j (1 - u) = -barX S Γ h j u := by
      rw [barX, barX, e2, e3]
      ring
    have e5 : S'.L (1 - u) = S.L u := by rw [hS.L_neg hS' hr, sub_sub_cancel]
    rw [e1, e4, e5] at R
    have up2 := Measure.upperQuantile_le_quantile (orbit ν q₀ h j).meas u01.1 hu.2 s01.2
    have h1 := mul_le_mul_of_nonneg_left L' C'0.le
    have h2 := mul_nonneg C'0.le L0
    linarith
  have h1 := mul_nonneg C'0.le L0
  have h2 := mul_nonneg C0.le L0
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith
  · linarith

end SGF.QuantileText
