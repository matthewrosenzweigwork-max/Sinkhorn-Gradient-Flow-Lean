module
public import SinkhornGradientFlow.Line.Tilted
public import SinkhornGradientFlow.Line.Separation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The zero of the separation velocity and its slope (equation `logslope`, lines 3594-3599)

For `w = 1/N` and `R²/ε = log N + a`: at fixed `a`, `s/(1-s)² → e^a`; for all large `N` the
velocity `F` has a zero `R_*` with `a ∈ [log 2 - 1, log 2 + 1]`; at any such zeros
`s → 1/2`, `s' ~ R_*/(3ε)` and `-F'(R_*) = R_*/(1-w) (s' + b'/2) ~ R_*²/(3ε) ~ (log N)/3`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real Polynomial
open scoped NNReal ContDiff
noncomputable section
namespace SGF.Line

variable {ε : Coeff}

/-- `s(R)` is smooth -/
lemma contDiff_selfProb {w : ℝ} (hw : 0 < w) (hw1 : w < 1) : ContDiff ℝ ∞ (selfProb ε w) := by
  have h := (contDiff_optimalTable_inner (V := ℝ) ε (siteW_pos hw hw1) (siteW_pos hw hw1)
    (sum_siteW w) (sum_siteW w)).1 0 0
  have hp : ContDiff ℝ ω fun R : ℝ => sitePos w R := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul contDiff_id
    · exact (contDiff_const.mul contDiff_id).neg
  exact (((h.comp (hp.prodMk hp)).div_const w).of_le le_top)

lemma one_sub_pos {w s : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hs : 0 < s) : 0 < 1 - 2 * w + w * s := by
  have := mul_pos hw hs
  linarith

/-- logarithmic differentiation of equation `ratio` -/
theorem hasDerivAt_selfProb {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (R : ℝ) :
    HasDerivAt (selfProb ε w) (deriv (selfProb ε w) R) R ∧
    deriv (selfProb ε w) R
        * (1 / selfProb ε w R + w / (1 - 2 * w + w * selfProb ε w R) + 2 / (1 - selfProb ε w R))
      = 2 * R / ε.1 := by
  have hw1 : w < 1 := by linarith
  have hd : HasDerivAt (selfProb ε w) (deriv (selfProb ε w) R) R :=
    (((contDiff_selfProb hw hw1).differentiable (by simp)) R).hasDerivAt
  refine ⟨hd, ?_⟩
  set s := selfProb ε w with hs
  have hm : ∀ r, s r ∈ Ioo (0 : ℝ) 1 := fun r => selfProb_mem hw hw1
  have e : ∀ r, log (s r) + log (1 - 2 * w + w * s r) - log w - 2 * log (1 - s r) = r ^ 2 / ε.1 := by
    intro r
    have h := congrArg log (selfProb_ratio (ε := ε) (R := r) hw hw1)
    rw [← hs, log_exp] at h
    have h0 := (hm r).1
    have h1 : 0 < 1 - s r := sub_pos.2 (hm r).2
    have h2 := one_sub_pos hw hw2 h0
    rw [log_div (mul_pos h0 h2).ne' (mul_pos hw (pow_pos h1 2)).ne', log_mul h0.ne' h2.ne',
      log_mul hw.ne' (pow_pos h1 2).ne', log_pow] at h
    rw [← h]; push_cast; ring
  have h0 := (hm R).1
  have h1 : 0 < 1 - s R := sub_pos.2 (hm R).2
  have h2 := one_sub_pos hw hw2 h0
  have hD := (((hd.log h0.ne').add (((hd.const_mul w).const_add (1 - 2 * w)).log h2.ne')).sub_const
    (log w)).sub (((hd.const_sub 1).log h1.ne').const_mul 2)
  have hR : HasDerivAt (fun r : ℝ => r ^ 2 / ε.1) (2 * R / ε.1) R := by
    simpa using (hasDerivAt_pow 2 R).div_const ε.1
  have hE := (hD.congr_of_eventuallyEq (f₁ := fun r => r ^ 2 / ε.1)
    (Eventually.of_forall fun r => (e r).symm)).unique hR
  rw [← hE]
  ring

/-- the derivative of `F` where `F` vanishes -/
lemma hasDerivAt_sepF {w R : ℝ} (hw : 0 < w) (hw1 : w < 1) (hR : 0 < R) (h0 : sepF ε w R = 0) :
    HasDerivAt (sepF ε w)
      (-(R / (1 - w) * (deriv (selfProb ε w) R + deriv (crossB ε w) R / 2))) R := by
  have h1w : 0 < 1 - w := sub_pos.2 hw1
  have hs : HasDerivAt (selfProb ε w) (deriv (selfProb ε w) R) R :=
    (((contDiff_selfProb hw hw1).differentiable (by simp)) R).hasDerivAt
  have hb : HasDerivAt (crossB ε w) (deriv (crossB ε w) R) R :=
    (hasDerivAt_crossB hw hw1 R).differentiableAt.hasDerivAt
  have hG : (1 - crossB ε w R) / 2 - selfProb ε w R + w = 0 :=
    (mul_eq_zero.1 h0).resolve_left (div_pos hR h1w).ne'
  have h := ((hasDerivAt_id R).div_const (1 - w)).mul
    ((((hb.const_sub 1).div_const 2).sub hs).add_const w)
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.sub_apply]
  rw [hG, mul_zero, zero_add]
  ring

lemma continuous_sepF {w : ℝ} (hw : 0 < w) (hw1 : w < 1) : Continuous (sepF ε w) := by
  have h1 : Continuous (crossB ε w) := continuous_iff_continuousAt.2 fun R =>
    (hasDerivAt_crossB hw hw1 R).continuousAt
  have h2 := (contDiff_selfProb (ε := ε) hw hw1).continuous
  exact (continuous_id.div_const _).mul
    ((((continuous_const.sub h1).div_const 2).sub h2).add continuous_const)

/-! ### `w = 1/N` -/

lemma tendsto_w : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_nat : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `R > 0` with `R²/ε = log N + a`, `a ∈ [log 2 - 1, log 2 + 1]` -/
def InWindow (ε : Coeff) (N : ℕ) (R : ℝ) : Prop :=
  0 < R ∧ R ^ 2 / ε.1 - log N ∈ Icc (log 2 - 1) (log 2 + 1)

/-- `R²/ε = log(1/w) + a` in the form used by the ratio -/
lemma ratio_at {N : ℕ} (hN : 2 ≤ N) {R a : ℝ} (h : R ^ 2 / ε.1 = log N + a) :
    let s := selfProb ε (N : ℝ)⁻¹ R
    s * (1 - 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * s) / (1 - s) ^ 2 = exp a := by
  intro s
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hr := selfProb_ratio (ε := ε) (R := R) hw hw1
  rw [h, exp_add, exp_log hN0] at hr
  have h1 : 0 < 1 - s := sub_pos.2 (selfProb_mem hw hw1).2
  change s * (1 - 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * s) / ((N : ℝ)⁻¹ * (1 - s) ^ 2) = N * exp a at hr
  rw [div_eq_iff (mul_pos hw (pow_pos h1 2)).ne'] at hr
  rw [div_eq_iff (pow_pos h1 2).ne', hr]
  field_simp

/-- for fixed `a`, `s/(1-s)² → e^a` -/
theorem tendsto_selfProb_fixed (ε : Coeff) (a : ℝ) :
    Tendsto (fun N : ℕ => selfProb ε (N : ℝ)⁻¹ (√(ε.1 * (log N + a)))
        / (1 - selfProb ε (N : ℝ)⁻¹ (√(ε.1 * (log N + a)))) ^ 2) atTop (𝓝 (exp a)) := by
  set s : ℕ → ℝ := fun N => selfProb ε (N : ℝ)⁻¹ (√(ε.1 * (log N + a))) with hs
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 0 ≤ log N + a :=
    (eventually_ge_atTop 2).and ((tendsto_atTop_add_const_right _ a tendsto_log_nat).eventually_ge_atTop 0)
  have hm : ∀ᶠ N : ℕ in atTop, s N ∈ Ioo (0 : ℝ) 1 := hev.mono fun N h =>
    selfProb_mem (inv_nat_mem h.1).1 (inv_nat_mem h.1).2
  have hden : Tendsto (fun N : ℕ => 1 - 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * s N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * s N) atTop (𝓝 0) := by
      refine squeeze_zero' (hm.mono fun N h => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) h.1.le)
        (hm.mono fun N h => ?_) tendsto_w
      exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg N)) h.2.le
    simpa using ((tendsto_w.const_mul 2).const_sub 1).add h1
  have h := (tendsto_const_nhds (x := exp a)).div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hev, hm, hden.eventually_const_lt one_pos] with N hN hsN hd
  have e : (√(ε.1 * (log N + a))) ^ 2 / ε.1 = log N + a := by
    rw [sq_sqrt (mul_nonneg ε.2.le hN.2), mul_div_cancel_left₀ _ ε.2.ne']
  have hr := ratio_at (ε := ε) hN.1 e
  change s N * (1 - 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * s N) / (1 - s N) ^ 2 = exp a at hr
  have h1 : (1 - s N) ^ 2 ≠ 0 := (pow_pos (sub_pos.2 hsN.2) 2).ne'
  change exp a / (1 - 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * s N) = s N / (1 - s N) ^ 2
  rw [← hr, div_right_comm, mul_div_cancel_right₀ _ hd.ne']

lemma log_two_bounds : 0.69 < log 2 ∧ log 2 < 0.7 :=
  ⟨lt_trans (by norm_num) log_two_gt_d9, log_two_lt_d9.trans (by norm_num)⟩

lemma eventually_crossB_small (ε : Coeff) : ∀ᶠ N : ℕ in atTop, ∀ R,
    0 < R → |R ^ 2 / ε.1 - log N| ≤ 2 → crossB ε (N : ℝ)⁻¹ R < 1 / 10 := by
  obtain ⟨C, hC, w₀, hw₀, h⟩ := crossB_estimates ε 2
  have h1 : Tendsto (fun N : ℕ => C * √((N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_w.sqrt).const_mul C
  filter_upwards [tendsto_w.eventually_lt_const hw₀, h1.eventually_lt_const (by norm_num : (0:ℝ) < 1/10),
    eventually_ge_atTop 2] with N hw hs hN R hR ha
  have h2 := h (N : ℝ)⁻¹ R (inv_nat_mem hN).1 hw hR (by rwa [one_div, inv_inv])
  exact h2.2.2.1.trans_lt hs

/-- for all large `N` there is a zero `R_*` of `F` in the window -/
theorem exists_zero_sepF (ε : Coeff) :
    ∀ᶠ N : ℕ in atTop, ∃ R, InWindow ε N R ∧ sepF ε (N : ℝ)⁻¹ R = 0 := by
  obtain ⟨l1, l2⟩ := log_two_bounds
  filter_upwards [eventually_crossB_small ε, eventually_ge_atTop 100] with N hb hN
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN2
  set w := (N : ℝ)⁻¹ with hwN
  have hw01 : w ≤ 0.01 := by
    rw [hwN]
    have : (100 : ℝ) ≤ N := by exact_mod_cast hN
    exact (inv_anti₀ (by norm_num) this).trans_eq (by norm_num)
  have hlog : 1 ≤ log N := by
    have h3 : exp 1 ≤ (N : ℝ) := by
      have : (100 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [exp_one_lt_d9]
    have := log_le_log (exp_pos 1) h3
    rwa [log_exp] at this
  set Rm := √(ε.1 * (log N + (log 2 - 1))) with hRm
  set Rp := √(ε.1 * (log N + (log 2 + 1))) with hRp
  have pm : 0 < log N + (log 2 - 1) := by linarith
  have pp : 0 < log N + (log 2 + 1) := by linarith
  have sm : ∀ t : ℝ, 0 ≤ log N + t → (√(ε.1 * (log N + t))) ^ 2 / ε.1 = log N + t := fun t ht => by
    rw [sq_sqrt (mul_nonneg ε.2.le ht), mul_div_cancel_left₀ _ ε.2.ne']
  have em := sm _ pm.le
  have ep := sm _ pp.le
  rw [← hRm] at em
  rw [← hRp] at ep
  have hRm0 : 0 < Rm := sqrt_pos.2 (mul_pos ε.2 pm)
  have hRp0 : 0 < Rp := sqrt_pos.2 (mul_pos ε.2 pp)
  have hle : Rm ≤ Rp := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) ε.2.le)
  have win : ∀ R ∈ Icc Rm Rp, InWindow ε N R := by
    intro R hR
    have hR0 : 0 < R := hRm0.trans_le hR.1
    have h1 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hRm0.le hR.1 2) ε.2.le
    have h2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hR0.le hR.2 2) ε.2.le
    rw [em] at h1
    rw [ep] at h2
    exact ⟨hR0, by linarith, by linarith⟩
  have absw : ∀ R, InWindow ε N R → |R ^ 2 / ε.1 - log N| ≤ 2 := by
    intro R h
    rw [abs_le]
    exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  -- the sign at the two ends
  have Gm : 0 < (1 - crossB ε w Rm) / 2 - selfProb ε w Rm + w := by
    have hr := ratio_at (ε := ε) hN2 em
    rw [← hwN] at hr
    set s := selfProb ε w Rm with hs
    have hsm := selfProb_mem (ε := ε) (R := Rm) hw hw1
    rw [← hs] at hsm
    have hbm := hb Rm hRm0 (absw _ (win _ ⟨le_rfl, hle⟩))
    have h45 : s < 0.45 := by
      by_contra hc
      push Not at hc
      have h1 : (1 - s) ^ 2 ≤ 0.3025 := by nlinarith [hsm.2]
      have h2 : 0 < (1 - s) ^ 2 := pow_pos (sub_pos.2 hsm.2) 2
      have h3 : 0.45 * 0.98 ≤ s * (1 - 2 * w + w * s) :=
        mul_le_mul hc (by nlinarith [mul_pos hw hsm.1]) (by norm_num) hsm.1.le
      have h4 : exp (log 2 - 1) < 0.74 := by
        rw [exp_sub, exp_log two_pos, div_lt_iff₀ (exp_pos _)]
        linarith [exp_one_gt_d9]
      rw [← hr, div_lt_iff₀ h2] at h4
      nlinarith
    linarith
  have Gp : (1 - crossB ε w Rp) / 2 - selfProb ε w Rp + w < 0 := by
    have hr := ratio_at (ε := ε) hN2 ep
    rw [← hwN] at hr
    set s := selfProb ε w Rp with hs
    have hsm := selfProb_mem (ε := ε) (R := Rp) hw hw1
    rw [← hs] at hsm
    have hb0 := crossB_nonneg (ε := ε) (R := Rp) hw
    have h55 : 0.55 < s := by
      by_contra hc
      push Not at hc
      have h1 : 0.2025 ≤ (1 - s) ^ 2 := by nlinarith
      have h2 : 0 < (1 - s) ^ 2 := pow_pos (sub_pos.2 hsm.2) 2
      have h3 : s * (1 - 2 * w + w * s) ≤ 0.55 * 1.0055 :=
        mul_le_mul hc (by nlinarith [mul_le_mul_of_nonneg_left hc hw.le])
          (one_sub_pos hw (by linarith) hsm.1).le (by norm_num)
      have h4 : 5.4 < exp (log 2 + 1) := by
        rw [exp_add, exp_log two_pos]
        linarith [exp_one_gt_d9]
      rw [← hr, lt_div_iff₀ h2] at h4
      nlinarith
    linarith
  have Fm : 0 < sepF ε w Rm := mul_pos (div_pos hRm0 (sub_pos.2 hw1)) Gm
  have Fp : sepF ε w Rp < 0 := mul_neg_of_pos_of_neg (div_pos hRp0 (sub_pos.2 hw1)) Gp
  obtain ⟨R, hR, h0⟩ := intermediate_value_Icc' hle (continuous_sepF (ε := ε) hw hw1).continuousOn
    ⟨Fp.le, Fm.le⟩
  exact ⟨R, win R hR, h0⟩

/-- **Equation `logslope` (line 3597).**  Along any choice of zeros of `F` in the window:
`s = (1-b)/2 + w → 1/2`, `s' ~ R/(3ε)`, `-F' = R/(1-w) (s' + b'/2) ~ R²/(3ε) ~ (log N)/3`. -/
theorem slope_at_zero (ε : Coeff) (R : ℕ → ℝ)
    (hR : ∀ᶠ N : ℕ in atTop, InWindow ε N (R N) ∧ sepF ε (N : ℝ)⁻¹ (R N) = 0) :
    (∀ᶠ N : ℕ in atTop, selfProb ε (N : ℝ)⁻¹ (R N)
        = (1 - crossB ε (N : ℝ)⁻¹ (R N)) / 2 + (N : ℝ)⁻¹ ∧
      -deriv (sepF ε (N : ℝ)⁻¹) (R N) = R N / (1 - (N : ℝ)⁻¹)
        * (deriv (selfProb ε (N : ℝ)⁻¹) (R N) + deriv (crossB ε (N : ℝ)⁻¹) (R N) / 2)) ∧
    Tendsto (fun N : ℕ => selfProb ε (N : ℝ)⁻¹ (R N)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun N : ℕ => deriv (selfProb ε (N : ℝ)⁻¹) (R N) / (R N / (3 * ε.1))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => -deriv (sepF ε (N : ℝ)⁻¹) (R N) / (R N ^ 2 / (3 * ε.1))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => -deriv (sepF ε (N : ℝ)⁻¹) (R N) / log N) atTop (𝓝 (1 / 3)) := by
  have hε := ε.2
  obtain ⟨l1, l2⟩ := log_two_bounds
  obtain ⟨C, hC, w₀, hw₀, hest⟩ := crossB_estimates ε 2
  have hε0 := ε.2.ne'
  -- the facts holding for all large N
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ InWindow ε N (R N) ∧ sepF ε (N : ℝ)⁻¹ (R N) = 0 ∧
      crossB ε (N : ℝ)⁻¹ (R N) ≤ C * √((N : ℝ)⁻¹) ∧
      |deriv (crossB ε (N : ℝ)⁻¹) (R N)| ≤ C * (1 + R N) * √((N : ℝ)⁻¹) := by
    filter_upwards [hR, tendsto_w.eventually_lt_const hw₀, eventually_ge_atTop 2] with N h hw hN
    have ha : |R N ^ 2 / ε.1 - log (1 / (N : ℝ)⁻¹)| ≤ 2 := by
      rw [one_div, inv_inv, abs_le]
      exact ⟨by linarith [h.1.2.1], by linarith [h.1.2.2]⟩
    have h2 := hest _ _ (inv_nat_mem hN).1 hw h.1.1 ha
    exact ⟨hN, h.1, h.2, h2.2.2.1, h2.2.2.2.2⟩
  have hsq : Tendsto (fun N : ℕ => √((N : ℝ)⁻¹)) atTop (𝓝 0) := by simpa using tendsto_w.sqrt
  have hb : Tendsto (fun N : ℕ => crossB ε (N : ℝ)⁻¹ (R N)) atTop (𝓝 0) := by
    refine squeeze_zero' (hev.mono fun N h => crossB_nonneg (inv_nat_mem h.1).1)
      (hev.mono fun N h => h.2.2.2.1) ?_
    simpa using hsq.const_mul C
  have hid : ∀ᶠ N : ℕ in atTop, selfProb ε (N : ℝ)⁻¹ (R N)
      = (1 - crossB ε (N : ℝ)⁻¹ (R N)) / 2 + (N : ℝ)⁻¹ := by
    filter_upwards [hev] with N h
    have h1 : 0 < 1 - (N : ℝ)⁻¹ := sub_pos.2 (inv_nat_mem h.1).2
    have h2 := (mul_eq_zero.1 h.2.2.1).resolve_left (div_pos h.2.1.1 h1).ne'
    linarith
  have hs : Tendsto (fun N : ℕ => selfProb ε (N : ℝ)⁻¹ (R N)) atTop (𝓝 (1 / 2)) := by
    have h := ((hb.const_sub 1).div_const 2).add tendsto_w
    rw [show ((1 : ℝ) - 0) / 2 + 0 = 1 / 2 by norm_num] at h
    exact h.congr' (hid.mono fun N h => h.symm)
  -- `R → ∞`
  have hRt : Tendsto R atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => √(ε.1 * (log N + -1))) atTop atTop :=
      tendsto_sqrt_atTop.comp ((tendsto_atTop_add_const_right _ _ tendsto_log_nat).const_mul_atTop hε)
    refine tendsto_atTop_mono' _ (hev.mono fun N h => ?_) h1
    refine (sqrt_le_left h.2.1.1.le).2 ?_
    have h2 : log N + -1 ≤ R N ^ 2 / ε.1 := by linarith [h.2.1.2.1]
    rw [le_div_iff₀ hε] at h2
    linarith
  -- the derivative of `s`
  set H : ℕ → ℝ := fun N => 1 / selfProb ε (N : ℝ)⁻¹ (R N)
    + (N : ℝ)⁻¹ / (1 - 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * selfProb ε (N : ℝ)⁻¹ (R N))
    + 2 / (1 - selfProb ε (N : ℝ)⁻¹ (R N)) with hH
  have hHt : Tendsto H atTop (𝓝 6) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div hs (by norm_num)
    have h2 : Tendsto (fun N : ℕ => 1 - 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * selfProb ε (N : ℝ)⁻¹ (R N))
        atTop (𝓝 (1 - 2 * 0 + 0 * (1 / 2))) := ((tendsto_w.const_mul 2).const_sub 1).add (tendsto_w.mul hs)
    have h3 := tendsto_w.div h2 (by norm_num)
    have h4 := (tendsto_const_nhds (x := (2 : ℝ))).div (hs.const_sub 1) (by norm_num)
    have h := (h1.add h3).add h4
    rw [show (1 : ℝ) / (1 / 2) + 0 / (1 - 2 * 0 + 0 * (1 / 2)) + 2 / (1 - 1 / 2) = 6 by norm_num] at h
    exact h
  have hw2 : ∀ N : ℕ, 2 ≤ N → (N : ℝ)⁻¹ ≤ 1 / 2 := fun N hN => by
    rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast hN)
  have hds : Tendsto (fun N : ℕ => deriv (selfProb ε (N : ℝ)⁻¹) (R N) / (R N / (3 * ε.1)))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (6 : ℝ))).div hHt (by norm_num)
    rw [div_self (by norm_num : (6 : ℝ) ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [hev, hHt.eventually_const_lt (by norm_num : (0 : ℝ) < 6)] with N hN hH0
    have h1 := (hasDerivAt_selfProb (ε := ε) (inv_nat_mem hN.1).1 (hw2 N hN.1) (R N)).2
    change deriv (selfProb ε (N : ℝ)⁻¹) (R N) * H N = 2 * R N / ε.1 at h1
    have h2 : deriv (selfProb ε (N : ℝ)⁻¹) (R N) = 2 * R N / ε.1 / H N := by
      rw [eq_div_iff hH0.ne', h1]
    have hR0 := hN.2.1.1.ne'
    have hH1 := hH0.ne'
    change 6 / H N = _
    rw [h2]
    field_simp
    ring
  have hFd : ∀ᶠ N : ℕ in atTop, -deriv (sepF ε (N : ℝ)⁻¹) (R N) = R N / (1 - (N : ℝ)⁻¹)
      * (deriv (selfProb ε (N : ℝ)⁻¹) (R N) + deriv (crossB ε (N : ℝ)⁻¹) (R N) / 2) := by
    filter_upwards [hev] with N h
    rw [(hasDerivAt_sepF (inv_nat_mem h.1).1 (inv_nat_mem h.1).2 h.2.1.1 h.2.2.1).deriv, neg_neg]
  have hbR : Tendsto (fun N : ℕ => deriv (crossB ε (N : ℝ)⁻¹) (R N) / R N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => 2 * C * √((N : ℝ)⁻¹)) ?_
      (by simpa using hsq.const_mul (2 * C))
    filter_upwards [hev, hRt.eventually_ge_atTop 1] with N h h1
    have hR0 := h.2.1.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    refine h.2.2.2.2.trans ?_
    have h2 : C * (1 + R N) ≤ 2 * C * R N := by nlinarith
    refine (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)).trans_eq ?_
    ring
  have hF2 : Tendsto (fun N : ℕ => -deriv (sepF ε (N : ℝ)⁻¹) (R N) / (R N ^ 2 / (3 * ε.1)))
      atTop (𝓝 1) := by
    have h := (hds.add (hbR.const_mul (3 * ε.1 / 2))).div (tendsto_w.const_sub 1) (by norm_num)
    rw [mul_zero, add_zero, sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [hev, hFd] with N hN h1
    have hR0 := hN.2.1.1.ne'
    have h2 : (1 - (N : ℝ)⁻¹) ≠ 0 := (sub_pos.2 (inv_nat_mem hN.1).2).ne'
    simp only [Pi.div_apply]
    rw [h1]
    field_simp
  refine ⟨hid.and hFd, hs, hds, hF2, ?_⟩
  have hRlog : Tendsto (fun N : ℕ => R N ^ 2 / (3 * ε.1) / log N) atTop (𝓝 (1 / 3)) := by
    have h0 : Tendsto (fun N : ℕ => (R N ^ 2 / ε.1 - log N) / log N) atTop (𝓝 0) := by
      have hb2 : Tendsto (fun N : ℕ => 2 / log N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_nat
      refine squeeze_zero_norm' ?_ hb2
      filter_upwards [hev, tendsto_log_nat.eventually_gt_atTop 0] with N h hl
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [h.2.1.2.1], by linarith [h.2.1.2.2]⟩) hl.le
    have h := (h0.const_add 1).div_const 3
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with N hl
    have := hl.ne'
    field_simp
    ring
  have h := hF2.mul hRlog
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hev] with N hN
  have hR0 := hN.2.1.1.ne'
  field_simp

end SGF.Line
