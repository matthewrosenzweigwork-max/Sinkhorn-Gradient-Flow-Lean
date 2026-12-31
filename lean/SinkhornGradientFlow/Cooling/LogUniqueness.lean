module
public import SinkhornGradientFlow.Cooling.MeasurableField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Uniqueness with a logarithmic loss (l. 10560–10566) -/

@[expose] public section
open MeasureTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SGF.CoolStart

theorem hasDerivAt_neg_log_one_sub_log {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt (fun r => -Real.log (1 - Real.log r)) (1 / (r * (1 + |Real.log r|))) r := by
  have hl : Real.log r < 0 := Real.log_neg h0 h1
  have h := (((Real.hasDerivAt_log h0.ne').const_sub 1).log (by linarith : 1 - Real.log r ≠ 0)).neg
  refine h.congr_deriv ?_
  rw [abs_of_neg hl]
  have : 1 + -Real.log r ≠ 0 := by linarith
  have : 1 - Real.log r ≠ 0 := by linarith
  field_simp
  ring

theorem tendsto_integral_log {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Tendsto (fun η : ℝ => ∫ r in η..α, 1 / (r * (1 + |Real.log r|))) (𝓝[>] 0) atTop := by
  have h2 : Tendsto (fun η : ℝ => Real.log (1 - Real.log η) - Real.log (1 - Real.log α)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp ?_)
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h0] with η hη
  have hs : uIcc η α ⊆ Ioo 0 1 := by
    rw [uIcc_of_le hη.2.le]; exact fun x hx => ⟨hη.1.trans_le hx.1, hx.2.trans_lt h1⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_neg_log_one_sub_log (hs hx).1 (hs hx).2)]
  · ring
  · refine ContinuousOn.intervalIntegrable fun x hx => ContinuousAt.continuousWithinAt ?_
    have hx0 : x ≠ 0 := (hs hx).1.ne'
    have : x * (1 + |Real.log x|) ≠ 0 := mul_ne_zero hx0 (by positivity)
    exact continuousAt_const.div (continuousAt_id.mul (continuousAt_const.add (Real.continuousAt_log hx0).abs)) this

/-- one step of the iteration -/
theorem eq_zero_step {T c C s : ℝ} {K : ℝ≥0} {u : ℝ → ℝ} (hc : 0 < c) (hC : 0 < C) (h0 : ∀ t, 0 ≤ u t) (hs : 0 ≤ s) (hus : u s = 0)
    (hK : LipschitzOnWith K u (Icc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ R : ℝ, 0 ≤ R → deriv u t / 2 ≤ C * (R ^ 2 * u t + Real.exp (-c * R ^ 2)))
    {t : ℝ} (hst : s ≤ t) (htT : t ≤ T) (ht : t - s ≤ c / (4 * C)) : u t = 0 := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have hcu : ContinuousOn u (Icc s t) := hK.continuousOn.mono hsub
  have key (R : ℝ) (hR : 0 ≤ R) : u t ≤ 2 * C * T * Real.exp (-(c / 2) * R ^ 2) := by
    have hint : ∀ x ∈ Icc s t, u x ≤ 2 * C * (t - s) * Real.exp (-c * R ^ 2) + 2 * C * R ^ 2 * ∫ r in s..x, u r := by
      intro x hx
      have hsub' : Icc s x ⊆ Icc 0 T := (Icc_subset_Icc_right hx.2).trans hsub
      have ac : AbsolutelyContinuousOnInterval u s x :=
        (hK.mono (by rw [uIcc_of_le hx.1]; exact hsub')).absolutelyContinuousOnInterval
      have hui : IntervalIntegrable u volume s x := (hcu.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
      have e1 := ac.integral_deriv_eq_sub
      rw [hus, sub_zero] at e1
      rw [← e1]
      calc ∫ r in s..x, deriv u r ≤ ∫ r in s..x, (2 * C * Real.exp (-c * R ^ 2) + 2 * C * R ^ 2 * u r) := by
            refine intervalIntegral.integral_mono_ae_restrict hx.1 ac.intervalIntegrable_deriv
              (intervalIntegrable_const.add (hui.const_mul _)) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' h] with r hr
            have := hr R hR
            linarith
        _ = (x - s) * (2 * C * Real.exp (-c * R ^ 2)) + 2 * C * R ^ 2 * ∫ r in s..x, u r := by
            rw [intervalIntegral.integral_add intervalIntegrable_const (hui.const_mul _), intervalIntegral.integral_const,
              intervalIntegral.integral_const_mul, smul_eq_mul]
        _ ≤ _ := by
            have : (x - s) * (2 * C * Real.exp (-c * R ^ 2)) ≤ (t - s) * (2 * C * Real.exp (-c * R ^ 2)) := by
              gcongr
              exact hx.2
            linarith
    have h2 := le_mul_exp_of_le_add_mul_integral (φ := u) (hcu.integrableOn_compact isCompact_Icc) (by positivity)
      ((ae_restrict_mem measurableSet_Icc).mono hint) ⟨hst, le_rfl⟩ (hint t ⟨hst, le_rfl⟩)
    refine h2.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have h3 : 2 * C * R ^ 2 * (t - s) ≤ c / 2 * R ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at ht
      nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg R)]
    have h4 : t - s ≤ T := by linarith
    have h5 : 0 ≤ t - s := by linarith
    have hT0 : 0 ≤ T := h5.trans h4
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
  have hlim : Tendsto (fun R : ℝ => 2 * C * T * Real.exp (-(c / 2) * R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => -(c / 2) * R ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * C * T)
  exact le_antisymm (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono key)) (h0 t)

/-- **l. 10560–10566**: the integral diverges at zero, and a function with this inequality that starts at zero stays zero -/
theorem logarithmic_uniqueness :
    (∀ α : ℝ, 0 < α → α < 1 → Tendsto (fun η : ℝ => ∫ r in η..α, 1 / (r * (1 + |Real.log r|))) (𝓝[>] 0) atTop) ∧
    ∀ (T c C : ℝ) (K : ℝ≥0) (u : ℝ → ℝ), 0 < c → (∀ t, 0 ≤ u t) → u 0 = 0 → LipschitzOnWith K u (Icc 0 T) →
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ R : ℝ, 0 ≤ R → deriv u t / 2 ≤ C * (R ^ 2 * u t + Real.exp (-c * R ^ 2))) → ∀ t ∈ Icc 0 T, u t = 0 := by
  refine ⟨fun α h0 h1 => tendsto_integral_log h0 h1, fun T c C K u hc hu hu0 hK h t ht => ?_⟩
  set C' := |C| + 1 with hC'
  have hC0 : 0 < C' := by positivity
  have h' : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ R : ℝ, 0 ≤ R → deriv u t / 2 ≤ C' * (R ^ 2 * u t + Real.exp (-c * R ^ 2)) := by
    filter_upwards [h] with t ht R hR
    have : 0 ≤ R ^ 2 * u t + Real.exp (-c * R ^ 2) := add_nonneg (mul_nonneg (sq_nonneg _) (hu t)) (Real.exp_pos _).le
    exact (ht R hR).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) this)
  set τ := c / (4 * C') with hτ
  have hτ0 : 0 < τ := by positivity
  have hn (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n * τ → u t = 0 := by
    induction n with
    | zero => intro t ht h1; rw [Nat.cast_zero, zero_mul] at h1; rw [le_antisymm h1 ht.1, hu0]
    | succ n ih =>
      intro t ht h1
      push_cast at h1
      rcases le_total t (n * τ) with h2 | h2
      · exact ih t ht h2
      · have hs0 : 0 ≤ n * τ := by positivity
        exact eq_zero_step hc hC0 hu hs0 (ih _ ⟨hs0, h2.trans ht.2⟩ le_rfl) hK h' h2 ht.2 (by linarith)
  obtain ⟨n, hn'⟩ := exists_nat_ge (t / τ)
  exact hn n t ht ((div_le_iff₀ hτ0).1 hn')

end SGF.CoolStart
