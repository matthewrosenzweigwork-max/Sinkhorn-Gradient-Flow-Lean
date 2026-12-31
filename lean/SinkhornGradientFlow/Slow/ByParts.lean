module

public import SinkhornGradientFlow.Slow.CurveCalculus

/-! # An integral against a small function of bounded variation type (used for l. 18062–18076) -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

theorem abs_deriv_le_of_increment {N Ψ : ℝ → ℝ} {n p u : ℝ} (hN : HasDerivAt N n u) (hΨ : HasDerivAt Ψ p u) (h : ∀ᶠ x in 𝓝 u, |N x - N u| ≤ |Ψ x - Ψ u|) : |n| ≤ |p| := by
  have a : Tendsto (fun x => |slope N u x|) (𝓝[≠] u) (𝓝 |n|) := (hasDerivAt_iff_tendsto_slope.1 hN).abs
  have b : Tendsto (fun x => |slope Ψ u x|) (𝓝[≠] u) (𝓝 |p|) := (hasDerivAt_iff_tendsto_slope.1 hΨ).abs
  refine le_of_tendsto_of_tendsto a b (nhdsWithin_le_nhds (h.mono fun x hx => ?_))
  dsimp only
  rw [slope_def_field, slope_def_field, abs_div, abs_div]
  exact div_le_div_of_nonneg_right hx (abs_nonneg _)

/-- **l. 18062–18076**: integration by parts without a derivative of `N`; only the increments of `N` are bounded -/
theorem by_parts {N ψ g m : ℝ → ℝ} {b c K ε : ℝ} (hbc : b ≤ c) (iψ : IntervalIntegrable ψ volume b c) (ψ0 : ∀ u, 0 ≤ ψ u) (ig : IntervalIntegrable g volume b c)
    (hm : ∀ u ∈ Icc b c, m u = m b + ∫ v in b..u, g v) (bm : ∀ u ∈ Icc b c, |m u| ≤ ε) (bN : ∀ u ∈ Icc b c, |N u| ≤ K)
    (vN : ∀ x ∈ Icc b c, ∀ y ∈ Icc x c, |N y - N x| ≤ ∫ v in x..y, ψ v) :
    IntervalIntegrable (fun u => N u * g u) volume b c ∧ |∫ u in b..c, N u * g u| ≤ ε * (2 * K + ∫ v in b..c, ψ v) := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (bm b ⟨le_rfl, hbc⟩)
  set Ψ : ℝ → ℝ := fun u => ∫ v in b..u, ψ v with hΨ
  have sub : ∀ x ∈ Icc b c, ∀ y ∈ Icc x c, ∫ v in x..y, ψ v = Ψ y - Ψ x := fun x hx y hy => by
    have i1 : IntervalIntegrable ψ volume b x := iψ.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have i2 : IntervalIntegrable ψ volume b y := iψ.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le (hx.1.trans hy.1)]; exact Icc_subset_Icc_right hy.2)
    exact (intervalIntegral.integral_interval_sub_left i2 i1).symm
  have inc : ∀ x ∈ Icc b c, ∀ y ∈ Icc b c, |N x - N y| ≤ |Ψ x - Ψ y| := fun x hx y hy => by
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm (Ψ x)]
      exact (vN x hx y ⟨h, hy.2⟩).trans ((sub x hx y ⟨h, hy.2⟩).le.trans (le_abs_self _))
    · exact (vN y hy x ⟨h, hx.2⟩).trans ((sub y hy x ⟨h, hx.2⟩).le.trans (le_abs_self _))
  have acΨ : AbsolutelyContinuousOnInterval Ψ b c := ac_integral iψ
  have acN : AbsolutelyContinuousOnInterval N b c := ac_of_dist_le acΨ fun x hx y hy => by
    rw [uIcc_of_le hbc] at hx hy
    exact inc x hx y hy
  have acm : AbsolutelyContinuousOnInterval m b c := ac_of_dist_le (ac_integral ig) fun x hx y hy => by
    rw [uIcc_of_le hbc] at hx hy
    rw [hm x hx, hm y hy, dist_add_left]
  have dm := hasDerivAt_of_eq_integral hbc ig hm
  have dΨ := hasDerivAt_of_eq_integral (X := Ψ) hbc iψ fun u _ => by simp [hΨ]
  have h₁ : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  have h₂ : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]
  have e1 : ∀ᵐ u, u ∈ uIoc b c → N u * deriv m u = N u * g u := dm.mono fun u hu hi => by rw [(hu (uIoc_subset_uIcc hi)).deriv]
  have i1 : IntervalIntegrable (fun u => N u * g u) volume b c := ig.continuousOn_mul acN.continuousOn
  refine ⟨i1, ?_⟩
  have parts := acN.integral_mul_deriv_eq_deriv_mul acm
  rw [intervalIntegral.integral_congr_ae e1] at parts
  rw [parts]
  have dN : ∀ᵐ u, u ∈ Ioc b c → ‖deriv N u * m u‖ ≤ ε * ψ u := by
    filter_upwards [dΨ, acN.ae_differentiableAt, h₁, h₂] with u h1 h2 n1 n2 hu
    have hu' : u ∈ uIcc b c := by rw [uIcc_of_le hbc]; exact ⟨hu.1.le, hu.2⟩
    have h3 := abs_deriv_le_of_increment (h2 hu').hasDerivAt (h1 hu') (by
      filter_upwards [Icc_mem_nhds hu.1 (lt_of_le_of_ne hu.2 n2)] with x hx using inc x hx u ⟨hu.1.le, hu.2⟩)
    rw [abs_of_nonneg (ψ0 u)] at h3
    rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (bm u ⟨hu.1.le, hu.2⟩) h3 (abs_nonneg _) ε0
  have h4 : |∫ u in b..c, deriv N u * m u| ≤ ε * ∫ v in b..c, ψ v := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hbc dN (iψ.const_mul ε)
  have h5 : |N c * m c| ≤ ε * K := by
    rw [abs_mul, mul_comm]; exact mul_le_mul (bm c ⟨hbc, le_rfl⟩) (bN c ⟨hbc, le_rfl⟩) (abs_nonneg _) ε0
  have h6 : |N b * m b| ≤ ε * K := by
    rw [abs_mul, mul_comm]; exact mul_le_mul (bm b ⟨le_rfl, hbc⟩) (bN b ⟨le_rfl, hbc⟩) (abs_nonneg _) ε0
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith

end SGF.SlowText
