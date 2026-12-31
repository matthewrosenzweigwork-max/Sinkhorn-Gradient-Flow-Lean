module
public import SinkhornGradientFlow.Violation.SampleAverage
import SinkhornGradientFlow.Violation.CrossFar

/-! # The cross mean at the remaining positions in the right tail

Manuscript, Appendix B, lines 12509–12523. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 12509–12523**: the mass beyond `y/2` and the lower bound of the cross mean, for `R_τ ≤ y ≤ 4 b_*` -/
theorem cross_tail {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ,
      firstTime τ ≤ j → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → y ≤ 4 * b →
        (orbit ν q₀ h j).meas.real (Ioi (y / 2)) < P.meas.real (Ici (y / 8)) / 4 ∧ y / 9 ≤ condMean unitCoeff (orbit ν q₀ h j) ν y := by
  obtain ⟨t₁, t10, H⟩ := level_le (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz one_pos (κ := 1 / 8) (by norm_num)
  obtain ⟨Ct, Ct0, Ht⟩ := target_tail_log
  have _ := hξ
  obtain ⟨g₄, hg₄⟩ : ∃ g₄, g₄ = Real.log (4 * 1) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = g₄ + Ct := ⟨_, rfl⟩
  have l4 : 0 ≤ g₄ := by rw [hg₄]; exact Real.log_nonneg (by norm_num)
  have C₃0 : 0 < C₃ := by linarith
  obtain ⟨τ₀, τ₀0, ev⟩ := exists_threshold ((ev_small 1 one_pos).and ((ev_small (8 * z₀) one_pos).and (ev_small (288 * C₃) one_pos)))
  refine ⟨min t₁ τ₀, by positivity, fun τ τ0 hτ U p P q₀ ν M b hU hP T h hh j hj y hy hyb => ?_⟩
  simp only [le_min_iff] at hτ
  obtain ⟨p1, p2, p3⟩ := ev τ τ0 hτ.2
  have τ1 : τ ≤ 1 := by linarith
  -- the size of `y`
  have y2 : 1 / τ ^ 2 ≤ y := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one τ0.le τ1 (by norm_num))) hy
  have τy : 1 ≤ τ ^ 2 * y := by rwa [div_le_iff₀' (by positivity)] at y2
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have τy1 : 1 ≤ τ * (τ * y) := by linarith [show τ * (τ * y) = τ ^ 2 * y by ring]
  have h0 : z₀ ≤ τ * (y / 8) := by
    have : 8 * z₀ * τ * 1 ≤ τ * (τ * y) := by rw [mul_one]; linarith
    have k : 8 * z₀ ≤ τ * y := le_of_mul_le_mul_left (by linarith) τ0
    linarith
  have b0 : 0 < b := by linarith
  have h1 : y / 8 ≤ (1 - ξ₀) * b := by nlinarith
  have hz' : 1 / 8 / τ ^ 10 ≤ y / 8 := by rw [div_right_comm]; gcongr
  set u := P.meas.real (Ici (y / 8)) / 4 with hu
  obtain ⟨u1, u2⟩ := Ht U p P τ (y / 8) hU τ0 hP (by positivity)
  have u0 : 0 < u := by rw [hu]; positivity
  have first : (orbit ν q₀ h j).meas.real (Ioi (y / 2)) < u := by
    by_contra! hcon
    have := H τ τ0 hτ.1 U p P q₀ ν M b hU hP T h hh j hj (y / 8) h0 h1 hz' (y / 2) (hcon.trans (measureReal_mono Ioi_subset_Ici_self))
    linarith
  refine ⟨first, ?_⟩
  have hν : HasGaussianMoment ν.meas := hasGaussianMoment_of_le (by positivity) T.target
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff (orbit ν q₀ h j) ν
  obtain ⟨x, hx, k⟩ := exists_row hd hν (measurableSet_Ici (a := y / 8)) (v := 2 * u) (by have := (T.tail (y / 8) h0 h1).1; linarith) first (by linarith)
  rw [show 2 * u - u = u by ring] at k
  have k1 := tilt_lower hd hν (x := x) (y := y) (by linarith) u0 k
  refine le_trans ?_ k1
  have k2 := u2 1 one_pos
  rw [← hu, ← hg₄] at k2
  have k3 : Real.log (1 / u) ≤ C₃ * (1 + (τ * y) ^ 2) := by
    refine k2.trans ?_
    rw [hC₃]
    have : (τ * (y / 8)) ^ 2 ≤ (τ * y) ^ 2 := by gcongr; linarith
    have e : (g₄ + Ct) * (1 + (τ * y) ^ 2) = g₄ + Ct + g₄ * (τ * y) ^ 2 + Ct * (τ * y) ^ 2 := by ring
    rw [e]
    linarith [mul_nonneg l4 (sq_nonneg (τ * y)), mul_le_mul_of_nonneg_left this Ct0.le]
  have k4 : Real.log (1 / u) / (y - x) ≤ C₃ * (1 + (τ * y) ^ 2) / (y / 2) := by
    gcongr
    linarith
  have k5 : C₃ * (1 + (τ * y) ^ 2) / (y / 2) ≤ y / 72 := by
    rw [div_le_iff₀ (by positivity)]
    have m1 : 288 * C₃ * τ ^ 2 ≤ 1 := by nlinarith
    have m2 : 1 ≤ (τ * y) ^ 2 := by
      have : 1 ≤ τ * y := by nlinarith
      exact one_le_pow₀ this
    have m3 : C₃ * (1 + (τ * y) ^ 2) ≤ 2 * C₃ * τ ^ 2 * y ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right m1 (sq_nonneg y)]
  linarith

end RankData
end SGF
