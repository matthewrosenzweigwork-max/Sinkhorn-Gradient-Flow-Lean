module
public import SinkhornGradientFlow.Admissible.Close
public import SinkhornGradientFlow.Admissible.Rescale

/-! # The secant bound for the cross mean of the update

Manuscript, Appendix B, lines 14009–14017. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem secant_mono {σ C d t : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hd : 0 ≤ d) (h : d ≤ t) : σ ^ 2 * d / (1 + C * σ * d) ≤ σ ^ 2 * t / (1 + C * σ * t) := by
  have ht := hd.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ σ ^ 2 * (t - d) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

/-- **lines 14009–14017**: the secant bound (sc:secant) and the derivative for `𝖢`; for samples at a position in `[-R_τ/2, R_τ/2]` -/
theorem cross_secant : ∃ Cσ : ℝ, 0 < Cσ ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ q ν : PTwo ℝ, CloseCross S a₀ C₀ q ν →
    ∀ x : ℝ, ν = S.P ∨ |x| ≤ 1 / S.τ ^ 10 / 2 → ∀ z : ℝ,
      (∀ d, 0 < d → d ≤ 1 → d ≤ |z - x| → rowSd q S.P x ^ 2 * d / (1 + Cσ * rowSd q S.P x * d) - 2 * Real.exp (-(1 / S.τ ^ 40)) ≤
        |condMean unitCoeff q ν z - condMean unitCoeff q ν x|) ∧
      (|z - x| ≤ 1 → |deriv (condMean unitCoeff q ν) z - rowSd q S.P z ^ 2| ≤ Real.exp (-(1 / S.τ ^ 40))) := by
  obtain ⟨C, hC, H⟩ := exists_secant
  refine ⟨C, hC, fun a₀ C₀ => ?_⟩
  filter_upwards [big_valid, tendsto_inv_tau.eventually_ge_atTop 2] with S hS hu q ν hcl x hx z
  have ht := hS.tau_pos
  obtain ⟨s1, -, -, s2⟩ := H (q := q) (P := S.P) (by positivity) (hS.target.isStronglyLogConcave ht hS.rescaled)
  have e0 := Real.exp_pos (-(1 / S.τ ^ 40))
  have hR : 2 ≤ 1 / S.τ ^ 10 := by
    rw [one_div, ← inv_pow]; exact hu.trans (le_self_pow₀ (by linarith) (by norm_num))
  have sx := (s1 x).1.le
  -- the population
  have pop (d : ℝ) (h0 : 0 < d) (hd : d ≤ |z - x|) : rowSd q S.P x ^ 2 * d / (1 + C * rowSd q S.P x * d) ≤
      |condMean unitCoeff q S.P z - condMean unitCoeff q S.P x| := (secant_mono sx hC.le h0.le hd).trans (s2 x z)
  rcases hcl with rfl | ⟨hν, -, hcl⟩
  · refine ⟨fun d h0 h1 hd => by linarith [pop d h0 hd], fun _ => ?_⟩
    rw [(s1 z).2.deriv, sub_self, abs_zero]; exact e0.le
  rcases hx with rfl | hx
  · refine ⟨fun d h0 h1 hd => by linarith [pop d h0 hd], fun _ => ?_⟩
    rw [(s1 z).2.deriv, sub_self, abs_zero]; exact e0.le
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have xm : x ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10) := ⟨by linarith, by linarith⟩
  refine ⟨fun d h0 h1 hd => ?_, fun hz => ?_⟩
  · have hm := condMean_monotone q hν
    -- the point at distance `d` on the side of `z`
    have near (y : ℝ) (hy : |y - x| = d) : rowSd q S.P x ^ 2 * d / (1 + C * rowSd q S.P x * d) - 2 * Real.exp (-(1 / S.τ ^ 40)) ≤
        |condMean unitCoeff q ν y - condMean unitCoeff q ν x| := by
      have k := s2 x y
      rw [hy] at k
      obtain ⟨y1, y2⟩ := abs_le.1 (hy.trans_le h1)
      have ym : y ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10) := ⟨by linarith, by linarith⟩
      have k1 := (le_add_of_nonneg_right (abs_nonneg _)).trans (hcl y ym y ym)
      have k2 := (le_add_of_nonneg_right (abs_nonneg _)).trans (hcl x xm x xm)
      have k3 : condMean unitCoeff q S.P y - condMean unitCoeff q S.P x = (condMean unitCoeff q ν y - condMean unitCoeff q ν x) -
          (condMean unitCoeff q ν y - condMean unitCoeff q S.P y) + (condMean unitCoeff q ν x - condMean unitCoeff q S.P x) := by ring
      rw [k3] at k
      have k4 := abs_add_le ((condMean unitCoeff q ν y - condMean unitCoeff q ν x) - (condMean unitCoeff q ν y - condMean unitCoeff q S.P y))
        (condMean unitCoeff q ν x - condMean unitCoeff q S.P x)
      have k5 := abs_sub (condMean unitCoeff q ν y - condMean unitCoeff q ν x) (condMean unitCoeff q ν y - condMean unitCoeff q S.P y)
      linarith
    rcases le_total x z with hxz | hxz
    · rw [abs_of_nonneg (by linarith)] at hd
      have k := near (x + d) (by rw [add_sub_cancel_left, abs_of_pos h0])
      have k1 := hm (by linarith : x ≤ x + d)
      have k2 := hm (by linarith : x + d ≤ z)
      rw [abs_of_nonneg (by linarith)] at k ⊢; linarith
    · rw [abs_of_nonpos (by linarith)] at hd
      have k := near (x - d) (by rw [show x - d - x = -d by ring, abs_neg, abs_of_pos h0])
      have k1 := hm (by linarith : x - d ≤ x)
      have k2 := hm (by linarith : z ≤ x - d)
      rw [abs_of_nonpos (by linarith)] at k ⊢; linarith
  · obtain ⟨z1, z2⟩ := abs_le.1 hz
    have zm : z ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10) := ⟨by linarith, by linarith⟩
    have k := (le_add_of_nonneg_left (abs_nonneg _)).trans (hcl z zm z zm)
    rwa [(s1 z).2.deriv] at k

end RankData
end SGF
