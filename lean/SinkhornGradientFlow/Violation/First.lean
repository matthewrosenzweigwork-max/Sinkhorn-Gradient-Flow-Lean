module
public import SinkhornGradientFlow.Violation.Out
public import SinkhornGradientFlow.Admissible.Close
import SinkhornGradientFlow.Flow.IsometryFlow

/-! # The choice of a violation

Manuscript, Appendix B, lines 13931–13943, (sc:first), and the reflection of the hypotheses on the cross mean. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

theorem step_neg (q ν : PTwo ℝ) (h : ℝ) : step unitCoeff (negLaw ν) h (negLaw q) = negLaw (step unitCoeff ν h q) := step_mapIso negIso unitCoeff ν h q

theorem out_neg (q ν : PTwo ℝ) (h : ℝ) : out (negLaw q) (negLaw ν) h = (negLaw (step unitCoeff ν h q)).meas := by rw [out, step_neg]

theorem out_zero (q ν : PTwo ℝ) : out q ν 0 = q.meas := by
  have e : mapT q ν 0 = id := funext fun x => by rw [mapT_eq]; simp
  rw [out, step_eq_map, e, Measure.map_id]

theorem gaussianMomentLE_neg {a C : ℝ} {q : PTwo ℝ} (h : GaussianMomentLE a C q.meas) : GaussianMomentLE a C (negLaw q).meas := by
  rw [GaussianMomentLE] at h ⊢
  rw [negLaw_meas, lintegral_map (by fun_prop) measurable_neg]
  simpa only [norm_neg] using h

theorem deriv_condMean_neg {q ν : PTwo ℝ} (h : HasGaussianMoment ν.meas) (x : ℝ) :
    deriv (condMean unitCoeff (negLaw q) (negLaw ν)) x = deriv (condMean unitCoeff q ν) (-x) := by
  have e : condMean unitCoeff (negLaw q) (negLaw ν) = fun x => -condMean unitCoeff q ν (-x) := funext fun x => by
    rw [← condMean_neg (.inl h) (-x), neg_neg]
  rw [e, deriv.fun_neg, deriv_comp_neg, neg_neg]

namespace RankData

theorem CloseCross.neg {S S' : RankData} (hS : S.Valid) (h : S.IsReflection S') {a₀ C₀ : ℝ} {q ν : PTwo ℝ} (hc : S.CloseCross a₀ C₀ q ν) :
    S'.CloseCross a₀ C₀ (negLaw q) (negLaw ν) := by
  rcases hc with rfl | ⟨h1, h2, h3⟩
  · exact .inl (IsReflection.P_eq h).symm
  refine .inr ⟨hasGaussianMoment_neg h1, by rw [h.2.1]; exact gaussianMomentLE_neg h2, fun x hx y hy => ?_⟩
  rw [h.2.1] at hx hy ⊢
  have k := h3 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have e1 := condMean_neg (q := q) (.inl h1) (-x)
  have e2 := condMean_neg (q := q) (.inl hS.hasGaussianMoment) (-x)
  rw [neg_neg] at e1 e2
  rw [IsReflection.P_eq h, e1, e2, deriv_condMean_neg h1, deriv_condMean_neg hS.hasGaussianMoment, neg_sub_neg, abs_sub_comm]
  exact k

/-- a rank beyond the last cut has `F = 1`, so a violation starts before it -/
theorem Valid.lt_cut {S : RankData} (hS : S.Valid) {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) (h : S.F u < v) : u < S.cut (S.n - 1) := by
  by_contra hne
  rw [hS.F_eq_one (not_lt.1 hne) hu] at h
  linarith

/-- **lines 13931–13943, (sc:first)**, for `h ≤ 1/2` -/
theorem first_low {S : RankData} (hS : S.Valid) {b₀ : ℝ} {q : PTwo ℝ} (h : ¬ S.TestLow b₀ q.meas) :
    ∃ (S' : RankData) (q' : PTwo ℝ), S'.Valid ∧ ((S' = S ∧ q' = q) ∨ (S.IsReflection S' ∧ q' = negLaw q)) ∧
      ∃ a b u v : ℝ, a ≤ b ∧ b - a ≤ b₀ ∧ q'.meas.real (Iio a) ≤ u ∧ v ≤ q'.meas.real (Iic b) ∧ 0 ≤ u ∧ u < S'.cut (S'.n - 1) ∧
        0 < v - S'.F u ∧ v - S'.F u ≤ S'.mu u * S'.L u ^ (-10 : ℤ) := by
  have core {S : RankData} (hS : S.Valid) {q : PTwo ℝ} {a b u v : ℝ} (hu : q.meas.real (Iio a) ≤ u) (huv : u < v) (hv : v ≤ q.meas.real (Iic b))
      (hF : S.F u < v) : ∃ v', v' ≤ q.meas.real (Iic b) ∧ 0 ≤ u ∧ u < S.cut (S.n - 1) ∧ 0 < v' - S.F u ∧ v' - S.F u ≤ S.mu u * S.L u ^ (-10 : ℤ) := by
    have p : 0 < S.mu u * S.L u ^ (-10 : ℤ) := mul_pos (hS.mu_pos u) (zpow_pos (hS.L_pos u) _)
    have v1 := hv.trans measureReal_le_one
    refine ⟨min v (S.F u + S.mu u * S.L u ^ (-10 : ℤ)), (min_le_left _ _).trans hv, measureReal_nonneg.trans hu, hS.lt_cut (huv.le.trans v1) v1 hF, ?_, ?_⟩
    · rw [sub_pos]; exact lt_min hF (by linarith)
    · linarith [min_le_right v (S.F u + S.mu u * S.L u ^ (-10 : ℤ))]
  rw [TestLow] at h
  push Not at h
  obtain ⟨a, b, u, v, hu, huv, hv, hab, hw, h⟩ := h
  rcases lt_or_ge (S.F u) v with hF | hF
  · obtain ⟨v', h1, h2, h3, h4, h5⟩ := core hS hu huv hv hF
    exact ⟨S, q, hS, .inl ⟨rfl, rfl⟩, a, b, u, v', hab, hw, hu, h1, h2, h3, h4, h5⟩
  · obtain ⟨S', hS', hr⟩ := hS.exists_reflection
    have u0 : 0 ≤ u := measureReal_nonneg.trans hu
    have v1 := hv.trans measureReal_le_one
    have hF' : S'.F (1 - v) < 1 - u := by
      have := hS.F_neg hS' hr (s := 1 - v) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at this
      linarith [h hF]
    obtain ⟨v', h1, h2, h3, h4, h5⟩ := core hS' (q := negLaw q) (a := -b) (b := -a) (u := 1 - v) (v := 1 - u) (by rw [negLaw_Iio]; linarith) (by linarith)
      (by rw [negLaw_Iic]; linarith) hF'
    exact ⟨S', negLaw q, hS', .inr ⟨hr, rfl⟩, -b, -a, 1 - v, v', by linarith, by linarith, by rw [negLaw_Iio]; linarith, h1, h2, h3, h4, h5⟩

/-- **lines 13931–13943, (sc:first)**, for `h > 1/2` -/
theorem first_high {S : RankData} (hS : S.Valid) {R₀ : ℝ} (_hR : 0 < R₀) (hR1 : R₀ ≤ 1) {P₂ : ℕ} {q : PTwo ℝ} (h : ¬ S.TestHigh R₀ P₂ q.meas) :
    ∃ (S' : RankData) (q' : PTwo ℝ), S'.Valid ∧ ((S' = S ∧ q' = q) ∨ (S.IsReflection S' ∧ q' = negLaw q)) ∧
      ∃ a b u v : ℝ, a ≤ b ∧ b - a ≤ R₀ * S'.L u ∧ q'.meas.real (Iio a) ≤ u ∧ v ≤ q'.meas.real (Iic b) ∧ 0 ≤ u ∧ u < S'.cut (S'.n - 1) ∧
        S'.mu u * S'.L u ^ (-(P₂ : ℤ)) * (b - a) < v - S'.F u ∧ v - S'.F u ≤ 2 * S'.mu u * S'.L u ^ (1 - (P₂ : ℤ)) := by
  have core {S : RankData} (hS : S.Valid) {q : PTwo ℝ} {a b u v : ℝ} (hu : q.meas.real (Iio a) ≤ u) (huv : u < v) (hv : v ≤ q.meas.real (Iic b)) (hab : a ≤ b)
      (hw : b - a ≤ R₀ * S.L u) (hF : S.F u + S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v) : ∃ v', v' ≤ q.meas.real (Iic b) ∧ 0 ≤ u ∧ u < S.cut (S.n - 1) ∧
        S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v' - S.F u ∧ v' - S.F u ≤ 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ)) := by
    have l0 := hS.L_pos u
    have p : 0 < S.mu u * S.L u ^ (-(P₂ : ℤ)) := mul_pos (hS.mu_pos u) (zpow_pos l0 _)
    have v1 := hv.trans measureReal_le_one
    have e : S.L u ^ (1 - (P₂ : ℤ)) = S.L u * S.L u ^ (-(P₂ : ℤ)) := by rw [sub_eq_add_neg, zpow_add₀ l0.ne', zpow_one]
    have k1 : S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) ≤ S.mu u * S.L u ^ (-(P₂ : ℤ)) * S.L u := by
      gcongr; exact hw.trans (mul_le_of_le_one_left l0.le hR1)
    have k2 : 0 ≤ S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) := mul_nonneg p.le (by linarith)
    have k3 : 0 < S.mu u * S.L u ^ (-(P₂ : ℤ)) * S.L u := mul_pos p l0
    have k4 : 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ)) = 2 * (S.mu u * S.L u ^ (-(P₂ : ℤ)) * S.L u) := by rw [e]; ring
    refine ⟨min v (S.F u + 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ))), (min_le_left _ _).trans hv, measureReal_nonneg.trans hu, hS.lt_cut (huv.le.trans v1) v1 (by linarith), ?_, ?_⟩
    · rw [lt_sub_iff_add_lt']; exact lt_min hF (by linarith)
    · linarith [min_le_right v (S.F u + 2 * S.mu u * S.L u ^ (1 - (P₂ : ℤ)))]
  rw [TestHigh] at h
  push Not at h
  obtain ⟨a, b, u, v, hu, huv, hv, hab, h⟩ := h
  by_cases hF : b - a ≤ R₀ * S.L u ∧ S.F u + S.mu u * S.L u ^ (-(P₂ : ℤ)) * (b - a) < v
  · obtain ⟨v', h1, h2, h3, h4, h5⟩ := core hS hu huv hv hab hF.1 hF.2
    exact ⟨S, q, hS, .inl ⟨rfl, rfl⟩, a, b, u, v', hab, hF.1, hu, h1, h2, h3, h4, h5⟩
  · obtain ⟨hw, hF⟩ := h fun h1 => not_lt.1 fun h2 => hF ⟨h1, h2⟩
    obtain ⟨S', hS', hr⟩ := hS.exists_reflection
    have u0 : 0 ≤ u := measureReal_nonneg.trans hu
    have v1 := hv.trans measureReal_le_one
    have e1 := hS.L_neg hS' hr (1 - v)
    have e2 := hS.mu_neg hS' hr (1 - v)
    rw [sub_sub_cancel] at e1 e2
    have hF' : S'.F (1 - v) + S'.mu (1 - v) * S'.L (1 - v) ^ (-(P₂ : ℤ)) * (-a - -b) < 1 - u := by
      have := hS.F_neg hS' hr (s := 1 - v) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at this
      rw [e1, e2, show -a - -b = b - a by ring]
      linarith
    obtain ⟨v', h1, h2, h3, h4, h5⟩ := core hS' (q := negLaw q) (a := -b) (b := -a) (u := 1 - v) (v := 1 - u) (by rw [negLaw_Iio]; linarith) (by linarith)
      (by rw [negLaw_Iic]; linarith) (by linarith) (by rw [e1]; linarith) hF'
    exact ⟨S', negLaw q, hS', .inr ⟨hr, rfl⟩, -b, -a, 1 - v, v', by linarith, by rw [e1]; linarith, by rw [negLaw_Iio]; linarith, h1, h2, h3, h4, h5⟩

end RankData
end SGF
