module
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.ClipVelocity
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Flow.CharacteristicFlow
import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Flow.LabelPlan
import Mathlib.Analysis.Calculus.MeanValue

/-! # The change of the velocity along one step, l. 18681–18695 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the two estimates of Lemma C.1 on one segment, and a bound of the velocity on a ball that is uniform over the laws -/
theorem exists_segment_error (C₀ : ℝ) {a : ℝ} (ha : 0 < a) (C₁ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t L : ℝ) (ε : Coeff), 0 < t → t ≤ 1 → √t * L ≤ 1 → ε.1 = t⁻¹ →
    ∀ pₛ : PTwo V, GaussianMomentLE a C₁ pₛ.meas →
      (∃ G : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : Lp V 2 P), ‖A‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) →
        ∀ x, ‖x‖ ≤ 2 * L → ‖velocity ε (lawOf A) pₛ x‖ ≤ G) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : Lp V 2 P),
        (∀ (p' : PTwo V) (X : Lp V 2 P), GaussianMomentLE a C₁ p'.meas → ‖X‖ + ‖A‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) → ∀ x, ‖x‖ ≤ 2 * L →
          ‖velocity ε (lawOf X) p' x - velocity ε (lawOf A) pₛ x‖ ≤ C * t ^ (-(1 / 4) : ℝ) * √(‖X - A‖ + dist p' pₛ)) ∧
        ∀ B : Lp V 2 P, ‖A‖ + ‖B‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) → ∀ x y, ‖x‖ ≤ 2 * L → ‖y‖ ≤ 2 * L →
          ‖velocity ε (lawOf A) pₛ x - velocity ε (lawOf B) pₛ y‖ ≤ C * ‖x - y‖ + C * t ^ (-(1 / 4) : ℝ) * √‖A - B‖ := by
  obtain ⟨C, H⟩ := exists_transfer_rows V C₀ ha C₁
  have bump : ∀ {t s : ℝ}, 0 < t → 0 ≤ s → C * t ^ (-(1 / 4) : ℝ) * s ≤ |C| * t ^ (-(1 / 4) : ℝ) * s := fun h0 hs =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg h0.le _)) hs
  refine ⟨|C|, abs_nonneg C, fun t L ε h0 h1 h2 hε pₛ hp => ⟨?_, fun Ω _ P _ A => ⟨fun p' X hp' hXA x hx => ?_, fun B hAB x y hx hy => ?_⟩⟩⟩
  · have hG : HasGaussianMoment pₛ.meas := GaussianMomentLE.hasGaussianMoment ha hp
    obtain ⟨q₀, hq₀⟩ := exists_law_of_memLp (V := V) (μ := Measure.dirac 0) (memLp_dirac (f := fun x : V => x) (by simp))
    obtain ⟨G, hG⟩ := exists_norm_velocity_le (S := Unit) (ε := fun _ => ε) (q := fun _ => q₀) continuous_const continuous_const hG isCompact_univ
    refine ⟨|C| * t ^ (-(1 / 4) : ℝ) * √(C₀ * t ^ (-(1 / 2) : ℝ)) + |G| * (1 + 2 * L), fun Ω _ P _ A hA x hx => ?_⟩
    have hl : lawOf (0 : Lp V 2 P) = q₀ := PTwo.ext_meas (by
      rw [lawOf_meas, hq₀, Measure.map_congr (Lp.coeFn_zero V 2 P)]
      change P.map (fun _ => (0 : V)) = _
      rw [Measure.map_const, measure_univ, one_smul])
    have h3 := (H t L ε h0 h1 h2 hε pₛ pₛ hp hp Ω P A 0 (by rwa [norm_zero, add_zero]) x hx).1
    rw [hl, sub_zero, dist_self, add_zero] at h3
    have h4 := hG () (mem_univ _) x
    have h5 : G * (1 + ‖x‖) ≤ |G| * (1 + 2 * L) := mul_le_mul (le_abs_self G) (by linarith) (by positivity) (abs_nonneg G)
    calc _ = ‖(velocity ε (lawOf A) pₛ x - velocity ε q₀ pₛ x) + velocity ε q₀ pₛ x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h3.trans ((bump h0 (Real.sqrt_nonneg _)).trans ?_)) (h4.trans h5))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg h0.le _))
  · exact (H t L ε h0 h1 h2 hε p' pₛ hp' hp Ω P X A hXA x hx).1.trans (bump h0 (Real.sqrt_nonneg _))
  · have h3 := (H t L ε h0 h1 h2 hε pₛ pₛ hp hp Ω P A B hAB y hy).1
    rw [dist_self, add_zero] at h3
    have h4 : ‖velocity ε (lawOf A) pₛ x - velocity ε (lawOf A) pₛ y‖ ≤ |C| * ‖x - y‖ := by
      have hd := fun z (hz : z ∈ Metric.closedBall (0 : V) (2 * L)) => (H t L ε h0 h1 h2 hε pₛ pₛ hp hp Ω P A B hAB z (by simpa using hz)).2
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => (hd z hz).1) (fun z hz => (hd z hz).2.trans (le_abs_self C)) (convex_closedBall _ _)
        (by simpa using hy) (by simpa using hx)
    calc _ = ‖(velocity ε (lawOf A) pₛ x - velocity ε (lawOf A) pₛ y) + (velocity ε (lawOf A) pₛ y - velocity ε (lawOf B) pₛ y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h4 (h3.trans (bump h0 (Real.sqrt_nonneg _))))

end SGF.EndText
