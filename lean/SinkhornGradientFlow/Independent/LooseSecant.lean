module
public import SinkhornGradientFlow.Independent.LooseRow
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.DualPair
import SinkhornGradientFlow.Flow.RowCov

/-! # N300, l. 13493: the conditional standard deviation in the wider class

The proof of the `exists_secant` (RankEstimate/RowMoments.lean), with the facts on the rows from `row_tails`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText

/-- **l. 13248 and (sc:secant)**, l. 13272–13284; for the targets of the text: `exists_secant` -/
theorem loose_secant : ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ τ : ℝ, 0 < τ → ∀ q P : PTwo ℝ, IsRescaled τ p P →
    (∀ x, 0 < rowSd q P x ∧ HasDerivAt (condMean unitCoeff q P) (rowSd q P x ^ 2) x) ∧
    (∀ x, ∃ D, HasDerivAt (fun x => (rowSd q P x)⁻¹) D x ∧ |D| ≤ C) ∧
    (∀ x z, |(rowSd q P z)⁻¹ - (rowSd q P x)⁻¹| ≤ C * |z - x|) ∧
    ∀ x z, rowSd q P x ^ 2 * |z - x| / (1 + C * rowSd q P x * |z - x|) ≤ |condMean unitCoeff q P z - condMean unitCoeff q P x| := by
  obtain ⟨C, hC, H⟩ := exists_third_moment_bound
  refine ⟨C, by linarith, fun U p hU τ hτ q P hP => ?_⟩
  obtain ⟨hp', hW, hG'⟩ := hU.rescaled hτ hP
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q P
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl hG'
  have hp (x : ℝ) := h.isProbabilityMeasure_rowLaw hG x
  have e (x : ℝ) := h.rowSd_eq hG x
  have hv (x : ℝ) := (row_tails h hW hp' hG' x).2
  have p1 (x : ℝ) : 0 < rowSd q P x := by rw [e]; exact Real.sqrt_pos.2 (hv x)
  have p2 (x : ℝ) : HasDerivAt (condMean unitCoeff q P) (rowSd q P x ^ 2) x := by
    rw [e, Real.sq_sqrt (hv x).le]; exact (h.hasDerivAt_row hG x).2.1
  have p3 (x : ℝ) : ∃ D, HasDerivAt (fun x => (rowSd q P x)⁻¹) D x ∧ |D| ≤ C := by
    obtain ⟨h1, h2, h3⟩ := h.hasDerivAt_row hG x
    set s := √(variance id (rowLaw unitCoeff P g x)) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (hv x)
    have h4 := (h3.sqrt (hv x).ne').fun_inv hs0.ne'
    refine ⟨_, by simpa only [e] using h4, ?_⟩
    rw [← hs, abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * s), abs_of_pos (by positivity : 0 < s ^ 2)]
    obtain ⟨i3, b3⟩ := H _ (row_tails h hW hp' hG' x).1 h1 (hv x)
    rw [← h.condMean_eq, ← hs] at b3
    have h5 : |∫ y, (y - condMean unitCoeff q P x) ^ 3 ∂rowLaw unitCoeff P g x| ≤ C * s ^ 3 := by
      refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) b3)
      simp only [abs_pow]
    rw [div_div, div_le_iff₀ (by positivity)]
    refine h5.trans ?_
    have : C * (2 * s * s ^ 2) = 2 * (C * s ^ 3) := by ring
    have h6 : 0 ≤ C * s ^ 3 := by positivity
    linarith
  have p4 (x z : ℝ) : |(rowSd q P z)⁻¹ - (rowSd q P x)⁻¹| ≤ C * |z - x| := by
    choose D hD hDb using p3
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => (rowSd q P x)⁻¹) (f' := D) (s := univ) (C := C)
      (fun x _ => (hD x).hasDerivWithinAt) (fun x _ => hDb x) convex_univ (mem_univ x) (mem_univ z)
    simpa only [Real.norm_eq_abs] using this
  have hC0 : 0 ≤ C := by linarith
  refine ⟨fun x => ⟨p1 x, p2 x⟩, p3, p4, fun x z => ?_⟩
  rcases le_total x z with hxz | hxz
  · have := secant_aux hC0 p2 p1 (fun x z => by linarith [le_abs_self ((rowSd q P z)⁻¹ - (rowSd q P x)⁻¹), p4 x z]) x (sub_nonneg.2 hxz)
    rw [add_sub_cancel] at this
    rw [abs_of_nonneg (sub_nonneg.2 hxz)]
    exact this.trans (le_abs_self _)
  · have d' (y : ℝ) : HasDerivAt (fun y => -condMean unitCoeff q P (-y)) (rowSd q P (-y) ^ 2) y := by
      have := ((p2 (-y)).comp y (hasDerivAt_neg y)).neg
      refine this.congr_deriv (by ring)
    have := secant_aux (B := fun y => -condMean unitCoeff q P (-y)) (σ := fun y => rowSd q P (-y)) hC0 d' (fun y => p1 _) (fun x z => by
      have h1 := p4 (-x) (-z)
      rw [show -z - -x = -(z - x) by ring, abs_neg] at h1
      linarith [le_abs_self ((rowSd q P (-z))⁻¹ - (rowSd q P (-x))⁻¹)]) (-x) (sub_nonneg.2 hxz)
    simp only [neg_neg] at this
    rw [show -(-x + (x - z)) = z by ring] at this
    rw [abs_sub_comm z x, abs_of_nonneg (sub_nonneg.2 hxz), abs_sub_comm]
    refine this.trans (le_trans (le_of_eq (by ring)) (le_abs_self _))

end SGF.LimitText
