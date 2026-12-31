module
public import SinkhornGradientFlow.RankEstimate.Rows
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Flow.RowCov

/-! # The exchange inequality for all pairs, and the density of one row relative to another

Manuscript, lines 13224–13240: the inequality in (sc:swap), and the formula which gives the stochastic order of the rows. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {q P : PTwo ℝ} {f g : ℝ → ℝ}

/-- **(sc:swap)**, the inequality for `x' ≥ x + Δ` and all pairs `u ≥ v` -/
theorem IsDualPair.swap_le (h : IsDualPair unitCoeff q P f g) (hP : HasGaussianMoment P.meas ∨ P = q) {x x' Δ : ℝ} (hx : x + Δ ≤ x')
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) (h0 : ∀ u v, u < v → F (u, v) = 0) :
    ∫⁻ u, ∫⁻ v, F (u, v) ∂rowLaw unitCoeff P g x' ∂rowLaw unitCoeff P g x ≤
      ∫⁻ u, ∫⁻ v, F (u, v) * ENNReal.ofReal (Real.exp (-Δ * (u - v))) ∂rowLaw unitCoeff P g x ∂rowLaw unitCoeff P g x' := by
  rw [h.swap_rows hP x x' hF]
  refine lintegral_mono fun u => lintegral_mono fun v => ?_
  rcases lt_or_ge u v with huv | huv
  · rw [h0 u v huv, zero_mul, zero_mul]
  · refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    nlinarith

/-- **l. 13227–13234**: the density of `λ_{x'}` relative to `λ_x` is proportional to `e^{(x'-x)u}`, and the formula which gives
the stochastic order of the rows -/
theorem IsDualPair.row_tilt (h : IsDualPair unitCoeff q P f g) (hP : HasGaussianMoment P.meas ∨ P = q) {x x' : ℝ} (hx : x < x') :
    ∃ Z : ℝ, 0 < Z ∧
      let ρ : ℝ → ℝ := fun u => Real.exp ((x' - x) * u) / Z
      rowLaw unitCoeff P g x' = (rowLaw unitCoeff P g x).withDensity (fun u => ENNReal.ofReal (ρ u)) ∧
      ∀ t : ℝ, (rowLaw unitCoeff P g x').real (Ici t) - (rowLaw unitCoeff P g x).real (Ici t) =
          ∫ u in Ici t, (∫ v in Iio t, (ρ u - ρ v) ∂rowLaw unitCoeff P g x) ∂rowLaw unitCoeff P g x ∧
        0 ≤ ∫ u in Ici t, (∫ v in Iio t, (ρ u - ρ v) ∂rowLaw unitCoeff P g x) ∂rowLaw unitCoeff P g x := by
  obtain ⟨Z, hZ, e⟩ := h.rowLaw_line hP x
  obtain ⟨Z', hZ', e'⟩ := h.rowLaw_line hP x'
  have hg := h.measurable_right
  have p1 := h.isProbabilityMeasure_rowLaw hP x
  have p2 := h.isProbabilityMeasure_rowLaw hP x'
  refine ⟨Z' / Z, by positivity, ?_⟩
  intro ρ
  have hρ0 (u : ℝ) : 0 ≤ ρ u := by positivity
  have hρm : Measurable ρ := by fun_prop
  have hd : rowLaw unitCoeff P g x' = (rowLaw unitCoeff P g x).withDensity (fun u => ENNReal.ofReal (ρ u)) := by
    rw [e, e', ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 1; funext u
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have k : Real.exp (x' * u - g u) = Real.exp (x * u - g u) * Real.exp ((x' - x) * u) := by rw [← Real.exp_add]; congr 1; ring
    simp only [ρ]
    rw [k]; field_simp
  refine ⟨hd, fun t => ⟨?_, ?_⟩⟩
  · set lam := rowLaw unitCoeff P g x with hlam
    have hi : Integrable ρ lam := by
      refine (lintegral_ofReal_ne_top_iff_integrable hρm.aestronglyMeasurable (ae_of_all _ hρ0)).1 ?_
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hd]
      exact measure_ne_top _ _
    have hs {D : Set ℝ} (hD : MeasurableSet D) : ∫ u in D, ρ u ∂lam = (rowLaw unitCoeff P g x').real D := by
      rw [measureReal_def, hd, withDensity_apply _ hD, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ0) hρm.aestronglyMeasurable]
    have c (ν : Measure ℝ) [IsProbabilityMeasure ν] : ν.real (Iio t) = 1 - ν.real (Ici t) := by
      rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    have inner (u : ℝ) : ∫ v in Iio t, (ρ u - ρ v) ∂lam = lam.real (Iio t) * ρ u - (rowLaw unitCoeff P g x').real (Iio t) := by
      rw [integral_sub (integrable_const _) hi.integrableOn, setIntegral_const, smul_eq_mul, hs measurableSet_Iio]
    simp only [inner]
    rw [integral_sub (hi.const_mul _).integrableOn (integrable_const _), integral_const_mul, hs measurableSet_Ici, setIntegral_const, smul_eq_mul, c, c]
    ring
  · refine setIntegral_nonneg measurableSet_Ici fun u (hu : t ≤ u) => setIntegral_nonneg measurableSet_Iio fun v (hv : v < t) => ?_
    simp only [ρ]
    rw [sub_nonneg]
    have : 0 < x' - x := sub_pos.2 hx
    gcongr
    linarith

end SGF
