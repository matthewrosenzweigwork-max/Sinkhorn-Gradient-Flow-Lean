module
public import SinkhornGradientFlow.Admissible.Maps
import SinkhornGradientFlow.Plans.BasePoint

/-! # N300: the update is analytic (manuscript, l. 13498–13499) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText

/-- **l. 13498–13499**: the update is analytic, for every target law with a Gaussian moment. For the conditional means alone this is the `analyticOnNhd_condMean` -/
theorem update_analytic (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) (h : ℝ) : AnalyticOnNhd ℝ (mapT q ν h) univ := by
  have h1 := analyticOnNhd_condMean unitCoeff (q := q) (.inl hν)
  have h2 := analyticOnNhd_condMean unitCoeff (q := q) (ν := q) (.inr rfl)
  have e : mapT q ν h = fun x => x + h * (condMean unitCoeff q ν x - condMean unitCoeff q q x) := by
    funext x; rw [mapT_eq]; rfl
  rw [e]
  exact fun x hx => analyticAt_id.add (analyticAt_const.mul ((h1 x hx).sub (h2 x hx)))

end SGF.LimitText
