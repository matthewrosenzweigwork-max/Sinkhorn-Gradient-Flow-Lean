module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.RankEstimate.LogConcaveLine
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.Flow.RowCov

/-! # Rows on the line: stochastic order and exchange of outputs

Manuscript, Appendix B, lines 13225–13246 ((sc:swap) and the order of the rows). The target is arbitrary, also discrete. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {q ν : PTwo ℝ} {f g : ℝ → ℝ}

/-- the rows as densities with respect to the target -/
theorem IsDualPair.rowLaw_line (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : ℝ) :
    ∃ Z : ℝ, 0 < Z ∧ rowLaw unitCoeff ν g x = ν.meas.withDensity fun y => ENNReal.ofReal (Real.exp (x * y - g y) / Z) := by
  have hne : NeZero ν.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  refine ⟨_, integral_exp_pos (h.rowFinite hν x).1, ?_⟩
  rw [rowLaw, Measure.tilted]
  simp only [unitCoeff, div_one, RCLike.inner_apply, conj_trivial, mul_comm x]

/-- **(sc:swap)**: `λ_x(du) λ_{x'}(dv) = e^{-(x'-x)(u-v)} λ_x(dv) λ_{x'}(du)` -/
theorem IsDualPair.swap_rows (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x x' : ℝ)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, ∫⁻ v, F (u, v) ∂rowLaw unitCoeff ν g x' ∂rowLaw unitCoeff ν g x =
      ∫⁻ u, ∫⁻ v, F (u, v) * ENNReal.ofReal (Real.exp (-(x' - x) * (u - v))) ∂rowLaw unitCoeff ν g x ∂rowLaw unitCoeff ν g x' := by
  obtain ⟨Z, hZ, e⟩ := h.rowLaw_line hν x
  obtain ⟨Z', hZ', e'⟩ := h.rowLaw_line hν x'
  have hg := h.measurable_right
  have hw (x Z : ℝ) : Measurable fun y => ENNReal.ofReal (Real.exp (x * y - g y) / Z) := by fun_prop
  have hE : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(x' - x) * (z.1 - z.2))) := by fun_prop
  have one (x Z : ℝ) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
      ∫⁻ y, G y ∂ν.meas.withDensity (fun y => ENNReal.ofReal (Real.exp (x * y - g y) / Z)) =
        ∫⁻ y, ENNReal.ofReal (Real.exp (x * y - g y) / Z) * G y ∂ν.meas := lintegral_withDensity_eq_lintegral_mul _ (hw x Z) hG
  have m1 (x Z : ℝ) : Measurable fun u => ∫⁻ v, F (u, v) ∂ν.meas.withDensity (fun y => ENNReal.ofReal (Real.exp (x * y - g y) / Z)) :=
    hF.lintegral_prod_right'
  have m2 (a Z : ℝ) : Measurable fun u => ∫⁻ v, F (u, v) * ENNReal.ofReal (Real.exp (-(x' - x) * (u - v)))
      ∂ν.meas.withDensity (fun y => ENNReal.ofReal (Real.exp (a * y - g y) / Z)) := (hF.mul hE).lintegral_prod_right'
  rw [e, e', one _ _ _ (m1 _ _), one _ _ _ (m2 _ _)]
  refine lintegral_congr fun u => ?_
  rw [one _ _ _ (by fun_prop), one _ _ _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun v => ?_
  have k : ENNReal.ofReal (Real.exp (x * u - g u) / Z) * ENNReal.ofReal (Real.exp (x' * v - g v) / Z') =
      ENNReal.ofReal (Real.exp (x' * u - g u) / Z') * (ENNReal.ofReal (Real.exp (x * v - g v) / Z) *
        ENNReal.ofReal (Real.exp (-(x' - x) * (u - v)))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have k1 : Real.exp (x * u - g u) * Real.exp (x' * v - g v) =
        Real.exp (x' * u - g u) * Real.exp (x * v - g v) * Real.exp (-(x' - x) * (u - v)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [div_mul_div_comm, k1]
    field_simp
  rw [← mul_assoc, k]; ring

/-- the product of the masses of two sets -/
private theorem lintegral_indicators (a b : Measure ℝ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ u, ∫⁻ v, A.indicator (1 : ℝ → ℝ≥0∞) u * B.indicator (1 : ℝ → ℝ≥0∞) v ∂b ∂a = a A * b B := by
  have hmA : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hA
  have hmB : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  simp only [lintegral_const_mul _ hmB, lintegral_mul_const _ hmA, lintegral_indicator_one hA, lintegral_indicator_one hB]

private theorem measurable_indicators {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun z : ℝ × ℝ => (A.indicator (1 : ℝ → ℝ≥0∞) z.1) * (B.indicator (1 : ℝ → ℝ≥0∞) z.2) :=
  ((measurable_one.indicator hA).comp measurable_fst).mul ((measurable_one.indicator hB).comp measurable_snd)

/-- the exchange for two separated sets of outputs, `x' ≥ x + Δ` -/
theorem IsDualPair.swap_sets (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) {x x' Δ : ℝ}
    (hx : x + Δ ≤ x') {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {b : ℝ} (hAb : A ⊆ Ici b) (hBb : B ⊆ Iic b) (hΔ : 0 ≤ Δ) :
    rowLaw unitCoeff ν g x A * rowLaw unitCoeff ν g x' B ≤
      ∫⁻ u in A, ENNReal.ofReal (Real.exp (-Δ * (u - b))) ∂rowLaw unitCoeff ν g x' := by
  have hp := h.isProbabilityMeasure_rowLaw hν x
  rw [← lintegral_indicators _ _ hA hB, h.swap_rows hν x x' (measurable_indicators hA hB), ← lintegral_indicator hA]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ A
  · rw [indicator_of_mem hu]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-Δ * (u - b))) ∂rowLaw unitCoeff ν g x := lintegral_mono fun v => ?_
      _ = _ := by simp
    by_cases hv : v ∈ B
    · simp only [indicator_of_mem hu, indicator_of_mem hv, Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : v ≤ b := hBb hv
      have h2 : b ≤ u := hAb hu
      nlinarith [mul_nonneg hΔ (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (h1.trans h2))]
    · simp [indicator_of_notMem hv]
  · simp [indicator_of_notMem hu]

/-- the same exchange with the weight on the lower output -/
theorem IsDualPair.swap_sets_low (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) {x x' Δ : ℝ}
    (hx : x + Δ ≤ x') {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {b : ℝ} (hAb : A ⊆ Ici b) (hBb : B ⊆ Iic b) (hΔ : 0 ≤ Δ) :
    rowLaw unitCoeff ν g x A * rowLaw unitCoeff ν g x' B ≤
      ∫⁻ v in B, ENNReal.ofReal (Real.exp (-Δ * (b - v))) ∂rowLaw unitCoeff ν g x := by
  have hp := h.isProbabilityMeasure_rowLaw hν x'
  rw [← lintegral_indicators _ _ hA hB, h.swap_rows hν x x' (measurable_indicators hA hB), ← lintegral_indicator hB]
  calc _ ≤ ∫⁻ _, ∫⁻ v, B.indicator (fun v => ENNReal.ofReal (Real.exp (-Δ * (b - v)))) v ∂rowLaw unitCoeff ν g x ∂rowLaw unitCoeff ν g x' :=
        lintegral_mono fun u => lintegral_mono fun v => ?_
    _ = _ := by simp
  by_cases hu : u ∈ A
  · by_cases hv : v ∈ B
    · simp only [indicator_of_mem hu, indicator_of_mem hv, Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : v ≤ b := hBb hv
      have h2 : b ≤ u := hAb hu
      nlinarith [mul_nonneg hΔ (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (h1.trans h2))]
    · simp [indicator_of_notMem hv]
  · simp [indicator_of_notMem hu]

/-- **l. 13230**: the rows increase in stochastic order -/
theorem IsDualPair.rowLaw_mono (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) {x x' : ℝ} (hx : x ≤ x')
    {D : Set ℝ} (hD : IsUpperSet D) (hDm : MeasurableSet D) : rowLaw unitCoeff ν g x D ≤ rowLaw unitCoeff ν g x' D := by
  have hp := h.isProbabilityMeasure_rowLaw hν x
  have hp' := h.isProbabilityMeasure_rowLaw hν x'
  have k2 : rowLaw unitCoeff ν g x D * rowLaw unitCoeff ν g x' Dᶜ ≤ rowLaw unitCoeff ν g x' D * rowLaw unitCoeff ν g x Dᶜ := by
    rw [← lintegral_indicators _ _ hDm hDm.compl, h.swap_rows hν x x' (measurable_indicators hDm hDm.compl),
      ← lintegral_indicators _ _ hDm hDm.compl]
    refine lintegral_mono fun u => lintegral_mono fun v => ?_
    by_cases hu : u ∈ D
    · by_cases hv : v ∈ Dᶜ
      · refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
        have : v ≤ u := le_of_not_ge fun h => hv (hD h hu)
        nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 this)]
      · simp [indicator_of_notMem hv]
    · simp [indicator_of_notMem hu]
  rw [prob_compl_eq_one_sub hDm, prob_compl_eq_one_sub hDm] at k2
  have t := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).2 k2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le prob_le_one (by finiteness),
    ENNReal.toReal_sub_of_le prob_le_one (by finiteness)] at t
  refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
  simp only [ENNReal.toReal_one] at t
  linarith

end SGF
