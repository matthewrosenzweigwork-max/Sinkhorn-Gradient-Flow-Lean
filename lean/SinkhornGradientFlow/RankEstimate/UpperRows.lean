module
public import SinkhornGradientFlow.RankEstimate.RowMoments
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Flow.Wellposed

/-! # The rows above a rank

Manuscript, Lemma B.1, lines 13301–13320: the measure `ω` of the rows at the ranks above `s + m`, its comparison with the
target, and the comparison of `m λ + ω` with the target quantile. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- the layer cake formula for the positive part -/
theorem lintegral_ofReal_eq_meas_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : AEMeasurable f μ) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂μ = ∫⁻ t in Ioi 0, μ {a | t ≤ f a} := by
  have h1 := lintegral_eq_lintegral_meas_le μ (f := fun a => max (f a) 0) (ae_of_all _ fun a => le_max_right _ _) (hf.max aemeasurable_const)
  have e (a : α) : ENNReal.ofReal (max (f a) 0) = ENNReal.ofReal (f a) := by
    rcases le_total (f a) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  simp only [e] at h1
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => congrArg μ (ext fun a => ?_)
  simp only [mem_setOf_eq, le_max_iff, not_le.2 ht, or_false]

/-- larger sublevel sets give a larger integral of `(T - f)₊` -/
theorem lintegral_sub_le_of_meas_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β}
    {f₁ : α → ℝ} {f₂ : β → ℝ} (h₁ : AEMeasurable f₁ μ₁) (h₂ : AEMeasurable f₂ μ₂)
    (h : ∀ r, μ₁ {a | f₁ a ≤ r} ≤ μ₂ {b | f₂ b ≤ r}) (T : ℝ) :
    ∫⁻ a, ENNReal.ofReal (T - f₁ a) ∂μ₁ ≤ ∫⁻ b, ENNReal.ofReal (T - f₂ b) ∂μ₂ := by
  rw [lintegral_ofReal_eq_meas_le (h₁.const_sub T), lintegral_ofReal_eq_meas_le (h₂.const_sub T)]
  refine lintegral_mono fun t => ?_
  simp only [le_sub_comm (a := t)]
  exact h _

/-- an exponential tail bounds the integral of the positive part -/
theorem lintegral_le_of_exp_tail {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (h : ∀ D, 0 < D → μ.real {a | D ≤ f a} ≤ K * Real.exp (-c * D)) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal (K / c) := by
  have i : IntegrableOn (fun t => K * Real.exp (-c * t)) (Ioi 0) := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul K
  rw [lintegral_ofReal_eq_meas_le hf]
  calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K * Real.exp (-c * t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (h t ht)
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun t => by positivity), integral_const_mul,
          integral_exp_mul_Ioi (neg_neg_of_pos hc) 0]
        congr 1; simp; field_simp

variable {q P : PTwo ℝ} {f g : ℝ → ℝ} {m : ℝ}

/-- `ω`: the average of the rows at the ranks above `r` -/
def upperRows (q P : PTwo ℝ) (g : ℝ → ℝ) (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo r 1)).bind fun w => rowLaw unitCoeff P g (q.meas.quantile w)

theorem lintegral_upperRows (h : IsDualPair unitCoeff q P f g) (r : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂upperRows q P g r = ∫⁻ w in Ioo r 1, ∫⁻ y, F y ∂rowLaw unitCoeff P g (q.meas.quantile w) :=
  Measure.lintegral_bind ((measurable_rowLaw _ _ h.measurable_right).comp (Measure.measurable_quantile _)).aemeasurable hF.aemeasurable

theorem upperRows_apply (h : IsDualPair unitCoeff q P f g) (r : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    upperRows q P g r A = ∫⁻ w in Ioo r 1, rowLaw unitCoeff P g (q.meas.quantile w) A :=
  Measure.bind_apply hA ((measurable_rowLaw _ _ h.measurable_right).comp (Measure.measurable_quantile _)).aemeasurable

/-- all the ranks together give the target -/
theorem lintegral_rows_eq (h : IsDualPair unitCoeff q P f g) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ w in Ioo (0 : ℝ) 1, rowLaw unitCoeff P g (q.meas.quantile w) A = P.meas A := by
  have h1 := h.lintegral_lintegral_rowLaw (F := A.indicator 1) (measurable_one.indicator hA)
  simp only [lintegral_indicator_one hA] at h1
  rw [← h1, ← (Measure.measurePreserving_quantile q.meas).lintegral_comp (f := fun x => rowLaw unitCoeff P g x A)
    ((Measure.measurable_coe hA).comp (measurable_rowLaw _ _ h.measurable_right))]

theorem upperRows_le (h : IsDualPair unitCoeff q P f g) {r : ℝ} (hr : 0 ≤ r) : upperRows q P g r ≤ P.meas := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [upperRows_apply h r hA, ← lintegral_rows_eq h hA]
  exact lintegral_mono_set (Ioo_subset_Ioo_left hr)

/-- a rank above `s ≥ q(-∞, x)` belongs to a position at or to the right of `x` -/
theorem le_quantile_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {x s w : ℝ} (hs : μ.real (Iio x) ≤ s) (hw : s < w) (hw1 : w < 1) :
    x ≤ μ.quantile w := by
  have h0 : 0 < w := measureReal_nonneg.trans_lt (hs.trans_lt hw)
  refine not_lt.1 fun hlt => ?_
  obtain ⟨y, h1, h2⟩ := exists_between hlt
  have h3 := (Measure.quantile_le_iff μ h0 hw1).1 h1.le
  rw [cdf_eq_real] at h3
  have h4 : μ.real (Iic y) ≤ μ.real (Iio x) := measureReal_mono fun z hz => (lt_of_le_of_lt hz h2)
  linarith

theorem lt_quantile_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {x s w : ℝ} (hs : μ.real (Iic x) ≤ s) (hw : s < w) (hw1 : w < 1) :
    x < μ.quantile w := by
  have h0 : 0 < w := measureReal_nonneg.trans_lt (hs.trans_lt hw)
  rw [Measure.lt_quantile_iff μ h0 hw1, cdf_eq_real]
  exact hs.trans_lt hw

section
variable (h : IsDualPair unitCoeff q P f g) (hP : HasGaussianMoment P.meas ∨ P = q) {x s l : ℝ} (hs : q.meas.real (Iio x) ≤ s) (hl : 0 < l) (hl1 : l ≤ 1 - s)
include h hP hs hl hl1

/-- the comparison on upper sets -/
theorem row_add_upperRows_le {D : Set ℝ} (hD : IsUpperSet D) (hDm : MeasurableSet D) :
    ENNReal.ofReal l * rowLaw unitCoeff P g x D + upperRows q P g (s + l) D ≤ P.meas D := by
  have hs0 : 0 ≤ s := measureReal_nonneg.trans hs
  rw [upperRows_apply h _ hDm, ← lintegral_rows_eq h hDm]
  have h1 : ENNReal.ofReal l * rowLaw unitCoeff P g x D ≤ ∫⁻ w in Ioo s (s + l), rowLaw unitCoeff P g (q.meas.quantile w) D := by
    calc _ = ∫⁻ _ in Ioo s (s + l), rowLaw unitCoeff P g x D := by
          rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, mul_comm]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun w hw =>
          h.rowLaw_mono hP (le_quantile_of_lt hs hw.1 (by linarith [hw.2])) hD hDm
  refine (add_le_add_left h1 _).trans ?_
  rw [← lintegral_union measurableSet_Ioo (disjoint_left.2 fun w h1 h2 => by linarith [h1.2, h2.1])]
  exact lintegral_mono_set (union_subset (Ioo_subset_Ioo hs0 (by linarith)) (Ioo_subset_Ioo_left (by linarith)))

theorem upperRows_univ : upperRows q P g (s + l) univ = ENNReal.ofReal (1 - s - l) := by
  rw [upperRows_apply h _ MeasurableSet.univ]
  have hp (x : ℝ) := h.isProbabilityMeasure_rowLaw hP x
  simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
  congr 1; ring

/-- the comparison with the target quantile on the ranks above `s` -/
theorem volume_quantile_le (r : ℝ) :
    (volume.restrict (Ioo s (s + l))) {w | P.meas.quantile w ≤ r} ≤ (ENNReal.ofReal l • rowLaw unitCoeff P g x + upperRows q P g (s + l)) (Iic r) := by
  have hs0 : 0 ≤ s := measureReal_nonneg.trans hs
  have hp := h.isProbabilityMeasure_rowLaw hP x
  have h1 := row_add_upperRows_le h hP hs hl hl1 (D := Ioi r) (isUpperSet_Ioi r) measurableSet_Ioi
  have hu := upperRows_univ h hP hs hl hl1
  set ω := upperRows q P g (s + l) with hω
  have hωf : IsFiniteMeasure ω := ⟨by rw [hu]; exact ENNReal.ofReal_lt_top⟩
  have hm : MeasurableSet {w | P.meas.quantile w ≤ r} := measurableSet_le (Measure.measurable_quantile _) measurable_const
  have h2 : (volume.restrict (Ioo s (s + l))) {w | P.meas.quantile w ≤ r} ≤ ENNReal.ofReal (P.meas.real (Iic r) - s) := by
    rw [Measure.restrict_apply hm, ← Real.volume_Ioc]
    refine measure_mono fun w hw => ⟨hw.2.1, ?_⟩
    have := (Measure.quantile_le_iff P.meas (hs0.trans_lt hw.2.1) (by linarith [hw.2.2])).1 hw.1
    rwa [cdf_eq_real] at this
  refine h2.trans ?_
  have hfin : IsFiniteMeasure (ENNReal.ofReal l • rowLaw unitCoeff P g x) := ⟨by simp⟩
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (ENNReal.ofReal l • rowLaw unitCoeff P g x + ω).real (Iic r) = 1 - s - (ENNReal.ofReal l • rowLaw unitCoeff P g x + ω).real (Ioi r) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    have : (ENNReal.ofReal l • rowLaw unitCoeff P g x + ω).real univ = 1 - s := by
      rw [measureReal_add_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hl.le, Measure.real, Measure.real, hu,
        measure_univ, ENNReal.toReal_ofReal (by linarith)]
      simp
    rw [this]; ring
  have e2 : P.meas.real (Iic r) = 1 - P.meas.real (Ioi r) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; ring
  have e3 : (ENNReal.ofReal l • rowLaw unitCoeff P g x + ω).real (Ioi r) ≤ P.meas.real (Ioi r) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (by simpa using h1)
  linarith

/-- **l. 13311–13318**: `∫_s^{s+m} (T - Y)₊ ≤ m ∫ (T - u)₊ dλ + ∫ (T - u)₊ dω` -/
theorem lintegral_quantile_le (T : ℝ) :
    ∫⁻ w in Ioo s (s + l), ENNReal.ofReal (T - P.meas.quantile w) ≤
      ENNReal.ofReal l * ∫⁻ u, ENNReal.ofReal (T - u) ∂rowLaw unitCoeff P g x + ∫⁻ u, ENNReal.ofReal (T - u) ∂upperRows q P g (s + l) := by
  have := lintegral_sub_le_of_meas_le (f₂ := fun u : ℝ => u) (Measure.measurable_quantile P.meas).aemeasurable measurable_id.aemeasurable
    (volume_quantile_le h hP hs hl hl1) T
  rwa [lintegral_add_measure, lintegral_smul_measure] at this

end

end SGF
