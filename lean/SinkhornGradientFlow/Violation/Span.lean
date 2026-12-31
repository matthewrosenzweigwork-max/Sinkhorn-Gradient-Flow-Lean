module
public import SinkhornGradientFlow.Violation.LargeVariance
public import SinkhornGradientFlow.Violation.CrossSecant
public import SinkhornGradientFlow.Violation.LowDense

/-! # The inverse image of an interval

Manuscript, Appendix B, lines 14040–14048 and 14066–14079: (sc:span), and the preimages for steps between `h₀` and one half. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

theorem continuous_mapT (q : PTwo ℝ) {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) (h : ℝ) : Continuous (mapT q ν h) := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff q ν
  obtain ⟨f', g', hd'⟩ := exists_isDualPair unitCoeff q q
  have c1 : Continuous (condMean unitCoeff q ν) := continuous_iff_continuousAt.2 fun x => (hd.hasDerivAt_row (.inl hν) x).2.1.continuousAt
  have c2 : Continuous (condMean unitCoeff q q) := continuous_iff_continuousAt.2 fun x => (hd'.hasDerivAt_row (.inr rfl) x).2.1.continuousAt
  have e : mapT q ν h = fun x => x + h * (condMean unitCoeff q ν x - condMean unitCoeff q q x) := funext fun x => mapT_eq_self q ν h x
  rw [e]; fun_prop

/-- (sc:span) when `T` is below `a` to the left of `w₁` and above `b` to the right of `w₂` -/
theorem span_of_sides (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) {h a b w₁ w₂ : ℝ} (hab : a ≤ b)
    (h1 : ∀ z < w₁, mapT q ν h z < a) (h2 : ∀ z, w₂ < z → b < mapT q ν h z) :
    ∃ l r : ℝ, l ≤ r ∧ mapT q ν h l ∈ Icc a b ∧ mapT q ν h r ∈ Icc a b ∧ (∀ z < l, mapT q ν h z < a) ∧ (∀ z, r < z → b < mapT q ν h z) ∧
      q.meas.real (Iio l) ≤ (out q ν h).real (Iio a) ∧ (out q ν h).real (Iic b) ≤ q.meas.real (Iic r) := by
  have hc := continuous_mapT q hν h
  set T := mapT q ν h with hT
  set A := T ⁻¹' Icc a b with hA
  have cl : IsClosed A := isClosed_Icc.preimage hc
  have bb : BddBelow A := ⟨w₁, fun z hz => not_lt.1 fun hlt => absurd hz.1 (not_le.2 (h1 z hlt))⟩
  have ba : BddAbove A := ⟨w₂, fun z hz => not_lt.1 fun hlt => absurd hz.2 (not_le.2 (h2 z hlt))⟩
  -- between a value below and a value above there is a preimage
  have ivt {y z : ℝ} (hyz : y ≤ z) (hy : T y ≤ b) (hz : a ≤ T z) : ∃ x ∈ Icc y z, x ∈ A := by
    rcases le_or_gt a (T y) with hay | hay
    · exact ⟨y, left_mem_Icc.2 hyz, hay, hy⟩
    · obtain ⟨x, hx, e⟩ := intermediate_value_Icc hyz hc.continuousOn ⟨hay.le, hz⟩
      exact ⟨x, hx, by rw [hA, mem_preimage, e]; exact ⟨le_rfl, hab⟩⟩
  have low (z : ℝ) : T (min z (w₁ - 1)) < a := h1 _ (by linarith [min_le_right z (w₁ - 1)])
  have high (z : ℝ) : b < T (max z (w₂ + 1)) := h2 _ (by linarith [le_max_right z (w₂ + 1)])
  have ne : A.Nonempty := by
    obtain ⟨x, -, hx⟩ := ivt (y := min 0 (w₁ - 1)) (z := max 0 (w₂ + 1)) ((min_le_left _ _).trans (le_max_left _ _)) (by linarith [low 0]) (by linarith [high 0])
    exact ⟨x, hx⟩
  have hl := cl.csInf_mem ne bb
  have hr := cl.csSup_mem ne ba
  have left : ∀ z < sInf A, T z < a := fun z hz => by
    by_contra hne
    obtain ⟨x, hx, hxA⟩ := ivt (min_le_left z (w₁ - 1)) (by linarith [low z]) (not_lt.1 hne)
    linarith [csInf_le bb hxA, hx.2]
  have right : ∀ z, sSup A < z → b < T z := fun z hz => by
    by_contra hne
    obtain ⟨x, hx, hxA⟩ := ivt (le_max_left z (w₂ + 1)) (not_lt.1 hne) (by linarith [high z])
    linarith [le_csSup ba hxA, hx.1]
  have m := measurable_mapT q ν h
  refine ⟨sInf A, sSup A, csInf_le_csSup ne bb ba, hl, hr, left, right, ?_, ?_⟩
  · rw [out, step_eq_map, map_measureReal_apply m measurableSet_Iio]
    exact measureReal_mono fun z hz => left z hz
  · rw [out, step_eq_map, map_measureReal_apply m measurableSet_Iic]
    exact measureReal_mono fun z hz => not_lt.1 fun hlt => absurd hz (not_le.2 (right z hlt))

/-- **lines 14040–14048, (sc:span)** -/
theorem span (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) (_hq : HasGaussianMoment q.meas) {h x a b : ℝ} (hab : a ≤ b)
    (hT : ∀ z, (x ≤ z → (z - x) / 2 ≤ mapT q ν h z - mapT q ν h x) ∧ (z ≤ x → (x - z) / 2 ≤ mapT q ν h x - mapT q ν h z)) :
    ∃ l r : ℝ, l ≤ r ∧ mapT q ν h l ∈ Icc a b ∧ mapT q ν h r ∈ Icc a b ∧ (∀ z < l, mapT q ν h z < a) ∧ (∀ z, r < z → b < mapT q ν h z) ∧
      q.meas.real (Iio l) ≤ (out q ν h).real (Iio a) ∧ (out q ν h).real (Iic b) ≤ q.meas.real (Iic r) := by
  have p1 := abs_nonneg (mapT q ν h x - a)
  have p2 := abs_nonneg (b - mapT q ν h x)
  refine span_of_sides q ν hν hab (w₁ := x - 2 * |mapT q ν h x - a|) (w₂ := x + 2 * |b - mapT q ν h x|) (fun z hz => ?_) fun z hz => ?_
  · linarith [(hT z).2 (by linarith), le_abs_self (mapT q ν h x - a)]
  · linarith [(hT z).1 (by linarith), le_abs_self (b - mapT q ν h x)]

/-- the lower bound of (sc:secant) at a fixed distance, for `σ ≥ l ≥ 1` -/
theorem secant_lower {σ l C d : ℝ} (hC : 0 < C) (hd : 0 < d) (hl : 1 ≤ l) (h : l ≤ σ) : d / (1 + C * d) * l ≤ σ ^ 2 * d / (1 + C * σ * d) := by
  have hσ : 0 < σ := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have k1 : l * (1 + C * σ * d) ≤ σ ^ 2 * (1 + C * d) := by
    have a1 : l ≤ σ ^ 2 := by nlinarith
    have a2 : l * σ ≤ σ ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ C * d)
    linarith
  calc d * l * (1 + C * σ * d) = d * (l * (1 + C * σ * d)) := by ring
    _ ≤ d * (σ ^ 2 * (1 + C * d)) := by gcongr
    _ = _ := by ring

end SGF
