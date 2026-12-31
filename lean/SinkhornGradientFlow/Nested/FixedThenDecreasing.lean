module
public import SinkhornGradientFlow.Cooling.Cooling
public import SinkhornGradientFlow.Cooling.LimitCurve

/-! # Statements of the introduction and Section 2

l. 698–701 of the manuscript: as long as the coefficient is kept fixed, the flow with decreasing coefficient is the flow with the fixed one, and
Theorem 2.15 gives the convergence afterwards. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- a characteristic curve up to the time `T`, followed by another one that starts from its position at `T`, for a fixed coefficient -/
theorem isCharacteristicCurve_follow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Coeff} {p : PTwo V} {e : ℝ → Coeff}
    {X Z : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve e p X) (hZ : IsCharacteristicCurve (fun _ => ε) p Z) {T : ℝ} (hT : 0 ≤ T)
    (he : ∀ t ∈ Icc 0 T, e t = ε) (h0 : Z 0 = X T) :
    IsCharacteristicCurve (fun _ => ε) p fun t => X (min t T) + Z (max (t - T) 0) - X T := by
  set Y : ℝ → Lp V 2 P := fun t => X (min t T) + Z (max (t - T) 0) - X T with hY
  have y1 {t : ℝ} (ht : t ≤ T) : Y t = X t := by
    simp only [hY]; rw [min_eq_left ht, max_eq_right (sub_nonpos.2 ht), h0, add_sub_cancel_right]
  have y2 {t : ℝ} (ht : T ≤ t) : Y t = Z (t - T) := by
    simp only [hY]; rw [min_eq_right ht, max_eq_left (sub_nonneg.2 ht), add_sub_cancel_left]
  have hc : ContinuousOn Y (Ici 0) := by
    refine ((hX.continuousOn.comp (by fun_prop) fun t ht => ?_).add (hZ.continuousOn.comp (by fun_prop) fun t _ => ?_)).sub continuousOn_const
    · exact le_min ht hT
    · exact le_max_right _ _
  have hd : ContinuousOn (fun s => drift ε p (Y s)) (Ici 0) := (continuous_drift ε p).comp_continuousOn hc
  have key {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) : Y t = Y 0 + ∫ s in (0 : ℝ)..t, drift ε p (Y s) := by
    rw [y1 htT, y1 hT, hX.eq_add_integral ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    rw [y1 (hs.2.trans htT), he s ⟨hs.1, hs.2.trans htT⟩]
  refine .of_eq_add_integral continuous_const hc fun t ht => ?_
  rcases le_total t T with htT | htT
  · exact key ht htT
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : IntervalIntegrable (fun s => drift ε p (Y s)) volume a b := by
    refine ContinuousOn.intervalIntegrable (hd.mono ?_)
    rw [uIcc_of_le hb]; exact fun s hs => ha.trans hs.1
  have h1 := key hT le_rfl
  have h2 : ∫ s in T..t, drift ε p (Y s) = ∫ s in (0 : ℝ)..(t - T), drift ε p (Z s) := by
    have := intervalIntegral.integral_comp_sub_right (a := T) (b := t) (fun s => drift ε p (Z s)) T
    rw [sub_self] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le htT] at hs
    rw [y2 hs.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hT) (hi hT htT), ← add_assoc, ← h1, h2, y2 htT, y1 le_rfl, ← h0]
  exact hZ.eq_add_integral (sub_nonneg.2 htT)

/-- **l. 698–701**: a counterexample at the coefficient `ε` stays at distance `c` from the target as long as the coefficient is kept at `ε`, and converges to the target if the
coefficient then decreases to zero; `T` is arbitrary and `c` does not depend on it -/
theorem fixed_then_decreasing (ε : Coeff) {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq : q₀.meas ≪ volume) {c : ℝ}
    (H : ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, c ≤ dist (q t) p) {T : ℝ} (hT : 0 ≤ T) (e : ℝ → Coeff) (he : ∀ t ∈ Icc 0 T, e t = ε)
    (hanti : AntitoneOn (fun t => (e t).1) (Ici 0)) (hlim : Tendsto (fun t => (e t).1) atTop (𝓝 0)) :
    ∀ q, IsFlow e p q → q 0 = q₀ → (∀ t ∈ Icc 0 T, c ≤ dist (q t) p) ∧ Tendsto q atTop (𝓝 p) := by
  have hac : AntitoneOn (fun t => ((fun _ : ℝ => ε) t).1) (Ici 0) := fun _ _ _ _ _ => le_rfl
  intro q hf h0
  refine ⟨fun t ht => ?_, (cooling hp hq e hanti hlim).2 q hf h0⟩
  obtain ⟨Ω, _, P, _, X, hX, hXq⟩ := hf
  obtain ⟨Z, hZ0, hZ⟩ := CoolStart.exists_curve hp (fun _ => ε) hac (X T)
  have hY := isCharacteristicCurve_follow hX hZ hT he hZ0
  have h1 := H _ ⟨Ω, _, P, _, _, hY, fun _ _ => rfl⟩ ?_ t ht.1
  · rwa [min_eq_left ht.2, max_eq_right (sub_nonpos.2 ht.2), hZ0, add_sub_cancel_right, ← hXq t ht.1] at h1
  · rw [min_eq_left hT, zero_sub, max_eq_right (neg_nonpos.2 hT), hZ0, add_sub_cancel_right, ← hXq 0 le_rfl, h0]

end SGF
