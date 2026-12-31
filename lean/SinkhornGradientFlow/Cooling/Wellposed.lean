module
public import SinkhornGradientFlow.Cooling.LimitCurve
public import SinkhornGradientFlow.Cooling.Difference
public import SinkhornGradientFlow.Cooling.LogUniqueness

/-! # Existence and uniqueness for a coefficient with jumps (l. 10421 and 10567–10569) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the law of a variable composed with a map preserving the measure -/
theorem lawOf_comp {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {f : Ω → Ω'} (hf : MeasurePreserving f P P')
    (X : Lp V 2 P') : lawOf (Lp.compMeasurePreserving f hf X) = lawOf X := by
  refine PTwo.ext_meas ?_
  rw [lawOf_meas, Measure.map_congr (Lp.coeFn_compMeasurePreserving X hf)]
  exact ((measurePreserving_lawOf X).comp hf).map_eq

/-- a characteristic curve stays one after a change of the label space -/
theorem isCharacteristicCurve_comp {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {f : Ω → Ω'}
    (hf : MeasurePreserving f P P') {e : ℝ → Coeff} {p : PTwo V} {X : ℝ → Lp V 2 P'} (hX : IsCharacteristicCurve e p X) :
    IsCharacteristicCurve e p fun t => Lp.compMeasurePreserving f hf (X t) := by
  obtain ⟨W, hW, h⟩ := hX
  set L : Lp V 2 P' →L[ℝ] Lp V 2 P := (Lp.compMeasurePreservingₗᵢ ℝ f hf).toContinuousLinearMap with hL
  refine ⟨fun t => L (W t), fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [lawOf_comp]
    filter_upwards [Lp.coeFn_compMeasurePreserving (W t) hf, Lp.coeFn_compMeasurePreserving (X t) hf,
      hf.quasiMeasurePreserving.ae (hW t ht)] with w h1 h2 h3
    rw [h2, Function.comp_apply, ← h3]
    exact h1
  · exact ⟨L.integrable_comp (h t ht).1.1, L.integrable_comp (h t ht).1.2⟩
  · have h1 := congr_arg L (h t ht).2
    rw [map_add, ← L.intervalIntegral_comp_comm (h t ht).1] at h1
    exact h1

/-- uniqueness on one label space -/
theorem eqOn_of_curves {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X Z : ℝ → Lp V 2 P}
    (h0 : X 0 = Z 0) (hX : IsCharacteristicCurve e p X) (hZ : IsCharacteristicCurve e p Z) : EqOn X Z (Ici 0) := by
  intro t ht
  obtain ⟨-, ⟨K, hK⟩, c, C, hc, h⟩ := difference_inequality hp e he hX hZ h0 (mem_Ici.1 ht)
  have h1 := logarithmic_uniqueness.2 t c C K _ hc (fun t => sq_nonneg _) (by simp [h0]) hK (h.mono fun s hs => hs.2) t ⟨ht, le_rfl⟩
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- the laws of a characteristic curve do not depend on the label space -/
theorem lawOf_eq_of_curves {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {q₀ : PTwo V}
    {Y : ℝ → Lp V 2 q₀.meas} (hY : IsCharacteristicCurve e p Y) (hY0 : Y 0 = q₀.memLp_id.toLp _) {X : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve e p X) (hX0 : lawOf (X 0) = q₀) {t : ℝ} (ht : 0 ≤ t) : lawOf (X t) = lawOf (Y t) := by
  have hf : MeasurePreserving (X 0) P q₀.meas := hX0 ▸ measurePreserving_lawOf (X 0)
  have h0 : X 0 = Lp.compMeasurePreserving (X 0) hf (Y 0) := by
    rw [hY0, Lp.toLp_compMeasurePreserving]
    exact (Lp.toLp_coeFn (X 0) (Lp.memLp _)).symm
  rw [eqOn_of_curves hp e he h0 hX (isCharacteristicCurve_comp hf hY) (mem_Ici.2 ht), lawOf_comp]

/-- **l. 10421 and 10567–10569**: existence and uniqueness for every initial variable in `L²`, without a density -/
theorem cooling_wellposed {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) :
    (∀ X₀ : Lp V 2 P, ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve e p X) ∧
    (∀ X Z : ℝ → Lp V 2 P, X 0 = Z 0 → IsCharacteristicCurve e p X → IsCharacteristicCurve e p Z → EqOn X Z (Ici 0)) ∧
    ∀ q q' : ℝ → PTwo V, IsFlow e p q → IsFlow e p q' → q 0 = q' 0 → EqOn q q' (Ici 0) := by
  refine ⟨exists_curve hp e he, fun X Z h0 hX hZ => eqOn_of_curves hp e he h0 hX hZ, ?_⟩
  rintro q q' ⟨Ω₁, _, P₁, _, X, hX, hq⟩ ⟨Ω₂, _, P₂, _, Z, hZ, hq'⟩ h0 t ht
  obtain ⟨Y, hY0, hY⟩ := exists_curve hp e he ((q 0).memLp_id.toLp _)
  rw [hq t ht, hq' t ht, lawOf_eq_of_curves hp e he hY hY0 hX (hq 0 le_rfl).symm ht,
    lawOf_eq_of_curves hp e he hY hY0 hZ ((hq' 0 le_rfl).symm.trans h0.symm) ht]

end SGF.CoolStart
