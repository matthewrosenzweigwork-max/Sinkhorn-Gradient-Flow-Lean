module
public import SinkhornGradientFlow.Flow.Limits
public import SinkhornGradientFlow.Flow.Field
public import SinkhornGradientFlow.Flow.Paths

/-! # Theorem 2.1

Preservation of absolute continuity (lines 3079–3116 of the manuscript), and Theorem 2.1 (line 843). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PTwo V}

/-- the velocity field along a characteristic curve, extended constantly to negative times -/
def curveField (ε : ℝ → Coeff) (p : PTwo V) (X : ℝ → Lp V 2 P) (t : ℝ) : V → V :=
  velocity (ε (max t 0)) (lawOf (X (max t 0))) p

theorem curveField_of_nonneg (ε : ℝ → Coeff) (p : PTwo V) (X : ℝ → Lp V 2 P) {t : ℝ} (ht : 0 ≤ t) :
    curveField ε p X t = velocity (ε t) (lawOf (X t)) p := by rw [curveField, max_eq_left ht]

theorem continuous_lawOf : Continuous (lawOf : Lp V 2 P → PTwo V) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun X Y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact dist_lawOf_le X Y).continuous

namespace IsCharacteristicCurve
variable {ε : ℝ → Coeff} {X : ℝ → Lp V 2 P}

theorem continuous_lawOf_max (h : IsCharacteristicCurve ε p X) : Continuous fun t => lawOf (X (max t 0)) :=
  continuous_lawOf.comp (h.continuousOn.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0)

theorem continuous_curveField (hε : Continuous ε) (hp : HasGaussianMoment p.meas) (h : IsCharacteristicCurve ε p X) :
    Continuous (Function.uncurry (curveField ε p X)) :=
  continuous_uncurry_velocity (ε := fun t => ε (max t 0)) (q := fun t => lawOf (X (max t 0)))
    (hε.comp (continuous_id.max continuous_const)) h.continuous_lawOf_max hp

theorem exists_lipschitzOnWith_curveField (hε : Continuous ε) (hp : HasGaussianMoment p.meas)
    (h : IsCharacteristicCurve ε p X) (T R : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (curveField ε p X t) (Metric.closedBall 0 R) :=
  exists_lipschitzOnWith_velocity (ε := fun t => ε (max t 0)) (q := fun t => lawOf (X (max t 0)))
    (hε.comp (continuous_id.max continuous_const)) h.continuous_lawOf_max hp isCompact_Icc R

/-- almost every label follows a characteristic -/
theorem exists_isPath_version (hε : Continuous ε) (hp : HasGaussianMoment p.meas) (h : IsCharacteristicCurve ε p X)
    (T : ℝ) : ∃ Y : Ω → ℝ → V, (∀ t ∈ Icc 0 T, X t =ᵐ[P] fun w => Y w t) ∧ (∀ w, Y w 0 = X 0 w) ∧
      ∀ᵐ w ∂P, IsPath (curveField ε p X) T (Y w) := by
  refine SGF.exists_isPath_version (D := fun s => drift (ε s) p (X s)) (h.continuous_curveField hε hp)
    ((h.continuousOn_drift hε).mono Icc_subset_Ici_self) (fun t ht => h.eq_add_integral ht.1) fun s hs => ?_
  rw [curveField_of_nonneg ε p X hs.1]
  exact coeFn_drift (ε s) p (X s)

/-- **absolute continuity is preserved** along characteristic curves -/
theorem absolutelyContinuous (hε : Continuous ε) (hp : HasGaussianMoment p.meas) (h : IsCharacteristicCurve ε p X)
    (h0 : (lawOf (X 0)).meas ≪ volume) {t : ℝ} (ht : 0 ≤ t) : (lawOf (X t)).meas ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  obtain ⟨Y, h1, h2, h3⟩ := h.exists_isPath_version hε hp t
  have h4 := h0 (volume_setOf_start_eq_zero (h.continuous_curveField hε hp) ht
    (h.exists_lipschitzOnWith_curveField hε hp t) hN0)
  have h5 : ∀ᵐ w ∂P, X 0 w ∉ {x | ∃ y, IsPath (curveField ε p X) t y ∧ y 0 = x ∧ y t ∈ N} :=
    (measurePreserving_lawOf (X 0)).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h4)
  rw [← (measurePreserving_lawOf (X t)).measure_preimage hN.nullMeasurableSet]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1 t ⟨ht, le_rfl⟩, h3, h5] with w w1 w2 w3 hw
  exact w3 ⟨Y w, w2, h2 w, by rw [← w1]; exact hw⟩

end IsCharacteristicCurve

theorem IsFlow.absolutelyContinuous {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V}
    (hq : IsFlow ε p q) (h0 : (q 0).meas ≪ volume) {t : ℝ} (ht : 0 ≤ t) : (q t).meas ≪ volume := by
  obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
  rw [h t ht]
  exact hX.absolutelyContinuous hε hp (h 0 le_rfl ▸ h0) ht

theorem IsStronglyLogConcave.hasGaussianMoment {m : ℝ} (hm : 0 < m) (hp : IsStronglyLogConcave m p) :
    HasGaussianMoment p.meas := by
  obtain ⟨U, hU, hH, hpU⟩ := hp
  rw [hpU]
  exact (target_moments hm hU hH).2.2.2

theorem wellposed.{u} (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X₀ : Lp V 2 P),
      (∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve (fun _ => ε) p X ∧
        ContDiffOn ℝ 1 X (Ici 0)) ∧
      ∀ X Y : ℝ → Lp V 2 P, X 0 = X₀ → Y 0 = X₀ → IsCharacteristicCurve (fun _ => ε) p X →
        IsCharacteristicCurve (fun _ => ε) p Y → EqOn X Y (Ici 0)) ∧
    (∀ q₀ : PTwo V, ∃ q, IsFlow (fun _ => ε) p q ∧ q 0 = q₀) ∧
    (∀ q q', IsFlow (fun _ => ε) p q → IsFlow (fun _ => ε) p q' →
      ∀ t ≥ 0, dist (q t) (q' t) ≤ Real.exp (t / (m * ε.1)) * dist (q 0) (q' 0)) ∧
    ∀ q, IsFlow (fun _ => ε) p q →
      (∀ t ≥ 0, HasDerivWithinAt (fun s => sinkhornDiv ε (q s) p)
        (-∫ x, ‖velocity ε (q t) p x‖ ^ 2 ∂(q t).meas) (Ici 0) t) ∧
      IsCompact (closure (q '' Ici 0)) ∧
      (∀ s, MapClusterPt s atTop q → IsStationary ε s p ∧ HasGaussianMoment s.meas) ∧
      ((q 0).meas ≪ volume → ∀ t ≥ 0, (q t).meas ≪ volume) := by
  have hp' := hp.hasGaussianMoment hm
  refine ⟨fun Ω _ P _ X₀ => ⟨?_, fun X Y hX0 hY0 hX hY => hX.eqOn continuous_const hm hp hY (hX0.trans hY0.symm)⟩,
    exists_isFlow continuous_const hm hp, fun q q' hq hq' t ht => hq.dist_le hm hp hq' ht, fun q hq =>
    ⟨fun t ht => hq.hasDerivWithinAt_sinkhornDiv ht, hq.isCompact_closure hp',
      fun s hs => ⟨hq.isStationary_of_mapClusterPt hm hp hp' hs, hq.hasGaussianMoment_of_mapClusterPt hp' hs⟩,
      fun h0 t ht => hq.absolutelyContinuous continuous_const hp' h0 ht⟩⟩
  obtain ⟨X, h0, hX⟩ := exists_isCharacteristicCurve (ε := fun _ => ε) continuous_const hm hp X₀
  exact ⟨X, h0, hX, hX.contDiffOn continuous_const⟩

end SGF
