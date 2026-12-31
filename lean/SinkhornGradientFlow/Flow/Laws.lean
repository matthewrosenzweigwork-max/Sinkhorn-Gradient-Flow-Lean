module
public import SinkhornGradientFlow.Flow.Characteristic

/-! # Flows of laws

The laws of a characteristic curve depend only on the initial law (F7), existence and exponential stability of flows
in `W₂`: clauses of Theorem 2.1 of the manuscript (lines 843–881 and 3063–3073). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {m : ℝ} {p : PTwo V}

/-- relabelling does not change the law -/
theorem lawOf_compMeasurePreserving {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) (X : Lp V 2 P) :
    lawOf (Lp.compMeasurePreserving φ hφ X) = lawOf X := by
  refine lawOf_eq_of_measurePreserving ?_
  exact ((measurePreserving_lawOf X).comp hφ).congr (Lp.stronglyMeasurable _).measurable
    (Lp.coeFn_compMeasurePreserving X hφ).symm

/-- the velocity commutes with relabelling -/
theorem drift_compMeasurePreserving (ε : Coeff) {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) (X : Lp V 2 P) :
    drift ε p (Lp.compMeasurePreserving φ hφ X) = Lp.compMeasurePreserving φ hφ (drift ε p X) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_drift ε p (Lp.compMeasurePreserving φ hφ X), Lp.coeFn_compMeasurePreserving (drift ε p X) hφ,
    Lp.coeFn_compMeasurePreserving X hφ, hφ.quasiMeasurePreserving.ae (coeFn_drift ε p X)] with w h1 h2 h3 h4
  rw [h1, h2, h3, Function.comp_apply, Function.comp_apply, h4, lawOf_compMeasurePreserving hφ]

/-- relabelling a characteristic curve -/
theorem IsCharacteristicCurve.comp {ε : ℝ → Coeff} (hε : Continuous ε) {X : ℝ → Lp V 2 P}
    (h : IsCharacteristicCurve ε p X) {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) :
    IsCharacteristicCurve ε p fun t => Lp.compMeasurePreserving φ hφ (X t) := by
  let L : Lp V 2 P →L[ℝ] Lp V 2 P' := (Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap
  have hL (Z : Lp V 2 P) : L Z = Lp.compMeasurePreserving φ hφ Z := rfl
  refine .of_eq_add_integral hε ?_ fun t ht => ?_
  · simp only [← hL]
    exact L.continuous.comp_continuousOn h.continuousOn
  · have hi : IntervalIntegrable (fun s => drift (ε s) p (X s)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (h.continuousOn_drift hε).mono Icc_subset_Ici_self
    have e := congrArg L (h.eq_add_integral ht)
    rw [map_add, ← L.intervalIntegral_comp_comm hi] at e
    simpa only [hL, drift_compMeasurePreserving] using e

/-- the identity as an element of `L²(q)` -/
@[expose] def idLp (q : PTwo V) : Lp V 2 q.meas := (show MemLp (fun x : V => x) 2 q.meas from q.memLp_id).toLp _

theorem coeFn_idLp (q : PTwo V) : idLp q =ᵐ[q.meas] fun x => x := MemLp.coeFn_toLp _

theorem lawOf_idLp (q : PTwo V) : lawOf (idLp q) = q :=
  PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr (coeFn_idLp q)).trans Measure.map_id))

/-- every characteristic curve is a relabelling of the one starting at the identity of its initial law -/
theorem IsCharacteristicCurve.lawOf_eq_of_idLp {ε : ℝ → Coeff} (hε : Continuous ε) (hm : 0 < m)
    (hp : IsStronglyLogConcave m p) {W : ℝ → Lp V 2 P} (hW : IsCharacteristicCurve ε p W) {q₀ : PTwo V}
    (h : lawOf (W 0) = q₀) {Z : ℝ → Lp V 2 q₀.meas} (hZ0 : Z 0 = idLp q₀) (hZ : IsCharacteristicCurve ε p Z) {t : ℝ}
    (ht : 0 ≤ t) : lawOf (W t) = lawOf (Z t) := by
  have hφ : MeasurePreserving (W 0) P q₀.meas := h ▸ measurePreserving_lawOf (W 0)
  have e0 : W 0 = Lp.compMeasurePreserving (W 0) hφ (Z 0) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (Z 0) hφ,
      hφ.quasiMeasurePreserving.ae (hZ0 ▸ coeFn_idLp q₀)] with w h1 h2
    rw [h1, Function.comp_apply, h2]
  rw [hW.eqOn hε hm hp (hZ.comp hε hφ) e0 ht, lawOf_compMeasurePreserving]

/-- the laws of characteristic curves depend only on the initial law, whatever the spaces of labels -/
theorem lawOf_eq_of_lawOf_zero_eq {ε : ℝ → Coeff} (hε : Continuous ε) (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    {X : ℝ → Lp V 2 P} {Y : ℝ → Lp V 2 P'} (hX : IsCharacteristicCurve ε p X) (hY : IsCharacteristicCurve ε p Y)
    (h0 : lawOf (X 0) = lawOf (Y 0)) {t : ℝ} (ht : 0 ≤ t) : lawOf (X t) = lawOf (Y t) := by
  obtain ⟨Z, hZ0, hZ⟩ := exists_isCharacteristicCurve hε hm hp (idLp (lawOf (X 0)))
  rw [hX.lawOf_eq_of_idLp hε hm hp rfl hZ0 hZ ht, hY.lawOf_eq_of_idLp hε hm hp h0.symm hZ0 hZ ht]

/-- existence of a flow from every initial law -/
theorem exists_isFlow {ε : ℝ → Coeff} (hε : Continuous ε) (hm : 0 < m) (hp : IsStronglyLogConcave m p) (q₀ : PTwo V) :
    ∃ q, IsFlow ε p q ∧ q 0 = q₀ := by
  obtain ⟨X, h0, hX⟩ := exists_isCharacteristicCurve hε hm hp (idLp q₀)
  exact ⟨fun t => lawOf (X t), ⟨V, inferInstance, q₀.meas, inferInstance, X, hX, fun _ _ => rfl⟩,
    by simp only [h0, lawOf_idLp]⟩

/-- **F7**, with a coefficient depending on time: a flow is represented on every space of labels carrying its initial
law -/
theorem IsFlow.exists_curve {ε : ℝ → Coeff} (hε : Continuous ε) (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    {q : ℝ → PTwo V} (hq : IsFlow ε p q) (X₀ : Lp V 2 P) (h₀ : lawOf X₀ = q 0) :
    ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve ε p X ∧ ∀ t ≥ 0, q t = lawOf (X t) := by
  obtain ⟨Ω₁, _, P₁, _, Y, hY, hYq⟩ := hq
  obtain ⟨X, h0, hX⟩ := exists_isCharacteristicCurve hε hm hp X₀
  refine ⟨X, h0, hX, fun t ht => (hYq t ht).trans ?_⟩
  exact lawOf_eq_of_lawOf_zero_eq hε hm hp hY hX (by rw [h0, h₀, hYq 0 le_rfl]) ht

/-- uniqueness of flows -/
theorem IsFlow.eqOn {ε : ℝ → Coeff} (hε : Continuous ε) (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    {q q' : ℝ → PTwo V} (hq : IsFlow ε p q) (hq' : IsFlow ε p q') (h0 : q 0 = q' 0) : EqOn q q' (Ici 0) := by
  intro t ht
  obtain ⟨X, h1, hX, hXq⟩ := hq.exists_curve hε hm hp (idLp (q 0)) (lawOf_idLp _)
  obtain ⟨Y, h2, hY, hYq⟩ := hq'.exists_curve hε hm hp (idLp (q 0)) ((lawOf_idLp _).trans h0)
  rw [hXq t ht, hYq t ht, hX.eqOn hε hm hp hY (h1.trans h2.symm) ht]

/-- exponential stability in `W₂` -/
theorem IsFlow.dist_le {ε : Coeff} (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q q' : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) (hq' : IsFlow (fun _ => ε) p q') {t : ℝ} (ht : 0 ≤ t) :
    dist (q t) (q' t) ≤ Real.exp (t / (m * ε.1)) * dist (q 0) (q' 0) := by
  obtain ⟨π, _, X₀, Y₀, -, -, -, hX₀, hY₀, hd⟩ := exists_isCoupling_norm_eq_dist (q 0) (q' 0)
  obtain ⟨X, h1, hX, hXq⟩ := hq.exists_curve continuous_const hm hp X₀ hX₀
  obtain ⟨Y, h2, hY, hYq⟩ := hq'.exists_curve continuous_const hm hp Y₀ hY₀
  rw [hXq t ht, hYq t ht, ← hd, ← h1, ← h2]
  exact (dist_lawOf_le _ _).trans (IsCharacteristicCurve.norm_sub_le hm hp hX hY ht)

/-- **F7** -/
theorem isFlow_iff (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p) (q : ℝ → PTwo V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X₀ : Lp V 2 P) (h₀ : lawOf X₀ = q 0) :
    IsFlow (fun _ => ε) p q ↔
      ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve (fun _ => ε) p X ∧ ∀ t ≥ 0, q t = lawOf (X t) :=
  ⟨fun h => h.exists_curve continuous_const hm hp X₀ h₀, fun ⟨X, _, hX, hq⟩ => ⟨Ω, _, P, _, X, hX, hq⟩⟩

/-- a flow restarted at a later time is a flow -/
theorem IsCharacteristicCurve.shift {ε : ℝ → Coeff} (hε : Continuous ε) {X : ℝ → Lp V 2 P}
    (h : IsCharacteristicCurve ε p X) {a : ℝ} (ha : 0 ≤ a) :
    IsCharacteristicCurve (fun t => ε (a + t)) p fun t => X (a + t) := by
  refine .of_eq_add_integral (hε.comp (continuous_const.add continuous_id)) ?_ fun t ht => ?_
  · exact h.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun t ht => add_nonneg ha ht
  · have hi {b : ℝ} (hb : 0 ≤ b) : IntervalIntegrable (fun s => drift (ε s) p (X s)) volume 0 b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hb]
      exact (h.continuousOn_drift hε).mono Icc_subset_Ici_self
    have hat : 0 ≤ a + t := add_nonneg ha ht
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := t) (fun s => drift (ε s) p (X s)) a
    simp only [add_zero] at e ⊢
    rw [e, h.eq_add_integral hat, h.eq_add_integral ha, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hi ha) ((hi ha).symm.trans (hi hat))]

theorem IsFlow.shift {ε : ℝ → Coeff} (hε : Continuous ε) {q : ℝ → PTwo V} (hq : IsFlow ε p q) {a : ℝ} (ha : 0 ≤ a) :
    IsFlow (fun t => ε (a + t)) p fun t => q (a + t) := by
  obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
  exact ⟨Ω₁, _, P₁, _, _, hX.shift hε ha, fun t ht => h _ (add_nonneg ha ht)⟩

end SGF
