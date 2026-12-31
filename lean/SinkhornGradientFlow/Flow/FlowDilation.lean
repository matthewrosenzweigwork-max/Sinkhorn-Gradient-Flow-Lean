module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Independent.Dilation
import SinkhornGradientFlow.Flow.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-! # Dilation of flows, iterations, the class `C_{m,L}` and `W₁`, l. 414–415, 8776 and 9464–9469 (N172) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {l : ℝ} {p p' : PTwo V}

theorem lawOf_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (l : ℝ) (Z : Lp V 2 P) :
    (lawOf (l • Z)).meas = (lawOf Z).meas.map fun x => l • x := by
  rw [lawOf_meas, lawOf_meas, Measure.map_map (Dil.measurable_smul_l l) (Lp.stronglyMeasurable Z).measurable]
  exact Measure.map_congr (Lp.coeFn_smul l Z)

theorem IsFlow.dilate (hl : 0 < l) (hp : p'.meas = p.meas.map fun x => l • x) {e e' : ℝ → Coeff} (he : ∀ t, (e' t).1 = l ^ 2 * (e t).1)
    {q q' : ℝ → PTwo V} (hq : ∀ t ≥ 0, (q' t).meas = (q t).meas.map fun x => l • x) (h : IsFlow e p q) : IsFlow e' p' q' := by
  obtain ⟨Ω, _, P, _, X, ⟨W, hW, hX⟩, hXq⟩ := h
  refine ⟨Ω, inferInstance, P, inferInstance, fun t => l • X t, ⟨fun t => l • W t, fun t ht => ?_, fun t ht => ⟨(hX t ht).1.smul l, ?_⟩⟩, fun t ht => ?_⟩
  · filter_upwards [hW t ht, Lp.coeFn_smul l (W t), Lp.coeFn_smul l (X t)] with w h1 h2 h3
    rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1]
    exact (((Dil.dilation_aux hl (he t)).2 _ _ _ _ (lawOf_smul l (X t)) hp).2.2.2.2.1 _).symm
  · rw [intervalIntegral.integral_smul, ← smul_add, ← (hX t ht).2]
  · exact PTwo.ext_meas (by rw [hq t ht, lawOf_smul, hXq t ht])

theorem iterate_dilate (hl : 0 < l) (hp : p'.meas = p.meas.map fun x => l • x) {ε ε' : Coeff} (hε : ε'.1 = l ^ 2 * ε.1)
    {q q' : PTwo V} (hq : q'.meas = q.meas.map (fun x => l • x)) (h : ℕ → ℝ) (k : ℕ) :
    (iterate ε' p' h q' k).meas = (iterate ε p h q k).meas.map fun x => l • x := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    have hv := ((Dil.dilation_aux hl hε).2 _ _ _ _ ih hp).2.2.2.2.1
    have m1 (ε : Coeff) (q p : PTwo V) : Measurable fun x : V => x + h k • velocity ε q p x := measurable_id.add ((measurable_velocity ε q p).const_smul (h k))
    rw [iterate, iterate, step_meas, step_meas, ih, Measure.map_map (m1 _ _ _) (Dil.measurable_smul_l l), Measure.map_map (Dil.measurable_smul_l l) (m1 _ _ _)]
    congr 1; funext x
    simp only [Function.comp_apply, hv, smul_add, smul_comm (h k) l]

theorem tilted_ofReal_smul {Ω : Type*} [MeasurableSpace Ω] {c : ℝ} (hc : 0 < c) (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    (ENNReal.ofReal c • μ).tilted f = μ.tilted f := by
  rw [Measure.tilted, Measure.tilted, withDensity_smul_measure, integral_smul_measure, ← withDensity_smul _ (by fun_prop)]
  refine congrArg _ (funext fun y => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_ofReal hc.le, smul_eq_mul, ← ENNReal.ofReal_mul hc.le, ← mul_div_assoc, mul_div_mul_left _ _ hc.ne']

theorem HasPotential.dilate_smul {U : V → ℝ} (hU : Measurable U) (h : HasPotential p U) (hl : 0 < l) (hp : p'.meas = p.meas.map fun x => l • x) :
    HasPotential p' fun x => U (l⁻¹ • x) := by
  have hm := Dil.measurable_smul_l (V := V) l
  have hf : Measurable fun y : V => -U (l⁻¹ • y) := (hU.comp (Dil.measurable_smul_l _)).neg
  have e1 : (volume.tilted fun x => -U x).map (fun x : V => l • x) = ((volume : Measure V).map fun x => l • x).tilted fun y => -U (l⁻¹ • y) := by
    rw [Dil.tilted_map' _ hm hf]
    congr 2; funext x
    simp [inv_smul_smul₀ hl.ne']
  rw [HasPotential, hp, h, e1, Measure.map_addHaar_smul _ hl.ne', tilted_ofReal_smul (by positivity) _ hf]

theorem hessian_dilate_smul {U : V → ℝ} (hU : ContDiff ℝ 2 U) (r : ℝ) (x v : V) :
    iteratedFDeriv ℝ 2 (fun x => U (r • x)) x ![v, v] = r ^ 2 * iteratedFDeriv ℝ 2 U (r • x) ![v, v] := by
  let T : V →L[ℝ] V := r • ContinuousLinearMap.id ℝ V
  have h1 := T.iteratedFDeriv_comp_right (i := 2) hU x (by norm_num)
  have e : (fun y => U (r • y)) = U ∘ T := rfl
  rw [e, h1, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e2 : (fun i => T (![v, v] i)) = fun i => r • ![v, v] i := rfl
  rw [e2, (iteratedFDeriv ℝ 2 U (T x)).map_smul_univ (fun _ => r)]
  simp [T]

theorem targetClass_dilate (hl : 0 < l) (hp : p'.meas = p.meas.map fun x => l • x) {k : ℕ∞} {m L : ℝ} (hk : 2 ≤ k) (h : p ∈ targetClass k m L) :
    p' ∈ targetClass k (m / l ^ 2) (L / l ^ 2) := by
  obtain ⟨U, hU, h1, h2, h3⟩ := h
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by exact WithTop.coe_le_coe.2 hk)
  refine ⟨fun x => U (l⁻¹ • x), hU.comp (contDiff_const_smul _), fun x v => ?_, fun x v => ?_, h3.dilate_smul hU.continuous.measurable hl hp⟩
  · rw [hessian_dilate_smul hU2, inv_pow, div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 _ v) (by positivity)
  · rw [hessian_dilate_smul hU2, inv_pow, div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 _ v) (by positivity)

theorem W1_dilate_le (hl : 0 < l) (hp : p'.meas = p.meas.map fun x => l • x) {q q' : PTwo V} (hq : q'.meas = q.meas.map (fun x => l • x)) :
    W1 q' p' ≤ l * W1 q p := by
  obtain ⟨π, hπ, h1⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 1) (by norm_num) (by norm_num) q.meas p.meas ⟨_, isCoupling_prod q.meas p.meas⟩
  have h2 : wassersteinEDist 1 q.meas p.meas ≠ ⊤ :=
    ne_top_of_le_ne_top (WassersteinSpace.wassersteinEDist_ne_top measurable_edist q p) (wassersteinEDist_mono_exponent (by norm_num) _ _)
  have hm := (Dil.measurable_smul_l (V := V) l).aemeasurable (μ := q.meas)
  have h3 := wassersteinEDist_map_le_eLpNorm_of_measurable_edist (p := 1) hπ measurable_edist hm ((Dil.measurable_smul_l (V := V) l).aemeasurable)
  have h4 : (fun z : V × V => edist (l • z.1) (l • z.2)) = fun z => ENNReal.ofReal l * edist z.1 z.2 := funext fun z => by
    rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hl.le]
  have h5 : eLpNorm (fun z : V × V => edist (l • z.1) (l • z.2)) 1 π = ENNReal.ofReal l * wassersteinEDist 1 q.meas p.meas := by
    rw [h4, ← h1, eLpNorm_one_eq_lintegral_eNorm (measurable_edist.const_mul _).aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    exact lintegral_const_mul _ measurable_edist
  rw [h5, ← hq, ← hp] at h3
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le] at h6

/-- **l. 414–415, 8776 and 9464–9469**: multiplying all lengths by `l` and the coefficient by `l²` maps flows to flows and iterations to iterations with the same times
and steps, maps `C_{m,L}` to `C_{m/l², L/l²}` and multiplies `W₁` by `l`. The statements about plans, velocities, `S_ε` and `W₂` are F11 `dilation` -/
theorem flow_dilation {l : ℝ} (hl : 0 < l) {p p' : PTwo V} (hp : p'.meas = p.meas.map fun x => l • x) :
    (∀ e e' : ℝ → Coeff, (∀ t, (e' t).1 = l ^ 2 * (e t).1) → ∀ q q' : ℝ → PTwo V, (∀ t ≥ 0, (q' t).meas = (q t).meas.map fun x => l • x) →
      (IsFlow e p q ↔ IsFlow e' p' q')) ∧
    (∀ ε ε' : Coeff, ε'.1 = l ^ 2 * ε.1 → ∀ q q' : PTwo V, q'.meas = q.meas.map (fun x => l • x) → ∀ (h : ℕ → ℝ) (k : ℕ),
      (iterate ε' p' h q' k).meas = (iterate ε p h q k).meas.map fun x => l • x) ∧
    (∀ (k : ℕ∞) (m L : ℝ), 2 ≤ k → (p ∈ targetClass k m L ↔ p' ∈ targetClass k (m / l ^ 2) (L / l ^ 2))) ∧
    ∀ q q' : PTwo V, q'.meas = q.meas.map (fun x => l • x) → W1 q' p' = l * W1 q p := by
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have hp' := Dil.scaled_back hl.ne' hp
  refine ⟨fun e e' he q q' hq => ⟨fun h => h.dilate hl hp he hq, fun h => h.dilate hl' hp' (fun t => ?_) fun t ht => Dil.scaled_back hl.ne' (hq t ht)⟩,
    fun ε ε' hε q q' hq h k => iterate_dilate hl hp hε hq h k,
    fun k m L hk => ⟨fun h => targetClass_dilate hl hp hk h, fun h => ?_⟩, fun q q' hq => le_antisymm (W1_dilate_le hl hp hq) ?_⟩
  · rw [he]; field_simp
  · have := targetClass_dilate hl' hp' hk h
    rwa [inv_pow, div_inv_eq_mul, div_inv_eq_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at this
  · have := mul_le_mul_of_nonneg_left (W1_dilate_le hl' hp' (Dil.scaled_back hl.ne' hq)) hl.le
    rwa [mul_inv_cancel_left₀ hl.ne'] at this

end SGF
