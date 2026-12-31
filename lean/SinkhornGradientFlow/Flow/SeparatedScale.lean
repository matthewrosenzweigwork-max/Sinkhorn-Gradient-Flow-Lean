module
public import SinkhornGradientFlow.Flow.MeshSeparates
public import SinkhornGradientFlow.Independent.Dilation
import SinkhornGradientFlow.Flow.FlowDilation


/-! # Return to the original units, l. 10307–10311 and 9464–9469 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {l : ℝ}

/-- the law of `l X` -/
def PTwo.scale (l : ℝ) (q : PTwo (E d)) : PTwo (E d) := (Dil.exists_scaled l q).choose

theorem PTwo.meas_scale (l : ℝ) (q : PTwo (E d)) : (PTwo.scale l q).meas = q.meas.map fun x => l • x := (Dil.exists_scaled l q).choose_spec

theorem PTwo.scale_scale (l l' : ℝ) (q : PTwo (E d)) : PTwo.scale l (PTwo.scale l' q) = PTwo.scale (l * l') q := PTwo.ext_meas (by
  rw [PTwo.meas_scale, PTwo.meas_scale, PTwo.meas_scale, Measure.map_map (Dil.measurable_smul_l l) (Dil.measurable_smul_l l')]
  congr 1; funext x; simp [smul_smul])

theorem PTwo.scale_one (q : PTwo (E d)) : PTwo.scale 1 q = q := PTwo.ext_meas (by rw [PTwo.meas_scale]; simp)

theorem PTwo.dist_scale (hl : 0 < l) (q p : PTwo (E d)) : dist (PTwo.scale l q) (PTwo.scale l p) = l * dist q p :=
  Dil.dist_scaled hl (PTwo.meas_scale l q) (PTwo.meas_scale l p)

theorem PTwo.continuous_scale (hl : 0 < l) : Continuous (PTwo.scale (d := d) l) :=
  (LipschitzWith.of_dist_le_mul (K := l.toNNReal) fun q p => by rw [PTwo.dist_scale hl, Real.coe_toNNReal _ hl.le]).continuous

theorem HasAnalyticDensity.scale (hl : 0 < l) {q : PTwo (E d)} (h : HasAnalyticDensity q.meas) : HasAnalyticDensity (PTwo.scale l q).meas := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  have ha : AnalyticOnNhd ℝ (fun x : E d => ρ (l⁻¹ • x)) univ :=
    h1.comp ((l⁻¹ • ContinuousLinearMap.id ℝ (E d)).analyticOnNhd univ) (fun _ _ => mem_univ _)
  have mρ : Measurable ρ := (continuousOn_univ.1 h1.continuousOn).measurable
  refine ⟨fun x => |(l ^ Module.finrank ℝ (E d))⁻¹| * ρ (l⁻¹ • x), analyticOnNhd_const.mul ha, fun x => mul_pos (by positivity) (h2 _), ?_⟩
  have e : q.meas.map (fun x => l • x) = ((volume : Measure (E d)).map fun x => l • x).withDensity fun x => ENNReal.ofReal (ρ (l⁻¹ • x)) := by
    rw [Dil.withDensity_map' _ (Dil.measurable_smul_l l) (by fun_prop), h3]
    congr 2; funext x; simp [inv_smul_smul₀ hl.ne']
  rw [PTwo.meas_scale, e, Measure.map_addHaar_smul _ hl.ne', withDensity_smul_measure, ← withDensity_smul _ (by fun_prop)]
  congr 1; funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (abs_nonneg _)]

/-- dilation of a separated target: lengths are multiplied by `l`, the coefficient by `l²` and the curvatures by `l⁻²` -/
theorem IsSeparated.scale (hl : 0 < l) {ε ε' : Coeff} (hε : ε'.1 = l ^ 2 * ε.1) {m L r : ℝ} {p : PTwo (E d)} (h : IsSeparated ε m L r p) :
    IsSeparated ε' (m / l ^ 2) (L / l ^ 2) (l * r) (PTwo.scale l p) := by
  obtain ⟨B, 𝒰, φ, ⟨⟨c, ρ, hρ, rfl⟩, q₀, hq₀, hq₁⟩, h2, h3, ⟨K, hK⟩, h5, h6⟩ := h
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have e1 (q : PTwo (E d)) : PTwo.scale l⁻¹ (PTwo.scale l q) = q := by rw [PTwo.scale_scale, inv_mul_cancel₀ hl.ne', PTwo.scale_one]
  have e2 (q : PTwo (E d)) : PTwo.scale l (PTwo.scale l⁻¹ q) = q := by rw [PTwo.scale_scale, mul_inv_cancel₀ hl.ne', PTwo.scale_one]
  refine ⟨Metric.ball (PTwo.scale l c) (l * ρ), PTwo.scale l⁻¹ ⁻¹' 𝒰, fun x => l * φ (l⁻¹ • x),
    ⟨⟨_, _, by positivity, rfl⟩, PTwo.scale l q₀, ?_, hq₁.scale hl⟩, h2.preimage (PTwo.continuous_scale hl'), by rwa [mem_preimage, e1],
    ⟨l * K, fun x => ?_⟩, ?_, fun p' hp' q hq hq0 t ht => ?_⟩
  · rw [Metric.mem_ball, PTwo.dist_scale hl]; exact mul_lt_mul_of_pos_left (Metric.mem_ball.1 hq₀) hl
  · rw [abs_mul, abs_of_pos hl]; exact mul_le_mul_of_nonneg_left (hK _) hl.le
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := mul_le_mul_of_nonneg_left (h5.dist_le_mul (l⁻¹ • x) (l⁻¹ • y)) hl.le
    rw [dist_smul₀, Real.norm_of_nonneg hl'.le, NNReal.coe_one, one_mul, mul_inv_cancel_left₀ hl.ne'] at this
    rwa [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hl, ← Real.dist_eq, NNReal.coe_one, one_mul]
  · -- the flow in the old units
    have f0 : p'.meas = (PTwo.scale l⁻¹ p').meas.map fun x => l • x := by rw [← PTwo.meas_scale, e2]
    obtain ⟨d1, _, d3, d4⟩ := flow_dilation hl f0
    have hq' : IsFlow (fun _ => ε) (PTwo.scale l⁻¹ p') fun t => PTwo.scale l⁻¹ (q t) :=
      (d1 (fun _ => ε) (fun _ => ε') (fun _ => hε) _ q fun t _ => by rw [← PTwo.meas_scale, e2]).2 hq
    obtain ⟨g1, g2⟩ := h6 (PTwo.scale l⁻¹ p') ⟨hp'.1, (d3 2 m L le_rfl).2 hp'.2⟩ _ hq' (by
      rw [Metric.mem_ball] at hq0 ⊢
      rw [← e2 (q 0), PTwo.dist_scale hl] at hq0
      exact lt_of_mul_lt_mul_left hq0 hl.le) t ht
    have g3 : gap (fun x => l * φ (l⁻¹ • x)) (q t) p' = l * gap φ (PTwo.scale l⁻¹ (q t)) (PTwo.scale l⁻¹ p') := by
      have i (r : PTwo (E d)) : ∫ x, l * φ (l⁻¹ • x) ∂r.meas = l * ∫ x, φ x ∂(PTwo.scale l⁻¹ r).meas := by
        rw [integral_const_mul, PTwo.meas_scale, integral_map (Dil.measurable_smul_l _).aemeasurable h5.continuous.aestronglyMeasurable]
      rw [gap, gap, i, i, mul_sub]
    rw [g3, d4 (PTwo.scale l⁻¹ (q t)) (q t) (by rw [← PTwo.meas_scale, e2])]
    exact ⟨mul_le_mul_of_nonneg_left g1 hl.le, mul_le_mul_of_nonneg_left g2 hl.le⟩

end SGF
