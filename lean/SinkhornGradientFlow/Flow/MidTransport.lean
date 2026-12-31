module
public import SinkhornGradientFlow.Flow.MidDensity
public import SinkhornGradientFlow.Flow.HeatDensity
import SinkhornGradientFlow.Flow.MidFisher
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # (sh:mid) and (sh:heat), l. 9600–9640: the midpoint and the heat flow

`W₂(r_q, H_{ε/2} q) ≤ (ε/4) √I(r_q)`, `∫ log A_q dq ≤ ½ ∫ r_q log r_q` with `log A_q(x) = (f(x) - |x|²/2)/ε - (d/4) log(2πε)`, and
`W₂(r_q, H_{ε/2} r_q) ≤ (ε/4) √I(r_q)`; hence `W₂(H_{ε/2} r_q, H_ε q) ≤ (ε/4) √I(r_q)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ}

/-- `log A_q(x)`; the normalised potential of the self plan -/
def logA (ε : Coeff) (f : E d → ℝ) (x : E d) : ℝ := (f x - ‖x‖ ^ 2 / 2) / ε.1 - d / 4 * Real.log (2 * Real.pi * ε.1)

theorem IsDualPair.integrable_logA (h : IsDualPair ε q q f f) : Integrable (logA ε f) q.meas :=
  ((((isDualPair_spec ε q q).2.2 f f h).1.sub ((q.memLp_id.integrable_norm_pow two_ne_zero).div_const 2)).div_const _).sub (integrable_const _)

section
variable (h : IsDualPair ε q q f f)
include h

/-- the joint law of `X` and the midpoint -/
theorem IsDualPair.map_fst_mid : (midSpace ε q).map (fun w => (w.1.1, smoothMidpoint ε w)) =
    (q.meas ⊗ₘ heatRow d (ε.1 / 2)).withDensity fun z => ENNReal.ofReal (Real.exp ((2⁻¹ : ℝ) * midLog ε q f z.2 - logA ε f z.1)) := by
  have hε := ε.2
  have mf := h.measurable_left
  have ml : Measurable (midLog ε q f) := h.contDiff_midLog.continuous.measurable
  have mZ := measurable_smoothMidpoint (V := E d) ε
  have mA : Measurable (logA ε f) := by unfold logA; fun_prop
  rw [compProd_heatRow_withDensity (by positivity) _ (k := fun z => (2⁻¹ : ℝ) * midLog ε q f z.2 - logA ε f z.1) (by fun_prop)]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), h.lintegral_midSpace (F := fun p => F (p.2.1, p.1)) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_prod_symm _ (by fun_prop)]
  refine lintegral_congr fun z => ?_
  have hw : Measurable fun x => midWeight ε z x := by unfold midWeight; fun_prop
  have e1 (x : E d) : ∫⁻ x', midConst (E d) ε * (midWeight ε z x * midWeight ε z x') * F (x, z) ∂selfFactor ε q f =
      midConst (E d) ε * midMass ε q f z * (midWeight ε z x * F (x, z)) := by
    rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ hw, midMass]; ring
  simp only [e1]
  have hwF : Measurable fun x => midWeight ε z x * F (x, z) := hw.mul (by fun_prop)
  rw [lintegral_const_mul _ hwF, selfFactor, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hwF, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [h.midMass_eq_exp, midConst, midWeight, Real.rpow_def_of_pos (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rw [show ∀ a b c D : ℝ≥0∞, a * (b * (c * D)) = (a * b * c) * D from fun a b c D => by ring, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  have l1 : Real.log (2 / (Real.pi * ε.1)) = Real.log 2 - Real.log (Real.pi * ε.1) := Real.log_div (by norm_num) (by positivity)
  have l2 : Real.log (2 * Real.pi * ε.1) = Real.log 2 + Real.log (Real.pi * ε.1) := by rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
  have l3 : 2 * Real.pi * (ε.1 / 2) = Real.pi * ε.1 := by ring
  rw [midLog, logA, l3, l1, l2, finrank_euclideanSpace_fin, norm_sub_rev z x]
  field_simp
  ring

theorem IsDualPair.gradient_half_midLog (z : E d) :
    ‖∇ (fun z => (2⁻¹ : ℝ) * midLog ε q f z) z‖ ^ 2 = 4⁻¹ * ‖∇ (midLog ε q f) z‖ ^ 2 := by
  have : ∇ (fun z => (2⁻¹ : ℝ) * midLog ε q f z) z = (2⁻¹ : ℝ) • ∇ (midLog ε q f) z := by
    rw [gradient, gradient, fderiv_const_mul (h.contDiff_midLog.differentiable (by simp) z), map_smul]
  rw [this, norm_smul, mul_pow]; norm_num

omit h in
theorem fst_map_fst_mid (ε : Coeff) (q : PTwo (E d)) : ((midSpace ε q).map fun w => (w.1.1, smoothMidpoint ε w)).fst = q.meas := by
  have mZ := measurable_smoothMidpoint (V := E d) ε
  rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  exact ((isCoupling_optimalPlan ε q q).measurePreserving_fst.comp (measurePreserving_pair q ε)).map_eq

omit h in
theorem snd_map_fst_mid (ε : Coeff) (q : PTwo (E d)) :
    (midLaw ε q).meas = ((midSpace ε q).map fun w => (w.1.1, smoothMidpoint ε w)).snd := by
  have mZ := measurable_smoothMidpoint (V := E d) ε
  rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), midLaw_meas]; rfl

/-- **(sh:mid)** -/
theorem IsDualPair.mid_transport :
    dist (midLaw ε q) (PTwo.heat (ε.1 / 2) q) ^ 2 ≤ (ε.1 / 4) ^ 2 * ∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas ∧
    Integrable (midLog ε q f) (midLaw ε q).meas ∧
    ∫ x, logA ε f x ∂q.meas ≤ 2⁻¹ * ∫ z, midLog ε q f z ∂(midLaw ε q).meas := by
  have hε := ε.2
  have mf := h.measurable_left
  have mZ := measurable_smoothMidpoint (V := E d) ε
  have mA : Measurable (logA ε f) := by unfold logA; fun_prop
  have hp : IsProbabilityMeasure ((midSpace ε q).map fun w => (w.1.1, smoothMidpoint ε w)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  obtain ⟨h1, h2, h3, h4⟩ := heat_transport_entropy (φ := fun z => (2⁻¹ : ℝ) * midLog ε q f z) (c := logA ε f) (fst_map_fst_mid ε q)
    (snd_map_fst_mid ε q) (half_pos hε) (contDiff_const.mul (h.contDiff_midLog.of_le (by simp))) mA h.map_fst_mid
    (by simp only [h.gradient_half_midLog]; exact h.fisher_mid.1.const_mul _) h.integrable_logA
  simp only [h.gradient_half_midLog] at h4
  simp only [integral_const_mul] at h2 h3 h4
  refine ⟨?_, (h1.const_mul 2).congr (ae_of_all _ fun z => by ring), by linarith⟩
  refine h3.trans (h4.trans (le_of_eq ?_)); ring

/-- the two steps from `H_{ε/2} q` and from `r_q` together -/
theorem IsDualPair.dist_mid_heat_le : dist (midLaw ε q) (PTwo.heat ε.1 q) ≤
    ε.1 / 2 * √(∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas) := by
  have hε := ε.2
  set I := ∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have h1 : dist (midLaw ε q) (PTwo.heat (ε.1 / 2) q) ≤ ε.1 / 4 * √I :=
    (sq_le_sq₀ dist_nonneg (by positivity)).1 (by rw [mul_pow, Real.sq_sqrt hI]; exact h.mid_transport.1)
  have h0 := dist_heat_self_le (h := ε.1 / 4) (by positivity) (h.contDiff_midLog.of_le (by simp)) h.midLaw_eq h.fisher_mid.1
  have h2 : dist (midLaw ε q) (PTwo.heat (2 * (ε.1 / 4)) (midLaw ε q)) ≤ ε.1 / 4 * √I :=
    (sq_le_sq₀ dist_nonneg (by positivity)).1 (by rw [mul_pow, Real.sq_sqrt hI]; exact h0)
  rw [show 2 * (ε.1 / 4) = ε.1 / 2 by ring] at h2
  have h3 := PTwo.dist_heat_heat_le (ε.1 / 2) (midLaw ε q) (PTwo.heat (ε.1 / 2) q)
  rw [PTwo.heat_heat (by positivity) (by positivity), add_halves] at h3
  have := dist_triangle (midLaw ε q) (PTwo.heat (ε.1 / 2) (midLaw ε q)) (PTwo.heat ε.1 q)
  linarith

end
end SGF
