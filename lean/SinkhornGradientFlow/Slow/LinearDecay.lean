module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.SiteSystem
import SinkhornGradientFlow.Slow.DecaySource
import SinkhornGradientFlow.Slow.ZeroMean
import SinkhornGradientFlow.Slow.RhoCurve
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Proposition C.11: decay of the linearized damped field (l. 18262–18284) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

section fubini

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {G : ℝ → Ω → ℝ} {K u : ℝ}

theorem integrable_box (hG : Measurable (Function.uncurry G)) (hK : ∀ v ∈ Icc 0 u, ∀ᵐ w ∂ν, |G v w| ≤ K) :
    Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 u)).prod ν) := by
  refine Integrable.of_bound hG.aestronglyMeasurable K ?_
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact hK v ⟨hv.1.le, hv.2⟩

/-- the mean of an integral equation -/
theorem integral_fubini (hG : Measurable (Function.uncurry G)) (hu : 0 ≤ u) (hK : ∀ v ∈ Icc 0 u, ∀ᵐ w ∂ν, |G v w| ≤ K) {a b : Ω → ℝ} (ha : Integrable a ν)
    (h : ∀ᵐ w ∂ν, b w = a w + ∫ v in (0 : ℝ)..u, G v w) : ∫ w, b w ∂ν = ∫ w, a w ∂ν + ∫ v in (0 : ℝ)..u, ∫ w, G v w ∂ν := by
  have i := integrable_box hG hK
  simp only [intervalIntegral.integral_of_le hu] at h ⊢
  have i2 : Integrable (fun w => ∫ v in Ioc 0 u, G v w) ν := i.integral_prod_right
  rw [integral_congr_ae h, integral_add ha i2, ← integral_integral_swap i]

end fubini

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection)

theorem continuous_siteA (j : Fin D.S.n × Fin D.S'.n) : Continuous fun y => siteA s y j :=
  (continuous_apply j).comp (LinearMap.continuous_of_finiteDimensional (siteA s))

theorem Space.measurable_mean (Λ : D.Space) {Φ : ℝ → Λ.Ω → ℝ} (hΦ : Measurable (Function.uncurry Φ)) : Measurable fun u => Λ.mean (Φ u) :=
  Measurable.of_eval fun j => by
  unfold Space.mean
  exact (hΦ.stronglyMeasurable.integral_prod_right (ν := Λ.P.restrict {w | (Λ.lab w).1 = j})).measurable.const_mul (D.wt j)⁻¹

theorem exists_siteA_bound : ∃ a : ℝ, 0 ≤ a ∧ ∀ y : (Fin D.S.n × Fin D.S'.n) → ℝ, ‖siteA s y‖ ≤ a * ‖y‖ :=
  ⟨‖LinearMap.toContinuousLinearMap (siteA s)‖, norm_nonneg _, fun y => (LinearMap.toContinuousLinearMap (siteA s)).le_opNorm y⟩

variable {s}

/-- the mean over a site pair of a linear integral equation -/
theorem Space.mean_of_integral (Λ : D.Space) {j : Fin D.S.n × Fin D.S'.n} {Φ : ℝ → Λ.Ω → ℝ} {b : ℝ → ℝ} {c K B u : ℝ} (hu : 0 ≤ u) (hm : Measurable (Function.uncurry Φ)) (hb : Measurable b)
    (hK : ∀ v ∈ Icc 0 u, ∀ᵐ w ∂Λ.P, |Φ v w| ≤ K) (hB : ∀ v ∈ Icc 0 u, |b v| ≤ B)
    (h : ∀ᵐ w ∂Λ.P, (Λ.lab w).1 = j → Φ u w = Φ 0 w + ∫ v in (0 : ℝ)..u, (c * Φ v w - b v)) :
    Λ.mean (Φ u) j = Λ.mean (Φ 0) j + ∫ v in (0 : ℝ)..u, (c * Λ.mean (Φ v) j - b v) := by
  have w0 := D.wt_pos j
  have bi : ∀ v ∈ Icc 0 u, Integrable (Φ v) Λ.P := fun v hv => Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable K (hK v hv)
  have hG : Measurable (Function.uncurry fun v w => c * Φ v w - b v) := (hm.const_mul _).sub (hb.comp measurable_fst)
  have bG : ∀ v ∈ Icc 0 u, ∀ᵐ w ∂Λ.P.restrict {w | (Λ.lab w).1 = j}, |c * Φ v w - b v| ≤ |c| * K + B := fun v hv => by
    refine ae_restrict_of_ae ?_
    filter_upwards [hK v hv] with w hw
    refine (abs_sub _ _).trans (add_le_add ?_ (hB v hv))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have eq : ∀ᵐ w ∂Λ.P.restrict {w | (Λ.lab w).1 = j}, Φ u w = Φ 0 w + ∫ v in (0 : ℝ)..u, (c * Φ v w - b v) := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem₀ (Λ.nullMeasurableSet_site j)] with w hw hj
    exact hw hj
  have f := integral_fubini hG hu bG (bi 0 ⟨le_rfl, hu⟩).integrableOn eq
  unfold Space.mean
  rw [f, mul_add, ← intervalIntegral.integral_const_mul]
  refine congrArg₂ _ rfl (intervalIntegral.integral_congr fun v hv => ?_)
  rw [uIcc_of_le hu] at hv
  rw [integral_sub ((bi v hv).integrableOn.const_mul _) (integrable_const _), integral_const_mul, setIntegral_const, Λ.measure_site, smul_eq_mul]
  field_simp

/-- the means over the site pairs solve a closed system -/
theorem Space.IsSol.mean_eq {Λ : D.Space} {T : ℝ} {Φ : ℝ → Λ.Ω → ℝ} (h : Λ.IsSol (Λ.Dg s) T Φ) {u : ℝ} (hu : u ∈ Icc 0 T) (j : Fin D.S.n × Fin D.S'.n) :
    Λ.mean (Φ u) j = Λ.mean (Φ 0) j + ∫ v in (0 : ℝ)..u, (-D.kappa * Λ.mean (Φ v) j - siteA s (Λ.mean (Φ v)) j) := by
  obtain ⟨K, hK⟩ := h.bound
  obtain ⟨a, a0, ha⟩ := exists_siteA_bound s
  have sub : ∀ {v}, v ∈ Icc 0 u → v ∈ Icc 0 T := fun hv => ⟨hv.1, hv.2.trans hu.2⟩
  refine Λ.mean_of_integral (b := fun v => siteA s (Λ.mean (Φ v)) j) (c := -D.kappa) (B := a * K) hu.1 h.meas ((continuous_siteA s j).measurable.comp (Λ.measurable_mean h.meas)) (fun v hv => hK v (sub hv))
    (fun v hv => (norm_le_pi_norm (siteA s (Λ.mean (Φ v))) j).trans ((ha _).trans (mul_le_mul_of_nonneg_left (Λ.mean_norm_le (hK v (sub hv))) a0))) ?_
  filter_upwards [h.eqn] with w hw hj
  rw [(hw u hu).2]
  refine congrArg _ (intervalIntegral.integral_congr fun v hv => ?_)
  rw [uIcc_of_le hu.1] at hv
  have i : Integrable (Φ v) Λ.P := Integrable.of_bound (h.meas.comp measurable_prodMk_left).aestronglyMeasurable K (hK v (sub hv))
  have e := Λ.Dg_eq (s := s) i w
  rw [hj] at e
  exact e

variable (s)
variable {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 18262–18284**: `‖e^{sDg(F)}‖_{∞→∞} ≤ C(1+s)e^{-κs}` -/
theorem linear_decay : ∃ C : ℝ, ∀ (Λ : D.Space) (T K : ℝ) (Φ : ℝ → Λ.Ω → ℝ), Λ.IsSol (Λ.Dg s) T Φ →
    (∀ᵐ w ∂Λ.P, |Φ 0 w| ≤ K) → ∀ u ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, |Φ u w| ≤ C * (1 + u) * Real.exp (-D.kappa * u) * K := by
  obtain ⟨C, C0, hC⟩ := decay_source hcs
  refine ⟨C, fun Λ T K Φ hΦ h0 u hu => ?_⟩
  have hT : 0 ≤ T := hu.1.trans hu.2
  obtain ⟨K', hK'⟩ := hΦ.bound
  have mm := Λ.measurable_mean hΦ.meas
  obtain ⟨a, a0, ha⟩ := exists_siteA_bound s
  have bi : ∀ v ∈ Icc 0 T, Integrable (Φ v) Λ.P := fun v hv => Integrable.of_bound (hΦ.meas.comp measurable_prodMk_left).aestronglyMeasurable K' (hK' v hv)
  have K0 : 0 ≤ K' := by
    obtain ⟨w, hw⟩ := (hK' 0 ⟨le_rfl, hT⟩).exists
    exact (abs_nonneg _).trans hw
  -- the means are continuous
  set h : ℝ → (Fin D.S.n × Fin D.S'.n) → ℝ := fun v => Λ.mean (Φ v) with hh
  have ii : ∀ j, IntervalIntegrable (fun v => -D.kappa * h v j - siteA s (h v) j) volume 0 T := fun j => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Measure.integrableOn_of_bounded (M := |-D.kappa| * K' + a * K') (by simp) ?_ ?_
    · exact ((((measurable_pi_apply j).comp mm).const_mul _).sub ((continuous_siteA s j).measurable.comp mm)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv' := Λ.mean_norm_le (hK' v ⟨hv.1.le, hv.2⟩)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_le_pi_norm (siteA s (h v)) j).trans ((ha _).trans (mul_le_mul_of_nonneg_left hv' a0))))
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (h v) j).trans hv') (norm_nonneg _)
  have cont : ∀ (ph g : ℝ → ℝ), IntervalIntegrable g volume 0 T → (∀ v ∈ Icc 0 T, ph v = ph 0 + ∫ r in (0 : ℝ)..v, g r) → ContinuousOn ph (Icc 0 T) := fun ph g hg he => by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
    rw [uIcc_of_le hT] at h1
    exact (h1.const_add (ph 0)).congr he
  have ch : ContinuousOn h (Icc 0 T) := continuousOn_pi.2 fun j => cont _ _ (ii j) fun v hv => hΦ.mean_eq hv j
  have cA : ∀ j, ContinuousOn (fun v => siteA s (h v) j) (Icc 0 T) := fun j => (continuous_siteA s j).comp_continuousOn ch
  have dh : ∀ v ∈ Icc 0 T, HasDerivWithinAt h (-D.kappa • h v - siteA s (h v) + 0) (Icc 0 T) v := fun v hv => by
    rw [add_zero]
    refine hasDerivWithinAt_pi.2 fun j => ?_
    exact hasDerivWithinAt_of_integral_eq hT (((continuousOn_pi.1 ch j).const_mul (-D.kappa)).sub (cA j)) (fun v hv => hΦ.mean_eq hv j) hv
  have sub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
  filter_upwards [hΦ.eqn, h0] with w hw hw0
  have eq : ∀ v ∈ Icc 0 T, Φ v w = Φ 0 w + ∫ r in (0 : ℝ)..v, (-D.kappa * Φ r w - siteA s (h r) (Λ.lab w).1) := fun v hv => by
    rw [(hw v hv).2]
    refine congrArg _ (intervalIntegral.integral_congr fun r hr => ?_)
    rw [uIcc_of_le hv.1] at hr
    exact Λ.Dg_eq (bi r ⟨hr.1, hr.2.trans hv.2⟩) w
  have cP : ContinuousOn (fun v => Φ v w) (Icc 0 T) := cont _ _ (hw T ⟨hT, le_rfl⟩).1 fun v hv => (hw v hv).2
  have dP : ∀ v ∈ Icc 0 T, HasDerivWithinAt (fun v => Φ v w) (-D.kappa * Φ v w - siteA s (h v) (Λ.lab w).1 + 0) (Icc 0 T) v := fun v hv => by
    rw [add_zero]
    exact hasDerivWithinAt_of_integral_eq hT ((cP.const_mul (-D.kappa)).sub (cA _)) eq hv
  have fin := hC u K 0 h (fun _ => 0) (Λ.lab w).1 (fun v => Φ v w) (fun _ => 0) hu.1 le_rfl (fun v hv => (dh v (sub hv)).mono sub) (fun _ _ => by simp)
    (Λ.mean_norm_le h0) (fun v hv => (dP v (sub hv)).mono sub) (fun _ _ => by simp) hw0
  rwa [mul_zero, add_zero] at fin

end SGF.SlowText.Data
