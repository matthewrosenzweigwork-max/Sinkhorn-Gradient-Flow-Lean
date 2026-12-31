module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Plans.Step
import SinkhornGradientFlow.Flow.IterExpMoments
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Plans.ConditionalMeanSpec
import SinkhornGradientFlow.Plans.SelfPlan
import SinkhornGradientFlow.Plans.Moments
import SinkhornGradientFlow.Scales.Potential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Moments of the target and of the iteration, uniformly in the step and the index (l. 12061–12083) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

/-- **l. 12061 and l. 12263**: `p(y) ≤ C e^{-c y²}` with constants that do not depend on the target, and the common Gaussian moment
bound of all targets that l. 12263 uses -/
theorem target_gaussian : ∃ c C : ℝ, 0 < c ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p →
    (∀ y, lineDensity U y ≤ C * Real.exp (-(c * y ^ 2))) ∧ GaussianMomentLE c C p.meas := by
  have hs : 1 ≤ √(Real.pi / (1 / 16)) := Real.one_le_sqrt.2 (by have := Real.pi_gt_three; linarith)
  refine ⟨1 / 16, Real.exp (49 / 4) * √(Real.pi / (1 / 16)), by norm_num, fun U p h => ?_⟩
  have hm := abs_le.1 h.abs_mode_le
  have b : ∀ y, lineDensity U y ≤ Real.exp (49 / 4) * Real.exp (-(1 / 8 * y ^ 2)) := fun y => by
    refine (h.density_le y).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (y - 2 * mode U), hm.1, hm.2]
  refine ⟨fun y => (b y).trans ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc Real.exp (-(1 / 8 * y ^ 2)) ≤ Real.exp (-(1 / 16 * y ^ 2)) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hs
  · have mU := h.continuous_density.measurable
    rw [GaussianMomentLE, h.potential.meas_eq_density, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have ig : Integrable fun y : ℝ => Real.exp (49 / 4) * Real.exp (-(1 / 16) * y ^ 2) := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
    have e : ∫ y : ℝ, Real.exp (49 / 4) * Real.exp (-(1 / 16) * y ^ 2) = Real.exp (49 / 4) * √(Real.pi / (1 / 16)) := by
      rw [integral_const_mul, integral_gaussian]
    rw [← e, ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun y => by positivity)]
    refine lintegral_mono fun y => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (h.density_pos y).le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (b y) (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add, Real.norm_eq_abs, sq_abs]
    congr 2; ring

/-- **l. 12063–12068**: the self plan: `E e^{(X-X')²/(4ε)} ≤ √2` and `‖X - X'‖_j ≤ C √(ε j)` for `j ≥ 2`, for every law -/
theorem self_plan_moments : ∃ C : ℝ, ∀ (ε : Coeff) (q : PTwo ℝ),
    ∫⁻ z, ENNReal.ofReal (Real.exp ((z.1 - z.2) ^ 2 / (4 * ε.1))) ∂optimalPlan ε q q ≤ ENNReal.ofReal √2 ∧
    ∀ j : ℝ, 2 ≤ j → eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal j) (optimalPlan ε q q) ≤
      ENNReal.ofReal (C * √(ε.1 * j)) := by
  refine ⟨√2 * √√2, fun ε q => ?_⟩
  have hε := ε.2
  have a0 : 0 < 1 / (4 * ε.1) := by positivity
  have h1 := lintegral_exp_sq_sub_le ε q a0 (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have e1 : (1 - 2 * (1 / (4 * ε.1)) * ε.1) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) = √2 := by
    have : 1 - 2 * (1 / (4 * ε.1)) * ε.1 = 2⁻¹ := by field_simp; norm_num
    rw [this, Module.finrank_self, Nat.cast_one, Real.inv_rpow zero_le_two, neg_div, Real.rpow_neg zero_le_two, inv_inv, Real.sqrt_eq_rpow]
  rw [e1] at h1
  have h2 : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.exp (1 / (4 * ε.1) * (z.1 - z.2) ^ 2)) ∂optimalPlan ε q q ≤ ENNReal.ofReal √2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  refine ⟨?_, fun j hj => ?_⟩
  · refine (lintegral_congr fun z => ?_).trans_le h2
    rw [div_eq_inv_mul, one_div]
  · refine (eLpNorm_le_of_exp_sq (by fun_prop) a0 (Real.one_le_sqrt.2 one_le_two) h2 hj).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have : j / (2 * (1 / (4 * ε.1))) = 2 * (ε.1 * j) := by field_simp; ring
    rw [this, Real.sqrt_mul zero_le_two]
    ring

/-- Jensen's inequality for the conditional mean in `L^r` -/
theorem eLpNorm_condMean_le (ε : Coeff) (q ν : PTwo ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (condMean ε q ν) r q.meas ≤ eLpNorm (fun y : ℝ => y) r ν.meas := by
  have hc := isCoupling_optimalPlan ε q ν
  have mf : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (optimalPlan ε q ν) q.meas := ⟨measurable_fst, hc.fst_eq⟩
  have ms : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (optimalPlan ε q ν) ν.meas := ⟨measurable_snd, hc.snd_eq⟩
  have h := eLpNorm_condExp_le_eLpNorm (m := MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance) (μ := optimalPlan ε q ν) (Prod.snd : ℝ × ℝ → ℝ) hr
  rw [eLpNorm_congr_ae (condExp_snd_optimalPlan ε q ν)] at h
  exact ((eLpNorm_comp_measurePreserving (measurable_condMean ε q ν).aestronglyMeasurable mf).symm.trans_le h).trans_eq
    (eLpNorm_comp_measurePreserving (g := fun y : ℝ => y) aestronglyMeasurable_id ms)

/-- Jensen's inequality for `X - E[Y | X]` in `L^r` -/
theorem eLpNorm_sub_condMean_le_plan (ε : Coeff) (q ν : PTwo ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fun x => x - condMean ε q ν x) r q.meas ≤ eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) r (optimalPlan ε q ν) := by
  have hc := isCoupling_optimalPlan ε q ν
  have mf : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (optimalPlan ε q ν) q.meas := ⟨measurable_fst, hc.fst_eq⟩
  have ms : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (optimalPlan ε q ν) ν.meas := ⟨measurable_snd, hc.snd_eq⟩
  have : IsProbabilityMeasure (optimalPlan ε q ν) := hc.isProbabilityMeasure
  have i1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) (optimalPlan ε q ν) := mf.integrable_comp_of_integrable q.integrable_id
  have i2 : Integrable (Prod.snd : ℝ × ℝ → ℝ) (optimalPlan ε q ν) := ms.integrable_comp_of_integrable ν.integrable_id
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) := measurable_fst.comap_le
  have e : (optimalPlan ε q ν)[fun z : ℝ × ℝ => z.1 - z.2 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[optimalPlan ε q ν] fun z => z.1 - condMean ε q ν z.1 := by
    have h1 := condExp_sub i1 i2 (MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance)
    have h2 := condExp_of_stronglyMeasurable hm (comap_measurable (Prod.fst : ℝ × ℝ → ℝ)).stronglyMeasurable i1
    filter_upwards [h1, condExp_snd_optimalPlan ε q ν] with z h3 h4
    refine Eq.trans h3 ?_
    rw [Pi.sub_apply, h4, h2]
  have h := eLpNorm_condExp_le_eLpNorm (m := MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance) (μ := optimalPlan ε q ν) (fun z : ℝ × ℝ => z.1 - z.2) hr
  rw [eLpNorm_congr_ae e] at h
  exact (eLpNorm_comp_measurePreserving (g := fun x => x - condMean ε q ν x) (measurable_id.sub (measurable_condMean ε q ν)).aestronglyMeasurable mf).symm.trans_le h

/-- **l. 12071–12074, (sc:induct), and l. 12079–12080**: one update, and all updates with steps in `[0,1]`. The constant is
absolute: it depends neither on the laws, nor on `ε`, `j`, the steps or the index -/
theorem moment_induction : ∃ C : ℝ, ∀ (ε : Coeff) (q p : PTwo ℝ) (j : ℝ), 2 ≤ j →
    (∀ h ∈ Icc (0 : ℝ) 1, eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (step ε p h q).meas ≤
      ENNReal.ofReal (1 - h) * eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) q.meas +
        ENNReal.ofReal h * (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) p.meas + ENNReal.ofReal (C * √(ε.1 * j)))) ∧
    ∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ,
      eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (iterate ε p h q k).meas ≤
        max (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) q.meas)
          (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) p.meas + ENNReal.ofReal (C * √(ε.1 * j))) := by
  obtain ⟨C, hC⟩ := self_plan_moments
  refine ⟨C, fun ε q p j hj => ?_⟩
  have r1 : 1 ≤ ENNReal.ofReal j := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have one : ∀ q : PTwo ℝ, ∀ h ∈ Icc (0 : ℝ) 1, eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (step ε p h q).meas ≤
      ENNReal.ofReal (1 - h) * eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) q.meas +
        ENNReal.ofReal h * (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) p.meas + ENNReal.ofReal (C * √(ε.1 * j))) := fun q h hh => by
    have mV := measurable_velocity ε q p
    have mT : Measurable fun x => x + h • velocity ε q p x := measurable_id.add (mV.const_smul h)
    have s : ∀ {c : ℝ} (_ : 0 ≤ c) (f : ℝ → ℝ), eLpNorm (fun u => c * f u) (ENNReal.ofReal j) q.meas = ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal j) q.meas := fun {c} hc f => by
      rw [← Real.eNorm_of_nonneg hc, ← eLpNorm_const_smul]; rfl
    have e : (fun x => x + h • velocity ε q p x) = (fun x => (1 - h) * x) + ((fun x => h * condMean ε q p x) + fun x => h * (x - condMean ε q q x)) := by
      funext x; simp only [Pi.add_apply, velocity, smul_eq_mul]; ring
    have e0 := eLpNorm_map_measure (p := ENNReal.ofReal j) (g := fun x : ℝ => x) aestronglyMeasurable_id mT.aemeasurable (μ := q.meas)
    rw [step_meas, e0]
    change eLpNorm (fun x => x + h • velocity ε q p x) _ _ ≤ _
    rw [e]
    refine (eLpNorm_add_le r1).trans (add_le_add (s (by linarith [hh.2]) _).le ((eLpNorm_add_le r1).trans ?_))
    rw [s hh.1, s hh.1, mul_add]
    exact add_le_add (mul_le_mul_right (eLpNorm_condMean_le ε q p r1) _) (mul_le_mul_right ((eLpNorm_sub_condMean_le_plan ε q q r1).trans ((hC ε q).2 j hj)) _)
  refine ⟨one q, fun h hh k => ?_⟩
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    refine (one _ (h k) (hh k)).trans ?_
    refine (add_le_add (mul_le_mul_right ih _) (mul_le_mul_right (le_max_right (eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) q.meas) _) _)).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith [(hh k).2]) (hh k).1, sub_add_cancel, ENNReal.ofReal_one, one_mul]

/-- **l. 12075–12083**: under a common Gaussian moment bound of the initial law and the target, the moments and the
Gaussian moment of every iterate are bounded uniformly in the step and the index. `C₁` depends on the bound and on an
upper bound `E` of `ε` only -/
theorem gaussian_moment_iterate (a C₀ E : ℝ) (ha : 0 < a) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ε : Coeff) (q p : PTwo ℝ), ε.1 ≤ E →
    GaussianMomentLE a C₀ q.meas → GaussianMomentLE a C₀ p.meas → ∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ,
      (∀ j : ℝ, 2 ≤ j → eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (iterate ε p h q k).meas ≤ ENNReal.ofReal (C₁ * √j)) ∧
      ∀ c : ℝ, 0 < c → 2 * c * C₁ ^ 2 * Real.exp 1 < 1 →
        (Summable fun l : ℕ => (2 * c * C₁ ^ 2 * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)) ∧
        GaussianMomentLE c (1 + ∑' l : ℕ, (2 * c * C₁ ^ 2 * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ))
          (iterate ε p h q k).meas := by
  obtain ⟨C, hC⟩ := moment_induction
  refine ⟨√(max 1 C₀) / √(2 * a) + |C| * √|E| + 1, by positivity, fun ε q p hE hq hp h hh k => ?_⟩
  have hε := ε.2
  have b : ∀ r : PTwo ℝ, GaussianMomentLE a C₀ r.meas → ∀ j : ℝ, 2 ≤ j → eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) r.meas ≤ ENNReal.ofReal (√(max 1 C₀) / √(2 * a) * √j) := fun r hr j hj => by
    have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x ^ 2)) ∂r.meas ≤ ENNReal.ofReal (max 1 C₀) := by
      refine le_trans ?_ (hr.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
      simp only [Real.norm_eq_abs, sq_abs]; exact le_rfl
    refine (eLpNorm_le_of_exp_sq (F := fun x : ℝ => x) aestronglyMeasurable_id ha (le_max_left _ _) h1 hj).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.sqrt_div (by linarith)]; ring
  have key : ∀ j : ℝ, 2 ≤ j → eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) (iterate ε p h q k).meas ≤ ENNReal.ofReal ((√(max 1 C₀) / √(2 * a) + |C| * √|E| + 1) * √j) := fun j hj => by
    refine ((hC ε q p j hj).2 h hh k).trans (max_le ((b q hq j hj).trans (ENNReal.ofReal_le_ofReal ?_)) ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg j)
      have : 0 ≤ |C| * √|E| := by positivity
      linarith
    · refine (add_le_add (b p hp j hj) le_rfl).trans ?_
      have c1 : C * √(ε.1 * j) ≤ |C| * √|E| * √j := by
        rw [Real.sqrt_mul hε.le, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) (Real.sqrt_le_sqrt (hE.trans (le_abs_self E))) (Real.sqrt_nonneg _) (abs_nonneg C)) (Real.sqrt_nonneg j)
      refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal c1)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [Real.sqrt_nonneg j]
  refine ⟨key, fun c hc h1 => ⟨summable_pow_div_factorial (by positivity) h1, ?_⟩⟩
  have := lintegral_exp_sq_le_of_moments (F := fun x : ℝ => x) (μ := (iterate ε p h q k).meas) aestronglyMeasurable_id (by positivity) key hc h1
  refine le_trans ?_ this
  simp only [Real.norm_eq_abs, sq_abs]; exact le_rfl

end SGF.IterationText
