module
public import SinkhornGradientFlow.Independent.LooseLimits
public import SinkhornGradientFlow.Scales.Excess
import SinkhornGradientFlow.Stationary.LineWeight
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.ConditionalProbability

/-! # N300, l. 13493: the derivative of the mean of a translated cell in the wider class

Manuscript, l. 12650–12659 and 13181–13182. The proof is that of Scales/Translation with `IsLoose` for `IsRankTarget`: it uses the potential through
its first derivative and the bounds of the slope only. A statement on a derivative does not follow from the limit of the approximations. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.LimitText
open SGF.RankData

namespace IsLoose
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p)
include h

theorem integrable_poly {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ y, |F y| ≤ C * (1 + |y - mode U|) ^ 2) : Integrable F p.meas := by
  have h1 : Integrable (fun y : ℝ => C * (2 + 2 * (y - mode U) ^ 2)) p.meas :=
    ((integrable_const 2).add ((integrable_sq_PTwo p (mode U)).const_mul 2)).const_mul C
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb (mode U)); simpa using this
  refine h1.mono' hF.aestronglyMeasurable (ae_of_all _ fun y => (hb y).trans ?_)
  have : (1 + |y - mode U|) ^ 2 ≤ 2 + 2 * (y - mode U) ^ 2 := by nlinarith [sq_nonneg (1 - |y - mode U|), sq_abs (y - mode U)]
  gcongr

/-- differentiation under the integral over a fixed set -/
theorem hasDerivAt_integral_shift {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ y, |F y| ≤ C * (1 + |y - mode U|)) (s : Set ℝ) :
    HasDerivAt (fun t => ∫ y in s, F y * Real.exp (-U (y + t))) (∫ y in s, F y * -(deriv U y * Real.exp (-U y))) 0 := by
  have hUc := h.contDiff.continuous
  have hUd := h.continuous_deriv
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb (mode U)); simpa using this
  set m := mode U with hm
  set B : ℝ → ℝ := fun y => C * (Real.exp (-U m) * Real.exp 1) * 128 * Real.exp (-(1 / 16) * (y - m) ^ 2) with hB
  have g1 : Integrable B := ((integrable_exp_neg_mul_sq (by norm_num)).comp_sub_right m).const_mul _
  have ex (y t : ℝ) (ht : |t| ≤ 1) : Real.exp (-U (y + t)) ≤ Real.exp (-U m) * Real.exp 1 * Real.exp (-(1 / 8) * (y - m) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have k := (h.sub_mode (y + t)).1
    have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) ht
    nlinarith [sq_nonneg ((y - m) + 2 * t)]
  have pol (y : ℝ) : (1 + |y - m|) ^ 2 ≤ 32 * Real.exp (1 / 16 * (y - m) ^ 2) := by
    have := Real.add_one_le_exp (1 / 16 * (y - m) ^ 2)
    nlinarith [sq_nonneg (1 - |y - m|), sq_abs (y - m)]
  have key (y t : ℝ) (ht : |t| ≤ 1) (G : ℝ) (hG : |G| ≤ 4 * (1 + |y - m|)) : |F y * (G * Real.exp (-U (y + t)))| ≤ B y := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ C * (1 + |y - m|) * (4 * (1 + |y - m|) * (Real.exp (-U m) * Real.exp 1 * Real.exp (-(1 / 8) * (y - m) ^ 2))) := by
          have := (abs_nonneg _).trans (hb y)
          gcongr; exacts [hb y, ex y t ht]
      _ = 4 * C * (Real.exp (-U m) * Real.exp 1) * (1 + |y - m|) ^ 2 * Real.exp (-(1 / 8) * (y - m) ^ 2) := by ring
      _ ≤ 4 * C * (Real.exp (-U m) * Real.exp 1) * (32 * Real.exp (1 / 16 * (y - m) ^ 2)) * Real.exp (-(1 / 8) * (y - m) ^ 2) := by gcongr; exact pol y
      _ = 4 * C * (Real.exp (-U m) * Real.exp 1) * 32 * (Real.exp (1 / 16 * (y - m) ^ 2) * Real.exp (-(1 / 8) * (y - m) ^ 2)) := by ring
      _ = B y := by
          have e : Real.exp (1 / 16 * (y - m) ^ 2) * Real.exp (-(1 / 8) * (y - m) ^ 2) = Real.exp (-(1 / 16) * (y - m) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e, hB]; ring
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s) (F := fun t y => F y * Real.exp (-U (y + t)))
    (F' := fun t y => F y * (-deriv U (y + t) * Real.exp (-U (y + t)))) (x₀ := (0 : ℝ)) (bound := B) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun t => (by fun_prop : Measurable fun y => F y * Real.exp (-U (y + t))).aestronglyMeasurable) ?_
    (by fun_prop : Measurable fun y => F y * (-deriv U (y + 0) * Real.exp (-U (y + 0)))).aestronglyMeasurable
    (ae_of_all _ fun y t ht => ?_) g1.restrict (ae_of_all _ fun y t ht => ?_)
  · refine res.2.congr_deriv (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [add_zero]; ring
  · refine g1.restrict.mono' (by fun_prop : Measurable fun y => F y * Real.exp (-U (y + 0))).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have := key y 0 (by simp) 1 (by rw [abs_one]; linarith [abs_nonneg (y - m)])
    simpa only [one_mul, Real.norm_eq_abs] using this
  · have ht : |t| < 1 := by simpa using ht
    refine key y t ht.le _ ?_
    rw [abs_neg]
    refine (h.abs_deriv (y + t)).2.trans ?_
    have : |y + t - m| ≤ |y - m| + |t| := by rw [show y + t - m = y - m + t by ring]; exact abs_add_le _ _
    linarith [abs_nonneg (y - m)]
  · have := ((h.hasDerivAt (y + t)).comp_const_add y t).neg.exp.const_mul (F y)
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]; ring

theorem integral_cond {a b : EReal} (F : ℝ → ℝ) :
    ∫ y, F y ∂ProbabilityTheory.cond p.meas (cell a b) = (p.meas.real (cell a b))⁻¹ * ∫ y in cell a b, F y ∂p.meas := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl

theorem isProbabilityMeasure_cond {a b : EReal} (hab : a < b) : IsProbabilityMeasure (ProbabilityTheory.cond p.meas (cell a b)) := by
  refine cond_isProbabilityMeasure fun h0 => ?_
  have := h.potential.cell_pos hab
  rw [measureReal_def, h0] at this; simp at this

theorem integrable_cond {a b : EReal} {F : ℝ → ℝ} (hF : Integrable F p.meas) : Integrable F (ProbabilityTheory.cond p.meas (cell a b)) := by
  rw [ProbabilityTheory.cond]
  by_cases h0 : p.meas (cell a b) = 0
  · rw [Measure.restrict_eq_zero.2 h0]; simp
  · exact hF.integrableOn.smul_measure (ENNReal.inv_ne_top.2 h0)

/-- the covariance on a cell -/
theorem cov_eq {a b : EReal} (hab : a < b) : cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] =
    (p.meas.real (cell a b))⁻¹ * ∫ y in cell a b, y * deriv U y ∂p.meas -
      (p.meas.real (cell a b))⁻¹ * (∫ y in cell a b, y ∂p.meas) * ((p.meas.real (cell a b))⁻¹ * ∫ y in cell a b, deriv U y ∂p.meas) := by
  have := h.isProbabilityMeasure_cond hab
  have hUd := h.continuous_deriv.measurable
  have m1 : MemLp (fun y : ℝ => y) 2 (ProbabilityTheory.cond p.meas (cell a b)) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 (h.integrable_cond ?_)
    simpa using integrable_sq_PTwo p 0
  have m2 : MemLp (deriv U) 2 (ProbabilityTheory.cond p.meas (cell a b)) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 (h.integrable_cond (h.integrable_poly (C := 4) (by fun_prop) fun y => ?_))
    have := (h.abs_deriv y).2
    rw [abs_pow]
    calc _ ≤ (2 * |y - mode U|) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg (y - mode U)]
  rw [covariance_eq_sub m1 m2, h.integral_cond, h.integral_cond, h.integral_cond]
  rfl

/-- line 13184: the covariance is at least half of the variance -/
theorem half_error_le_cov {a b : EReal} (hab : a < b) : 1 / 2 * ((p.meas.real (cell a b))⁻¹ * cellError p.meas a b) ≤
    cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] := by
  have hm := h.potential.cell_pos hab
  have hUd := h.continuous_deriv.measurable
  set M := cellMean p.meas a b with hM
  have e0 : ∫ y in cell a b, y ∂p.meas = p.meas.real (cell a b) * M := by rw [hM, cellMean_def]; field_simp
  have i1 : Integrable (fun y => y * deriv U y) p.meas := by
    refine h.integrable_poly (C := 2 * (1 + |mode U|)) (by fun_prop) fun y => ?_
    rw [abs_mul]
    have k1 : |y| ≤ |y - mode U| + |mode U| := by have := abs_add_le (y - mode U) (mode U); rwa [sub_add_cancel] at this
    have k2 := (h.abs_deriv y).2
    calc _ ≤ (|y - mode U| + |mode U|) * (2 * |y - mode U|) := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg (y - mode U), abs_nonneg (mode U), mul_nonneg (abs_nonneg (y - mode U)) (abs_nonneg (mode U)),
            mul_nonneg (mul_nonneg (abs_nonneg (y - mode U)) (abs_nonneg (y - mode U))) (abs_nonneg (mode U))]
  have i2 : Integrable (deriv U) p.meas := by
    refine h.integrable_poly (C := 2) hUd fun y => (h.abs_deriv y).2.trans ?_
    nlinarith [abs_nonneg (y - mode U)]
  have e1 : ∫ y in cell a b, (y - M) * (deriv U y - deriv U M) ∂p.meas = ∫ y in cell a b, y * deriv U y ∂p.meas - M * ∫ y in cell a b, deriv U y ∂p.meas := by
    have e2 : ∫ y in cell a b, (y - M) ∂p.meas = 0 := by rw [h.potential.integral_sub_cellMean hab, sub_self, mul_zero]
    have i3 : Integrable (fun y => (y - M) * deriv U M) p.meas := (integrable_sub_PTwo p M).mul_const _
    have i4 : Integrable (fun y => y * deriv U y - M * deriv U y) p.meas := i1.sub (i2.const_mul M)
    calc _ = ∫ y in cell a b, ((y * deriv U y - M * deriv U y) - (y - M) * deriv U M) ∂p.meas := by congr 1; funext y; ring
      _ = _ := by rw [integral_sub i4.integrableOn i3.integrableOn, integral_mul_const, e2, zero_mul, sub_zero,
                    integral_sub i1.integrableOn (i2.const_mul M).integrableOn, integral_const_mul]
  have e3 : cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] =
      (p.meas.real (cell a b))⁻¹ * ∫ y in cell a b, (y - M) * (deriv U y - deriv U M) ∂p.meas := by
    rw [h.cov_eq hab, e1, e0]; field_simp
  rw [e3, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [cellError_def, ← integral_const_mul]
  have i5 : Integrable (fun y => (y - M) * (deriv U y - deriv U M)) p.meas := by
    have : Integrable (fun y => y * deriv U y - M * deriv U y - (y - M) * deriv U M) p.meas := (i1.sub (i2.const_mul M)).sub ((integrable_sub_PTwo p M).mul_const _)
    refine this.congr (ae_of_all _ fun y => ?_); simp only; ring
  refine setIntegral_mono ((integrable_sq_PTwo p M).const_mul _).integrableOn i5.integrableOn fun y => ?_
  simp only
  rcases le_total M y with hy | hy
  · nlinarith [(h.deriv_sub hy).1]
  · nlinarith [(h.deriv_sub hy).1]

end IsLoose

/-- **l. 12651–12659**; for the targets of the text: `translation_derivative` -/
theorem loose_translation {p : PTwo ℝ} {U : ℝ → ℝ} (hp : IsLoose U p) {a b : EReal} (hab : a < b) :
    HasDerivAt (fun t : ℝ => cellMean p.meas (a + t) (b + t))
      (1 - cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)]) 0 ∧
    0 < cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] := by
  have hP : HasPotential p U := hp.potential
  have hm := hP.cell_pos hab
  constructor
  · have hZ := integral_exp_pos hP.integrable_exp_neg_line
    set Z := ∫ y, Real.exp (-U y) with hZdef
    have hpre (t : ℝ) : cell a b = (fun y => y + t) ⁻¹' cell (a + t) (b + t) := by
      ext y
      simp only [cell, mem_ofPred_eq, mem_preimage, EReal.coe_add]
      rw [coe_add_lt_coe_add_iff, coe_add_lt_coe_add_iff]
    have sh (F : ℝ → ℝ) (t : ℝ) : ∫ y in cell (a + t) (b + t), F y ∂p.meas = Z⁻¹ * ∫ y in cell a b, F (y + t) * Real.exp (-U (y + t)) := by
      rw [hP.setIntegral_cell, hpre t, ← (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t)]
    have d1 := hp.hasDerivAt_integral_shift (F := fun _ => 1) (C := 1) measurable_const (fun y => by rw [abs_one]; linarith [abs_nonneg (y - mode U)]) (cell a b)
    have d2 := hp.hasDerivAt_integral_shift (F := fun y => y) (C := 1 + |mode U|) measurable_id (fun y => by
      have k1 : |y| ≤ |y - mode U| + |mode U| := by have := abs_add_le (y - mode U) (mode U); rwa [sub_add_cancel] at this
      nlinarith [abs_nonneg (y - mode U), abs_nonneg (mode U), mul_nonneg (abs_nonneg (y - mode U)) (abs_nonneg (mode U))]) (cell a b)
    simp only [one_mul] at d1
    have D0 : ∫ y in cell a b, Real.exp (-U (y + 0)) = Z * p.meas.real (cell a b) := by
      have := sh (fun _ => 1) 0
      simp only [EReal.coe_zero, add_zero, one_mul] at this
      have e : ∫ _ in cell a b, (1 : ℝ) ∂p.meas = p.meas.real (cell a b) := by simp
      rw [e] at this; rw [this]; simp only [add_zero]; field_simp
    have N0 (F : ℝ → ℝ) : ∫ y in cell a b, F y * Real.exp (-U y) = Z * ∫ y in cell a b, F y ∂p.meas := by
      have := sh F 0
      simp only [EReal.coe_zero, add_zero] at this
      rw [this]; field_simp
    have Dpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∫ y in cell a b, Real.exp (-U (y + t)) ≠ 0 :=
      d1.continuousAt.eventually_ne (by rw [D0]; positivity)
    have hne : ∫ y in cell a b, Real.exp (-U (y + 0)) ≠ 0 := by rw [D0]; positivity
    have d3 := (d2.fun_div d1 hne).const_add (0 : ℝ) |>.add (hasDerivAt_id' (0 : ℝ))
    refine (d3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Dpos] with t ht
      have hab' : a + (t : EReal) < b + t := EReal.add_lt_add_right_coe hab t
      have s1 := sh (fun _ => 1) t
      have s2 := sh (fun y => y) t
      have e : ∫ _ in cell (a + t) (b + t), (1 : ℝ) ∂p.meas = p.meas.real (cell (a + t) (b + t)) := by simp
      simp only [one_mul] at s1
      rw [e] at s1
      have hUc := hp.contDiff.continuous
      have i1 : Integrable fun y => Real.exp (-U (y + t)) := hP.integrable_exp_neg_line.comp_add_right t
      have i2 : Integrable fun y => y * Real.exp (-U (y + t)) := by
        have := (hP.integrable_mul_exp (integrable_sub_PTwo p t)).comp_add_right t
        refine this.congr (ae_of_all _ fun y => ?_)
        simp only [add_sub_cancel_right]
      have s3 : ∫ y in cell a b, (y + t) * Real.exp (-U (y + t)) = (∫ y in cell a b, y * Real.exp (-U (y + t))) + t * ∫ y in cell a b, Real.exp (-U (y + t)) := by
        have i3 : Integrable fun y => t * Real.exp (-U (y + t)) := i1.const_mul t
        rw [← integral_const_mul, ← integral_add (i2.restrict (s := cell a b)) (i3.restrict (s := cell a b))]
        congr 1; funext y; ring
      rw [cellMean_def, s1, s2, s3]
      simp only [Pi.add_apply]
      generalize ∫ y in cell a b, y * Real.exp (-U (y + t)) = N₁ at ht ⊢
      generalize ∫ y in cell a b, Real.exp (-U (y + t)) = N₂ at ht ⊢
      field_simp; ring
    · have n1 := N0 fun y => y
      have n2 := N0 (deriv U)
      have n3 := N0 fun y => y * deriv U y
      have e1 : ∫ y in cell a b, y * -(deriv U y * Real.exp (-U y)) = -(Z * ∫ y in cell a b, y * deriv U y ∂p.meas) := by
        rw [← n3, ← integral_neg]; congr 1; funext y; ring
      have e2 : ∫ y in cell a b, -(deriv U y * Real.exp (-U y)) = -(Z * ∫ y in cell a b, deriv U y ∂p.meas) := by
        rw [← n2, ← integral_neg]
      rw [D0, e1, e2, hp.cov_eq hab]
      simp only [add_zero]
      rw [n1]; field_simp; ring
  · refine lt_of_lt_of_le ?_ (hp.half_error_le_cov hab)
    obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hab
    have h3 := hP.cellError_split_lt h1 h2
    have := cellError_nonneg p.meas a c
    have := cellError_nonneg p.meas c b
    have : 0 < cellError p.meas a b := by linarith
    positivity

/-- **l. 13181–13182**: the covariance through an independent copy, and the variance bound -/
theorem loose_covariance {p : PTwo ℝ} {U : ℝ → ℝ} (hp : IsLoose U p) {a b : EReal} (hab : a < b) :
    cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] =
      1 / 2 * ∫ z, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂((ProbabilityTheory.cond p.meas (cell a b)).prod (ProbabilityTheory.cond p.meas (cell a b))) ∧
    1 / 2 * Var[fun y => y; ProbabilityTheory.cond p.meas (cell a b)] ≤ cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell a b)] := by
  have hpr := hp.isProbabilityMeasure_cond hab
  have hUd := hp.continuous_deriv.measurable
  set μ := ProbabilityTheory.cond p.meas (cell a b) with hμ
  have hm := hp.potential.cell_pos hab
  have i0 : Integrable (fun y : ℝ => y) μ := hp.integrable_cond (integrable_id_PTwo p)
  have m1 : MemLp (fun y : ℝ => y) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 (hp.integrable_cond ?_)
    simpa using integrable_sq_PTwo p 0
  have m2 : MemLp (deriv U) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 (hp.integrable_cond (hp.integrable_poly (C := 4) (by fun_prop) fun y => ?_))
    have := (hp.abs_deriv y).2
    rw [abs_pow]
    calc _ ≤ (2 * |y - mode U|) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg (y - mode U)]
  have i2 : Integrable (deriv U) μ := m2.integrable (by norm_num)
  have i3 : Integrable (fun y => y * deriv U y) μ := m1.integrable_mul m2
  constructor
  · rw [covariance_eq_sub m1 m2]
    have j1 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.1) (μ.prod μ) := i3.comp_fst μ
    have j2 : Integrable (fun z : ℝ × ℝ => z.2 * deriv U z.2) (μ.prod μ) := i3.comp_snd μ
    have j3 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.2) (μ.prod μ) := i0.mul_prod i2
    have j4 : Integrable (fun z : ℝ × ℝ => deriv U z.1 * z.2) (μ.prod μ) := i2.mul_prod i0
    have j5 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.1 + z.2 * deriv U z.2) (μ.prod μ) := j1.add j2
    have j6 : Integrable (fun z : ℝ × ℝ => z.1 * deriv U z.2 + deriv U z.1 * z.2) (μ.prod μ) := j3.add j4
    have e : ∫ z, (z.1 - z.2) * (deriv U z.1 - deriv U z.2) ∂(μ.prod μ) =
        (∫ z, z.1 * deriv U z.1 ∂(μ.prod μ) + ∫ z, z.2 * deriv U z.2 ∂(μ.prod μ)) - (∫ z, z.1 * deriv U z.2 ∂(μ.prod μ) + ∫ z, deriv U z.1 * z.2 ∂(μ.prod μ)) := by
      rw [← integral_add j1 j2, ← integral_add j3 j4, ← integral_sub j5 j6]
      congr 1; funext z; ring
    have f1 : ∫ z, z.1 * deriv U z.1 ∂(μ.prod μ) = ∫ y, y * deriv U y ∂μ := by
      rw [integral_fun_fst (fun y => y * deriv U y), probReal_univ, one_smul]
    have f2 : ∫ z, z.2 * deriv U z.2 ∂(μ.prod μ) = ∫ y, y * deriv U y ∂μ := by
      rw [integral_fun_snd (fun y => y * deriv U y), probReal_univ, one_smul]
    rw [e, f1, f2, integral_prod_mul (fun y => y) (deriv U), integral_prod_mul (deriv U) fun y => y]
    simp only [Pi.mul_apply]; ring
  · refine le_trans (le_of_eq ?_) (hp.half_error_le_cov hab)
    rw [variance_eq_integral (by fun_prop), hμ, hp.integral_cond, hp.integral_cond]
    rfl

end SGF.LimitText
