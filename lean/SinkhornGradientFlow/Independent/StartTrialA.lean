module

public import SinkhornGradientFlow.Independent.StartPlanC
public import SinkhornGradientFlow.Functional.HWI.Base

/-! # Proof of Lemma C.10: the truncation and the third order entropy bound (lines 17049 to 17070) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the radial truncation -/
def Yr (R : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := if ‖y‖ ≤ R then y else 0

lemma measurable_Yr (R : ℝ) : Measurable (Yr R : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

lemma norm_Yr_le {R : ℝ} (R0 : 0 ≤ R) (y : EuclideanSpace ℝ ι) : ‖Yr R y‖ ≤ R := by
  unfold Yr
  split_ifs with h
  · exact h
  · simpa using R0

lemma norm_Yr_le_norm (R : ℝ) (y : EuclideanSpace ℝ ι) : ‖Yr R y‖ ≤ ‖y‖ := by
  unfold Yr
  split_ifs
  · exact le_rfl
  · simp

/-- the tail of the truncation in the square -/
lemma sq_tail {R : ℝ} (R0 : 0 ≤ R) (y : EuclideanSpace ℝ ι) :
    ‖y - Yr R y‖ ^ 2 ≤ 8 * Real.exp (-R ^ 2 / 8) * Real.exp (‖y‖ ^ 2 / 4) := by
  unfold Yr
  split_ifs with h
  · rw [sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · rw [sub_zero]
    have a : ‖y‖ ^ 2 ≤ 8 * Real.exp (‖y‖ ^ 2 / 8) := by
      have := Real.add_one_le_exp (‖y‖ ^ 2 / 8)
      linarith
    have b : (1 : ℝ) ≤ Real.exp (-R ^ 2 / 8) * Real.exp (‖y‖ ^ 2 / 8) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := pow_le_pow_left₀ R0 (not_le.1 h).le 2
      linarith
    refine a.trans ((le_mul_of_one_le_right (by positivity) b).trans_eq ?_)
    rw [show ‖y‖ ^ 2 / 4 = ‖y‖ ^ 2 / 8 + ‖y‖ ^ 2 / 8 by ring, Real.exp_add]
    ring

/-- the tail of the truncation -/
lemma norm_tail {R : ℝ} (R0 : 0 ≤ R) (y : EuclideanSpace ℝ ι) :
    ‖y - Yr R y‖ ≤ 2 * Real.exp (-R ^ 2 / 16) * Real.exp (‖y‖ ^ 2 / 4) := by
  unfold Yr
  split_ifs with h
  · rw [sub_self, norm_zero]
    positivity
  · rw [sub_zero]
    have a : ‖y‖ ≤ 2 * Real.exp (‖y‖ ^ 2 / 16) := by
      have := Real.add_one_le_exp (‖y‖ ^ 2 / 16)
      nlinarith only [this, sq_nonneg (‖y‖ / 4 - 1)]
    have b : (1 : ℝ) ≤ Real.exp (-R ^ 2 / 16) * Real.exp (‖y‖ ^ 2 / 16) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := pow_le_pow_left₀ R0 (not_le.1 h).le 2
      linarith
    refine a.trans ((le_mul_of_one_le_right (by positivity) b).trans ?_)
    have c : Real.exp (‖y‖ ^ 2 / 16) * Real.exp (‖y‖ ^ 2 / 16) ≤ Real.exp (‖y‖ ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith only [sq_nonneg ‖y‖])
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2 * Real.exp (-R ^ 2 / 16)))
    ring

lemma exp_tail_le {s : ℝ} (s0 : 0 < s) : Real.exp (-(s ^ (-(1 / 4) : ℝ)) ^ 2 / 8) ≤ 128 * s := by
  have e : (s ^ (-(1 / 4) : ℝ)) ^ 2 = (√s)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg s0.le, ← Real.rpow_natCast, ← Real.rpow_mul s0.le]
    congr 1
    norm_num
  rw [e, neg_div, Real.exp_neg]
  have q := Real.sqrt_pos.2 s0
  have h := Real.pow_div_factorial_le_exp ((√s)⁻¹ / 8) (by positivity) 2
  have f : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [f, div_pow, inv_pow, Real.sq_sqrt s0.le] at h
  have p : 0 < s⁻¹ / 8 ^ 2 / 2 := by positivity
  refine (inv_anti₀ p h).trans_eq ?_
  field_simp
  ring

/-- the entropy of `(1 + x_R) π₀` against the tilt of `π₀` by `e^x`, to third order -/
lemma klDiv_trial_le {α : Type*} [MeasurableSpace α] {π₀ : Measure α} [IsProbabilityMeasure π₀] {x xR : α → ℝ}
    (mx : Measurable x) (mR : Measurable xR) (bR : ∀ a, |xR a| ≤ 1 / 2) (ix : Integrable x π₀)
    (ix2 : Integrable (fun a => x a ^ 2) π₀) (ix3 : Integrable (fun a => |x a| ^ 3 * Real.exp |x a|) π₀)
    (ie : Integrable (fun a => Real.exp (x a)) π₀)
    [IsProbabilityMeasure (π₀.withDensity fun a => ENNReal.ofReal (1 + xR a))] :
    klDiv (π₀.withDensity fun a => ENNReal.ofReal (1 + xR a)) (π₀.tilted x)
      ≤ ENNReal.ofReal (∫ a, ((x a - xR a) ^ 2 / 2 + 4 * |xR a| ^ 3 + |x a| ^ 3 * Real.exp |x a|) ∂π₀) := by
  set πR := π₀.withDensity fun a => ENNReal.ofReal (1 + xR a) with hπR
  have p1 : ∀ a, 0 < 1 + xR a := fun a => by linarith [(abs_le.1 (bR a)).1]
  have me : Measurable fun a => ENNReal.ofReal (1 + xR a) := (mR.const_add 1).ennreal_ofReal
  have iR : Integrable xR π₀ := (integrable_const (1 / 2 : ℝ)).mono' mR.aestronglyMeasurable (.of_forall bR)
  have i1R : Integrable (fun a => 1 + xR a) π₀ := (integrable_const 1).add iR
  have total : ∫ a, (1 + xR a) ∂π₀ = 1 := by
    have h : πR univ = 1 := measure_univ
    rw [hπR, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal i1R (.of_forall fun a => (p1 a).le), ENNReal.ofReal_eq_one] at h
    exact h
  have mean0 : ∫ a, xR a ∂π₀ = 0 := by
    rw [integral_add (integrable_const 1) iR, integral_const, probReal_univ, one_smul] at total
    linarith
  set h' : α → ℝ := fun a => Real.log (1 + xR a) - x a with hh
  have mh : Measurable h' := (Real.measurable_log.comp (mR.const_add 1)).sub mx
  have lb : ∀ a, |Real.log (1 + xR a)| ≤ 1 := fun a => by
    refine (abs_log_one_add_le (bR a)).trans ?_
    linarith [bR a]
  -- the integrals against `πR`
  have intR : ∀ F : α → ℝ, ∫ a, F a ∂πR = ∫ a, (1 + xR a) * F a ∂π₀ := fun F => by
    rw [hπR, integral_withDensity_eq_integral_toReal_smul me (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun a => ?_)
    change (ENNReal.ofReal (1 + xR a)).toReal • F a = (1 + xR a) * F a
    rw [ENNReal.toReal_ofReal (p1 a).le, smul_eq_mul]
  have ilog : Integrable (fun a => Real.log (1 + xR a)) π₀ :=
    (integrable_const (1 : ℝ)).mono' (Real.measurable_log.comp (mR.const_add 1)).aestronglyMeasurable (.of_forall lb)
  have ih : Integrable h' π₀ := ilog.sub ix
  have bdd1 : ∀ F : α → ℝ, Integrable F π₀ → Integrable (fun a => (1 + xR a) * F a) π₀ := fun F iF =>
    iF.bdd_mul (c := 3 / 2) (mR.const_add 1).aestronglyMeasurable (.of_forall fun a => by
      rw [Real.norm_of_nonneg (p1 a).le]
      linarith [(abs_le.1 (bR a)).2])
  have ihR : Integrable h' πR := by
    rw [hπR, integrable_withDensity_iff me (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (bdd1 _ ih).congr (.of_forall fun a => ?_)
    change (1 + xR a) * h' a = h' a * (ENNReal.ofReal (1 + xR a)).toReal
    rw [ENNReal.toReal_ofReal (p1 a).le, mul_comm]
  have pt : IsProbabilityMeasure (π₀.tilted x) := isProbabilityMeasure_tilted ie
  have elog : (fun a => Real.exp ((x + h') a)) = fun a => 1 + xR a := funext fun a => by
    rw [Pi.add_apply, hh, add_sub_cancel, Real.exp_log (p1 a)]
  have tl : (π₀.tilted x).tilted h' = πR := by
    rw [tilted_tilted ie, hπR]
    unfold Measure.tilted
    rw [elog, total]
    refine congrArg _ (funext fun a => ?_)
    rw [show Real.exp ((x + h') a) = 1 + xR a from congrFun elog a, div_one]
  set Z : ℝ := ∫ a, Real.exp (x a) ∂π₀ with hZ
  have Z0 : 0 < Z := integral_exp_pos ie
  have eint : ∫ a, Real.exp (h' a) ∂π₀.tilted x = Z⁻¹ := by
    rw [integral_tilted]
    have e : (fun a => (Real.exp (x a) / ∫ b, Real.exp (x b) ∂π₀) • Real.exp (h' a)) = fun a => (1 + xR a) / Z :=
      funext fun a => by
        rw [smul_eq_mul, ← hZ, div_mul_eq_mul_div, ← Real.exp_add]
        refine congrArg (· / Z) ?_
        exact congrFun elog a
    rw [e, integral_div, total, one_div]
  have iexp : Integrable (fun a => Real.exp (h' a)) (π₀.tilted x) := by
    by_contra c
    rw [integral_undef c] at eint
    exact (inv_ne_zero Z0.ne') eint.symm
  have ihR' : Integrable h' ((π₀.tilted x).tilted h') := by rw [tl]; exact ihR
  have v := toReal_klDiv_tilted_self (γ := π₀.tilted x) (φ := h') iexp ihR'
  have top := klDiv_tilted_self_ne_top (γ := π₀.tilted x) (φ := h') iexp ihR'
  rw [tl] at v top
  rw [eint, Real.log_inv, sub_neg_eq_add, intR] at v
  rw [← ENNReal.ofReal_toReal top, v]
  refine ENNReal.ofReal_le_ofReal ?_
  have logZ : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos Z0
  have Zb : Z - 1 = ∫ a, (Real.exp (x a) - 1) ∂π₀ := by
    rw [integral_sub ie (integrable_const 1), integral_const, probReal_univ, one_smul]
  have iA : Integrable (fun a => (1 + xR a) * h' a) π₀ := bdd1 _ ih
  have iB : Integrable (fun a => Real.exp (x a) - 1) π₀ := ie.sub (integrable_const 1)
  have iR3 : Integrable (fun a => 4 * |xR a| ^ 3) π₀ := by
    refine (integrable_const (4 * (1 / 2) ^ 3 : ℝ)).mono' ((mR.norm.pow_const 3).const_mul 4).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (bR a) 3) (by norm_num)
  have iD : Integrable (fun a => (x a - xR a) ^ 2 / 2) π₀ := by
    have ixR : Integrable (fun a => x a * xR a) π₀ :=
      ix.mul_bdd (c := 1 / 2) mR.aestronglyMeasurable (.of_forall bR)
    have iR2 : Integrable (fun a => xR a ^ 2) π₀ := by
      refine (integrable_const ((1 / 2) ^ 2 : ℝ)).mono' (mR.pow_const 2).aestronglyMeasurable (.of_forall fun a => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (bR a) 2
    refine ((((ix2.sub (ixR.const_mul 2)).add iR2).div_const 2)).congr (.of_forall fun a => ?_)
    change (x a ^ 2 - 2 * (x a * xR a) + xR a ^ 2) / 2 = (x a - xR a) ^ 2 / 2
    ring
  have iQ : Integrable (fun a => (x a - xR a) ^ 2 / 2 + 4 * |xR a| ^ 3 + |x a| ^ 3 * Real.exp |x a|) π₀ :=
    (iD.add iR3).add ix3
  have iS : Integrable (fun a => xR a + ((x a - xR a) ^ 2 / 2 + 4 * |xR a| ^ 3 + |x a| ^ 3 * Real.exp |x a|)) π₀ :=
    iR.add iQ
  have le : ∫ a, ((1 + xR a) * h' a + (Real.exp (x a) - 1)) ∂π₀
      ≤ ∫ a, (xR a + ((x a - xR a) ^ 2 / 2 + 4 * |xR a| ^ 3 + |x a| ^ 3 * Real.exp |x a|)) ∂π₀ := by
    refine integral_mono (iA.add iB) iS fun a => ?_
    have l1 := mul_log_one_add_le (bR a)
    have l2 := (abs_le.1 (exp_third_order (x a))).2
    change (1 + xR a) * (Real.log (1 + xR a) - x a) + (Real.exp (x a) - 1) ≤ _
    nlinarith only [l1, l2]
  rw [integral_add iA iB, integral_add iR iQ, mean0, zero_add, ← Zb] at le
  linarith

end SGF.StartText
