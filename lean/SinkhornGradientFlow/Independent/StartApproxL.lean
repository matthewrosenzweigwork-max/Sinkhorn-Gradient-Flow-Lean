module

public import SinkhornGradientFlow.Independent.StartResidual
public import SinkhornGradientFlow.Independent.StartSmooth
public import SinkhornGradientFlow.Independent.StartBounds
public import SinkhornGradientFlow.Independent.StartTruncB
public import SinkhornGradientFlow.Independent.StartInt

/-! # Estimates used for the approximate trajectory (lines 17300 to 17373) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- a bound that holds for almost every time to the left of `τ` holds at `τ` -/
lemma eLpNorm_le_of_ae_left {a τ : ℝ} (h : a < τ) {f : ℝ → ℝ → EuclideanSpace ℝ ι} {b : ℝ → ℝ}
    (mf : ∀ s, AEStronglyMeasurable (f s) (gaussianReal 0 1))
    (cf : ∀ u, ContinuousWithinAt (fun s => f s u) (Iic τ) τ) (cb : Continuous b)
    (ae : ∀ᵐ s : ℝ, s ∈ Ioo a τ → eLpNorm (f s) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (b s)) :
    eLpNorm (f τ) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (b τ) := by
  have ex : ∀ n : ℕ, ∃ s, s ∈ Ioo (max a (τ - 1 / ((n : ℝ) + 1))) τ ∧
      eLpNorm (f s) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (b s) := fun n => by
    have l : max a (τ - 1 / ((n : ℝ) + 1)) < τ := max_lt h (sub_lt_self _ (by positivity))
    refine Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) ?_
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae.mono fun s hs hm => hs ⟨(le_max_left _ _).trans_lt hm.1, hm.2⟩))
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 l)).ne'
  choose s hs hb using ex
  have ts : Tendsto s atTop (𝓝 τ) := by
    have l : Tendsto (fun n : ℕ => τ - 1 / ((n : ℝ) + 1)) atTop (𝓝 τ) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub τ
      rwa [sub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun n => (le_max_right _ _).trans (hs n).1.le) fun n => (hs n).2.le
  have tw : Tendsto s atTop (𝓝[Iic τ] τ) :=
    tendsto_nhdsWithin_iff.2 ⟨ts, .of_forall fun n => (hs n).2.le⟩
  have fatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (f := fun n => f (s n)) (fun n => mf (s n)) (f τ) (mf τ)
    (.of_forall fun u => (cf u).tendsto.comp tw)
  refine fatou.trans ((liminf_le_liminf (.of_forall hb)).trans_eq ?_)
  exact ((ENNReal.tendsto_ofReal ((cb.tendsto τ).comp ts)).liminf_eq)

/-- `∫_{-∞}^T e^{d(T-s)} min(1, e^{κs}) ds` -/
lemma integral_min_exp {d κ T : ℝ} (d0 : 0 ≤ d) (dκ : d < κ) (T0 : 0 ≤ T) :
    IntegrableOn (fun s => Real.exp (d * (T - s)) * min 1 (Real.exp (κ * s))) (Iic T) ∧
      ∫ s in Iic T, Real.exp (d * (T - s)) * min 1 (Real.exp (κ * s)) ≤ Real.exp (d * T) * (1 / (κ - d) + T) := by
  set f := fun s => Real.exp (d * (T - s)) * min 1 (Real.exp (κ * s)) with hf
  have cf : Continuous f := by
    rw [hf]
    fun_prop
  have f0 : ∀ s, 0 ≤ f s := fun s => mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (Real.exp_pos _).le)
  have k0 : 0 < κ - d := sub_pos.2 dκ
  have d1 : ∀ s, f s ≤ Real.exp (d * T) * Real.exp ((κ - d) * s) := fun s => by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have d2 : ∀ s, 0 ≤ s → f s ≤ Real.exp (d * T) := fun s s0 => by
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ s0) d0
  have g1 : IntegrableOn (fun s => Real.exp (d * T) * Real.exp ((κ - d) * s)) (Iic 0) :=
    (integrableOn_exp_mul_Iic k0 0).const_mul _
  have i1 : IntegrableOn f (Iic 0) := by
    refine g1.mono' cf.aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (f0 s)]
    exact d1 s
  have i2 : IntegrableOn f (Ioc 0 T) := cf.integrableOn_Ioc
  have e : Iic (0 : ℝ) ∪ Ioc 0 T = Iic T := Iic_union_Ioc_eq_Iic T0
  refine ⟨e ▸ i1.union i2, ?_⟩
  rw [← e, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc i1 i2, mul_add]
  refine add_le_add ?_ ?_
  · refine (setIntegral_mono_on i1 g1 measurableSet_Iic fun s _ => d1 s).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Iic k0, mul_zero, Real.exp_zero]
  · refine (setIntegral_mono_on i2 (integrableOn_const (by simp)) measurableSet_Ioc
      fun s hs => d2 s hs.1.le).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le T0, sub_zero, smul_eq_mul, mul_comm]

/-- `∫_{-∞}^a e^{-c(T-s)} ds` -/
lemma integral_exp_sub {c T a : ℝ} (c0 : 0 < c) :
    IntegrableOn (fun s => Real.exp (-(c * (T - s)))) (Iic a) ∧
      ∫ s in Iic a, Real.exp (-(c * (T - s))) = Real.exp (-(c * (T - a))) / c := by
  have e : (fun s => Real.exp (-(c * (T - s)))) = fun s => Real.exp (-(c * T)) * Real.exp (c * s) := by
    funext s
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  refine ⟨(integrableOn_exp_mul_Iic c0 a).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Iic c0, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

/-- powers lose against the exponential -/
lemma tendsto_pow_exp (p q : ℝ) {c : ℝ} (c0 : 0 < c) :
    Tendsto (fun T : ℝ => (1 + T) ^ p * (T + q) * Real.exp (-(c * T))) atTop (𝓝 0) := by
  have s : Tendsto (fun T : ℝ => 1 + T) atTop atTop := tendsto_atTop_add_const_left _ 1 tendsto_id
  have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1) c c0).comp s
  have b : Tendsto (fun T : ℝ => 1 + (q - 1) * (1 + T)⁻¹) atTop (𝓝 (1 + (q - 1) * 0)) :=
    (s.inv_tendsto_atTop.const_mul _).const_add _
  have h := (a.mul b).const_mul (Real.exp c)
  rw [zero_mul, mul_zero] at h
  refine h.congr' ((eventually_ge_atTop 0).mono fun T T0 => ?_)
  have T1 : 0 < 1 + T := by linarith
  have e1 : (1 + T) ^ (p + 1) = (1 + T) ^ p * (1 + T) := by rw [Real.rpow_add_one T1.ne']
  have e2 : Real.exp (-c * (1 + T)) = Real.exp (-c) * Real.exp (-(c * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e4 : (1 + T) * (1 + (q - 1) * (1 + T)⁻¹) = T + q := by
    have := T1.ne'
    field_simp
    ring
  rw [Function.comp_apply, e1, e2]
  calc Real.exp c * ((1 + T) ^ p * (1 + T) * (Real.exp (-c) * Real.exp (-(c * T))) * (1 + (q - 1) * (1 + T)⁻¹))
      = (Real.exp c * Real.exp (-c)) * ((1 + T) ^ p * ((1 + T) * (1 + (q - 1) * (1 + T)⁻¹)) *
          Real.exp (-(c * T))) := by ring
    _ = _ := by rw [e3, e4, one_mul]

lemma ell_le {B α T τ : ℝ} (α0 : 0 ≤ α) (τT : τ ≤ T) : ell B α T τ ≤ α := by
  unfold ell
  have h1 : Real.exp (-0.99 * (T - τ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine (mul_le_of_le_one_right (mul_nonneg α0 (Real.exp_pos _).le) (min_le_left _ _)).trans ?_
  exact mul_le_of_le_one_right α0 h1

lemma ell_nonneg {B α T τ : ℝ} (α0 : 0 ≤ α) : 0 ≤ ell B α T τ :=
  mul_nonneg (mul_nonneg α0 (Real.exp_pos _).le) (le_min zero_le_one (Real.exp_pos _).le)

lemma ell_rpow_le {B α T τ q : ℝ} (α0 : 0 ≤ α) :
    ell B α T τ ^ q ≤ α ^ q * Real.exp (-(0.99 * q * (T - τ))) *
      min 1 (Real.exp ((2 * B ^ 2 - 0.99) * τ)) ^ q := by
  have m0 : 0 ≤ min 1 (Real.exp ((2 * B ^ 2 - 0.99) * τ)) := le_min zero_le_one (Real.exp_pos _).le
  unfold ell
  rw [Real.mul_rpow (mul_nonneg α0 (Real.exp_pos _).le) m0, Real.mul_rpow α0 (Real.exp_pos _).le,
    ← Real.exp_mul]
  refine le_of_eq ?_
  congr 3
  ring

end SGF.StartText
