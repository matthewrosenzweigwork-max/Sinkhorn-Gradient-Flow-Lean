module
public import SinkhornGradientFlow.Plans.Step
import SinkhornGradientFlow.Flow.IterMoments
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.RowLaw
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # N259: the population update keeps full support and the absence of atoms (manuscript, l. 12106–12136)

The update map `T(x) = x + h(B_{q,p}(x) - B_{q,q}(x))` is real analytic and onto. Its level sets are countable. The self mean is at most `x`
at arbitrarily large `x`: otherwise the Gaussian convolution `g_b` of the self factor `b` would not tend to zero. The inequalities between the
partition functions come from Jensen's inequality, so no derivative of `g_b` is used -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.SupportProof

variable {ε : Coeff} {q ν : PTwo ℝ} {f g : ℝ → ℝ}

theorem inner_eq (x y : ℝ) : inner ℝ x y = x * y := by
  simp [mul_comm]

/-- the partition function of the row at `x` -/
@[expose] def partition (ε : Coeff) (ν : PTwo ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, Real.exp ((x * y - g y) / ε.1) ∂ν.meas

theorem integrable_partition (hr : ∀ x, RowFinite ε ν g x) (x : ℝ) : Integrable (fun y => Real.exp ((x * y - g y) / ε.1)) ν.meas := by
  simpa only [inner_eq] using (hr x).1

theorem partition_pos (hr : ∀ x, RowFinite ε ν g x) (x : ℝ) : 0 < partition ε ν g x :=
  integral_exp_pos (integrable_partition hr x)

/-- Jensen's inequality for the row at `x` -/
theorem partition_jensen (h : IsDualPair ε q ν f g) (hr : ∀ x, RowFinite ε ν g x) (x x' : ℝ) :
    partition ε ν g x * Real.exp ((x' - x) * condMean ε q ν x / ε.1) ≤ partition ε ν g x' := by
  have hε := ε.2
  set m := condMean ε q ν x with hm
  have i0 := integrable_partition hr x
  have i1 : Integrable (fun y => y * Real.exp ((x * y - g y) / ε.1)) ν.meas := by
    have := (hr x).2
    simp only [inner_eq] at this
    refine this.mono' (by have := h.measurable_right; fun_prop) (.of_forall fun y => le_of_eq ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have em : ∫ y, y * Real.exp ((x * y - g y) / ε.1) ∂ν.meas = partition ε ν g x * m := by
    have hP := (partition_pos hr x).ne'
    have e : m = (partition ε ν g x)⁻¹ * ∫ y, y * Real.exp ((x * y - g y) / ε.1) ∂ν.meas := by
      rw [hm, h.condMean_eq, rowLaw, integral_tilted, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [inner_eq, smul_eq_mul, partition]
      ring
    rw [e, mul_inv_cancel_left₀ hP]
  have key : ∫ y, Real.exp ((x' - x) * m / ε.1) * (Real.exp ((x * y - g y) / ε.1) +
      (x' - x) / ε.1 * (y * Real.exp ((x * y - g y) / ε.1) - m * Real.exp ((x * y - g y) / ε.1))) ∂ν.meas
      = partition ε ν g x * Real.exp ((x' - x) * m / ε.1) := by
    have i2 : Integrable (fun y => y * Real.exp ((x * y - g y) / ε.1) - m * Real.exp ((x * y - g y) / ε.1)) ν.meas :=
      i1.sub (i0.const_mul _)
    have e2 : ∫ y, (x' - x) / ε.1 * (y * Real.exp ((x * y - g y) / ε.1) - m * Real.exp ((x * y - g y) / ε.1)) ∂ν.meas = 0 := by
      rw [integral_const_mul, integral_sub i1 (i0.const_mul _), integral_const_mul, em, partition]; ring
    have i3 : Integrable (fun y => (x' - x) / ε.1 * (y * Real.exp ((x * y - g y) / ε.1) - m * Real.exp ((x * y - g y) / ε.1))) ν.meas :=
      i2.const_mul _
    rw [integral_const_mul, integral_add i0 i3, e2, add_zero, partition, mul_comm]
  rw [← key]
  refine integral_mono ((i0.add ((i1.sub (i0.const_mul m)).const_mul ((x' - x) / ε.1))).const_mul _) (integrable_partition hr x')
    fun y => ?_
  have h1 : Real.exp ((x' * y - g y) / ε.1) =
      Real.exp ((x' - x) * m / ε.1) * Real.exp ((x * y - g y) / ε.1) * Real.exp ((x' - x) / ε.1 * (y - m)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp ((x' - x) / ε.1 * (y - m))
  dsimp only
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((x * y - g y) / ε.1)).le
  linarith

/-- the Gaussian convolution of the self factor, `g_b(x) = e^{-x²/(2ε)} Z(x)` -/
@[expose] def selfGauss (ε : Coeff) (q : PTwo ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * ε.1)) * partition ε q f x

/-- the self factor is finite -/
theorem isFiniteMeasure_selfFactor (h : IsDualPair ε q q f f) (hr : ∀ x, RowFinite ε q f x) (hq : HasGaussianMoment q.meas) :
    IsFiniteMeasure (q.meas.withDensity fun y => ENNReal.ofReal (Real.exp ((y ^ 2 / 2 - f y) / ε.1))) ∧
    (∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-(x - y) ^ 2 / (2 * ε.1)))
        ∂(q.meas.withDensity fun y => ENNReal.ofReal (Real.exp ((y ^ 2 / 2 - f y) / ε.1))) = ENNReal.ofReal (selfGauss ε q f x)) := by
  have hε := ε.2
  have hf := h.measurable_left
  set b := q.meas.withDensity fun y => ENNReal.ofReal (Real.exp ((y ^ 2 / 2 - f y) / ε.1)) with hb
  have mb : Measurable fun y => ENNReal.ofReal (Real.exp ((y ^ 2 / 2 - f y) / ε.1)) := by fun_prop
  have hG (x : ℝ) : ∫⁻ y, ENNReal.ofReal (Real.exp (-(x - y) ^ 2 / (2 * ε.1))) ∂b = ENNReal.ofReal (selfGauss ε q f x) := by
    rw [hb, lintegral_withDensity_eq_lintegral_mul _ mb (by fun_prop), selfGauss, partition, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((integrable_partition hr x).const_mul _) (.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp; ring
  refine ⟨?_, hG⟩
  have hae : ∀ᵐ y ∂q.meas, selfGauss ε q f y = Real.exp ((f y - y ^ 2 / 2) / ε.1) := by
    filter_upwards [h.ae_exp_eq] with y hy
    have e : partition ε q f y = Real.exp (f y / ε.1) := by
      rw [partition, ← hy.2]
      simp only [inner_eq]
    rw [selfGauss, e, ← Real.exp_add]; congr 1; field_simp; ring
  -- `b(I)² ≤ e^{1/(2ε)} q(I)` on a unit interval
  have hsq (n : ℤ) : b (Ico (n : ℝ) (n + 1)) ^ 2 ≤ ENNReal.ofReal (Real.exp (1 / (2 * ε.1))) * q.meas (Ico (n : ℝ) (n + 1)) := by
    set I := Ico (n : ℝ) (n + 1) with hI
    have low : ∀ y ∈ I, ENNReal.ofReal (Real.exp (-(1 / (2 * ε.1)))) * b I ≤ ENNReal.ofReal (selfGauss ε q f y) := by
      intro y hy
      rw [← hG y, ← setLIntegral_const]
      refine le_trans (setLIntegral_mono' measurableSet_Ico fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        (setLIntegral_le_lintegral I _)
      have h1 : (y - z) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_le]
        exact ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
      rw [neg_div, neg_le_neg_iff]
      gcongr
    have e : q.meas I = ∫⁻ y in I, ENNReal.ofReal (selfGauss ε q f y) ∂b := by
      have mG : Measurable fun y => ENNReal.ofReal (selfGauss ε q f y) := by
        have e' : (fun y => ENNReal.ofReal (selfGauss ε q f y)) = fun x => ∫⁻ y, ENNReal.ofReal (Real.exp (-(x - y) ^ 2 / (2 * ε.1))) ∂b :=
          funext fun x => (hG x).symm
        rw [e']
        exact Measurable.lintegral_prod_right (by fun_prop)
      rw [hb, setLIntegral_withDensity_eq_setLIntegral_mul _ mb mG measurableSet_Ico, ← setLIntegral_one]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae] with y hy
      rw [Pi.mul_apply, hy, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one, ← Real.exp_zero]
      congr 2; field_simp; ring
    have h2 : ENNReal.ofReal (Real.exp (-(1 / (2 * ε.1)))) * b I * b I ≤ q.meas I := by
      rw [e, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Ico low
    have h3 : ENNReal.ofReal (Real.exp (1 / (2 * ε.1))) * ENNReal.ofReal (Real.exp (-(1 / (2 * ε.1)))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    calc b I ^ 2 = ENNReal.ofReal (Real.exp (1 / (2 * ε.1))) * (ENNReal.ofReal (Real.exp (-(1 / (2 * ε.1)))) * b I * b I) := by
          rw [← mul_assoc, ← mul_assoc, h3, one_mul, sq]
      _ ≤ _ := by gcongr
  obtain ⟨a, ha, hi⟩ := hq
  set K := ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂q.meas with hK
  have hK0 : 0 ≤ K := integral_nonneg fun y => (Real.exp_pos _).le
  have htail (n : ℤ) : q.meas (Ico (n : ℝ) (n + 1)) ≤ ENNReal.ofReal (K * Real.exp a * Real.exp (-(a / 2 * (n : ℝ) ^ 2))) := by
    set c := Real.exp (a * ((n : ℝ) ^ 2 / 2 - 1)) with hc
    have hsub : Ico (n : ℝ) (n + 1) ⊆ {y | c ≤ Real.exp (a * ‖y‖ ^ 2)} := by
      intro y hy
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha.le)
      rw [Real.norm_eq_abs, sq_abs]
      rcases le_or_gt 0 n with hn | hn
      · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [hy.1]
      · have : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast hn
        nlinarith [hy.2, sq_nonneg ((n : ℝ) + 2)]
    have h1 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun y => (Real.exp_pos _).le) hi c
    have h2 : q.meas.real (Ico (n : ℝ) (n + 1)) ≤ K * Real.exp a * Real.exp (-(a / 2 * (n : ℝ) ^ 2)) := by
      have h3 : c * q.meas.real (Ico (n : ℝ) (n + 1)) ≤ K :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans h1
      have h4 : Real.exp a * Real.exp (-(a / 2 * (n : ℝ) ^ 2)) * c = 1 := by
        rw [hc, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
      calc q.meas.real (Ico (n : ℝ) (n + 1))
          = Real.exp a * Real.exp (-(a / 2 * (n : ℝ) ^ 2)) * (c * q.meas.real (Ico (n : ℝ) (n + 1))) := by
            rw [← mul_assoc, h4, one_mul]
        _ ≤ Real.exp a * Real.exp (-(a / 2 * (n : ℝ) ^ 2)) * K := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    rw [← ofReal_measureReal (measure_ne_top q.meas _)]
    exact ENNReal.ofReal_le_ofReal h2
  set D := K * Real.exp a * Real.exp (1 / (2 * ε.1)) with hD
  have hbn (n : ℤ) : b (Ico (n : ℝ) (n + 1)) ≤ ENNReal.ofReal (√D * Real.exp (-(a / 4 * (n : ℝ) ^ 2))) := by
    have h1 : b (Ico (n : ℝ) (n + 1)) ^ 2 ≤ ENNReal.ofReal (√D * Real.exp (-(a / 4 * (n : ℝ) ^ 2))) ^ 2 := by
      refine (hsq n).trans ((mul_le_mul_right (htail n) _).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow (by positivity), mul_pow,
        Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul, hD]
      congr 1
      rw [show ((2 : ℕ) : ℝ) * -(a / 4 * (n : ℝ) ^ 2) = -(a / 2 * (n : ℝ) ^ 2) by push_cast; ring]
      ring
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1
  have hs : Summable fun n : ℤ => √D * Real.exp (-(a / 4 * (n : ℝ) ^ 2)) := by
    refine Summable.mul_left _ ?_
    have hn : Summable fun n : ℕ => Real.exp (-(a / 4 * (n : ℝ) ^ 2)) := by
      have hg : Summable fun n : ℕ => Real.exp ((n : ℝ) * (-(a / 4))) := Real.summable_exp_nat_mul_iff.2 (by linarith)
      refine hg.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => Real.exp_le_exp.2 ?_
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      nlinarith
    refine Summable.of_nat_of_neg (by simpa using hn) ?_
    simpa using hn
  refine ⟨?_⟩
  have hu : (⋃ n : ℤ, Ico (n : ℝ) (n + 1)) = univ :=
    eq_univ_of_forall fun y => mem_iUnion.2 ⟨⌊y⌋, Int.floor_le y, Int.lt_floor_add_one y⟩
  calc b univ ≤ ∑' n : ℤ, b (Ico (n : ℝ) (n + 1)) := by rw [← hu]; exact measure_iUnion_le _
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (√D * Real.exp (-(a / 4 * (n : ℝ) ^ 2))) := ENNReal.tsum_le_tsum hbn
    _ = ENNReal.ofReal (∑' n : ℤ, √D * Real.exp (-(a / 4 * (n : ℝ) ^ 2))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **l. 12114–12117**: `g_b → 0` at both ends -/
theorem tendsto_selfGauss (h : IsDualPair ε q q f f) (hr : ∀ x, RowFinite ε q f x) (hq : HasGaussianMoment q.meas) :
    Tendsto (selfGauss ε q f) (cocompact ℝ) (𝓝 0) := by
  have hε := ε.2
  obtain ⟨hb, hG⟩ := isFiniteMeasure_selfFactor h hr hq
  set b := q.meas.withDensity fun y => ENNReal.ofReal (Real.exp ((y ^ 2 / 2 - f y) / ε.1))
  have : (cocompact ℝ).IsCountablyGenerated := by rw [cocompact_eq_atBot_atTop]; infer_instance
  have h0 : Tendsto (fun x => ∫⁻ y, ENNReal.ofReal (Real.exp (-(x - y) ^ 2 / (2 * ε.1))) ∂b) (cocompact ℝ) (𝓝 (∫⁻ _, 0 ∂b)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun x => by fun_prop)
      (.of_forall fun x => .of_forall fun y => ?_) (by rw [lintegral_one]; exact measure_ne_top _ _) (.of_forall fun y => ?_)
    · rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    · rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
      have h1 : Tendsto (fun x : ℝ => ‖x - y‖) (cocompact ℝ) atTop :=
        tendsto_norm_cocompact_atTop.comp (Homeomorph.subRight y).isClosedEmbedding.tendsto_cocompact
      have h2 := ((tendsto_pow_atTop two_ne_zero).comp h1).atTop_div_const (by positivity : (0 : ℝ) < 2 * ε.1)
      refine (tendsto_neg_atTop_atBot.comp h2).congr fun x => ?_
      simp only [Function.comp, Real.norm_eq_abs, sq_abs, neg_div]
  rw [lintegral_zero] at h0
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  rw [ENNReal.toReal_zero] at h3
  refine h3.congr fun x => ?_
  rw [Function.comp, hG, ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.exp_pos _).le (partition_pos hr x).le

/-- the self mean is at most `x` at arbitrarily large `x`, and at least `x` at arbitrarily small `x` -/
theorem exists_self_le (h : IsDualPair ε q q f f) (hr : ∀ x, RowFinite ε q f x) (hq : HasGaussianMoment q.meas) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (R : ℝ) : ∃ x, R ≤ σ * x ∧ σ * (condMean ε q q x - x) ≤ 0 := by
  have hε := ε.2
  by_contra! hc
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  set x0 := σ * R with hx0
  have gpos (x : ℝ) : 0 < selfGauss ε q f x := mul_pos (Real.exp_pos _) (partition_pos hr x)
  have step (x δ : ℝ) (hx : R ≤ σ * x) (hδ : 0 ≤ δ) :
      selfGauss ε q f x * Real.exp (-(δ ^ 2 / (2 * ε.1))) ≤ selfGauss ε q f (x + σ * δ) := by
    have h1 := partition_jensen h hr x (x + σ * δ)
    have h2 := hc x hx
    set m := condMean ε q q x
    have h3 : Real.exp (-x ^ 2 / (2 * ε.1)) * Real.exp (-(δ ^ 2 / (2 * ε.1))) ≤
        Real.exp (-(x + σ * δ) ^ 2 / (2 * ε.1)) * Real.exp ((x + σ * δ - x) * m / ε.1) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have e : -(x + σ * δ) ^ 2 / (2 * ε.1) + (x + σ * δ - x) * m / ε.1 =
          -x ^ 2 / (2 * ε.1) + -(δ ^ 2 / (2 * ε.1)) + δ * (σ * (m - x)) / ε.1 := by
        have : (x + σ * δ) ^ 2 = x ^ 2 + 2 * σ * δ * x + δ ^ 2 := by linear_combination δ ^ 2 * hσ
        rw [this]; field_simp; ring
      rw [e]
      have : 0 ≤ δ * (σ * (m - x)) / ε.1 := div_nonneg (mul_nonneg hδ h2.le) hε.le
      linarith
    calc selfGauss ε q f x * Real.exp (-(δ ^ 2 / (2 * ε.1)))
        = partition ε q f x * (Real.exp (-x ^ 2 / (2 * ε.1)) * Real.exp (-(δ ^ 2 / (2 * ε.1)))) := by rw [selfGauss]; ring
      _ ≤ partition ε q f x * (Real.exp (-(x + σ * δ) ^ 2 / (2 * ε.1)) * Real.exp ((x + σ * δ - x) * m / ε.1)) :=
          mul_le_mul_of_nonneg_left h3 (partition_pos hr x).le
      _ = Real.exp (-(x + σ * δ) ^ 2 / (2 * ε.1)) * (partition ε q f x * Real.exp ((x + σ * δ - x) * m / ε.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have grid (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (hn : n ≠ 0) :
      selfGauss ε q f x0 * Real.exp (-(T ^ 2 / (2 * ε.1) / n)) ≤ selfGauss ε q f (x0 + σ * T) := by
    set δ := T / n with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have ind (k : ℕ) : selfGauss ε q f x0 * Real.exp (-(k * (δ ^ 2 / (2 * ε.1)))) ≤ selfGauss ε q f (x0 + σ * (k * δ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hx : R ≤ σ * (x0 + σ * (k * δ)) := by
          have : σ * (x0 + σ * (k * δ)) = R + k * δ := by rw [hx0]; linear_combination (R + k * δ) * hσ
          rw [this]; exact le_add_of_nonneg_right (by positivity)
        have h1 := step _ δ hx hδ0
        have e : x0 + σ * ((k + 1 : ℕ) * δ) = x0 + σ * (k * δ) + σ * δ := by push_cast; ring
        rw [e]
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans h1)
        rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have h1 := ind n
    have e1 : (n : ℝ) * δ = T := by rw [hδ]; field_simp
    have e2 : (n : ℝ) * (δ ^ 2 / (2 * ε.1)) = T ^ 2 / (2 * ε.1) / n := by rw [hδ]; field_simp
    rwa [e1, e2] at h1
  have low (T : ℝ) (hT : 0 ≤ T) : selfGauss ε q f x0 ≤ selfGauss ε q f (x0 + σ * T) := by
    have h1 : Tendsto (fun n : ℕ => selfGauss ε q f x0 * Real.exp (-(T ^ 2 / (2 * ε.1) / n))) atTop (𝓝 (selfGauss ε q f x0)) := by
      have h2 := (tendsto_const_div_atTop_nhds_zero_nat (T ^ 2 / (2 * ε.1))).neg
      rw [neg_zero] at h2
      have h3 := ((Real.continuous_exp.tendsto 0).comp h2).const_mul (selfGauss ε q f x0)
      rwa [Real.exp_zero, mul_one] at h3
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ne_atTop 0] with n hn using grid T hT n hn
  have far : Tendsto (fun T : ℝ => selfGauss ε q f (x0 + σ * T)) atTop (𝓝 0) := by
    refine (tendsto_selfGauss h hr hq).comp ?_
    have h1 : Tendsto (fun T : ℝ => T) atTop (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]; exact le_sup_right
    exact ((Homeomorph.addLeft x0).isClosedEmbedding.tendsto_cocompact.comp
      (Homeomorph.mulLeft₀ σ hσ0).isClosedEmbedding.tendsto_cocompact).comp h1
  have := ge_of_tendsto far (by filter_upwards [eventually_ge_atTop 0] with T hT using low T hT)
  exact (gpos x0).not_ge this

/-- **l. 12119–12127**: the cross mean is unbounded on both sides when the target has full support -/
theorem exists_cross_ge (h : IsDualPair ε q ν f g) (hr : ∀ x, RowFinite ε ν g x) (hs : ν.meas.IsOpenPosMeasure) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (M : ℝ) : ∃ R, ∀ x, R ≤ σ * x → M ≤ σ * condMean ε q ν x := by
  have hε := ε.2
  have hg := h.measurable_right
  set A : Set ℝ := {y | M + 1 ≤ σ * y} with hA
  have mA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have i0 := integrable_partition hr 0
  set J := ∫ y in A, Real.exp ((0 * y - g y) / ε.1) ∂ν.meas with hJ
  have hJ0 : 0 < J := by
    rw [hJ, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun y => (Real.exp_pos _).le) i0.integrableOn]
    have : Function.support (fun y => Real.exp ((0 * y - g y) / ε.1)) = univ :=
      eq_univ_of_forall fun y => (Real.exp_pos _).ne'
    rw [this, univ_inter]
    have hopen : IsOpen {y : ℝ | M + 1 < σ * y} := isOpen_lt continuous_const (by fun_prop)
    refine (hopen.measure_pos ν.meas ⟨σ * (M + 2), ?_⟩).trans_le (measure_mono fun y (hy : M + 1 < σ * y) => hy.le)
    show M + 1 < σ * (σ * (M + 2))
    rw [← mul_assoc, ← sq, hσ, one_mul]; linarith
  set Z0 := partition ε ν g 0
  have hZ0 := partition_pos hr 0
  refine ⟨max 1 (ε.1 * Real.log (Z0 / J)), fun x hx => ?_⟩
  have hx1 : 1 ≤ σ * x := (le_max_left _ _).trans hx
  have h1 : Real.exp (σ * x * (M + 1) / ε.1) * J ≤ partition ε ν g x := by
    rw [hJ, ← integral_const_mul]
    refine (integral_mono_ae (i0.integrableOn.const_mul _) (integrable_partition hr x).integrableOn ?_).trans
      (setIntegral_le_integral (integrable_partition hr x) (.of_forall fun y => (Real.exp_pos _).le))
    filter_upwards [ae_restrict_mem mA] with y hy
    rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
    refine (div_le_div_iff_of_pos_right hε).2 ?_
    have h2 : σ * x * (M + 1) ≤ σ * x * (σ * y) := mul_le_mul_of_nonneg_left hy (by linarith)
    have h3 : σ * x * (σ * y) = x * y := by linear_combination x * y * hσ
    linarith
  have h2 := partition_jensen h hr x 0
  set m := condMean ε q ν x
  have h3 : Real.exp (σ * x * (M + 1) / ε.1 + (0 - x) * m / ε.1) ≤ Z0 / J := by
    rw [le_div_iff₀ hJ0, Real.exp_add]
    calc Real.exp (σ * x * (M + 1) / ε.1) * Real.exp ((0 - x) * m / ε.1) * J
        = (Real.exp (σ * x * (M + 1) / ε.1) * J) * Real.exp ((0 - x) * m / ε.1) := by ring
      _ ≤ partition ε ν g x * Real.exp ((0 - x) * m / ε.1) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Z0 := h2
  have h4 := (Real.le_log_iff_exp_le (div_pos hZ0 hJ0)).2 h3
  rw [← add_div, div_le_iff₀ hε] at h4
  have h5 : x * m = σ * x * (σ * m) := by linear_combination -(x * m) * hσ
  have h6 : ε.1 * Real.log (Z0 / J) ≤ σ * x := (le_max_right _ _).trans hx
  have h7 : σ * x * (M + 1 - σ * m) ≤ σ * x * 1 := by nlinarith
  have := le_of_mul_le_mul_left h7 (by linarith)
  linarith

/-- a finite measure on the line without point masses has no atoms -/
theorem noAtoms_of_nullSingleton (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] : NoAtoms μ := by
  refine NoAtoms.mk' fun s ms hs => ?_
  have h0 : μ s ≠ 0 := hs.ne'
  have h1 : μ s ≠ ⊤ := measure_ne_top _ _
  set r := (μ s)⁻¹ • μ.restrict s with hr
  have : IsProbabilityMeasure r := by
    refine ⟨?_⟩
    rw [hr, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]
  have r0 (x : ℝ) : r {x} = 0 := by
    have : μ.restrict s {x} = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) bot_le
    rw [hr, Measure.smul_apply, this, smul_zero]
  have hc : Continuous (cdf r) := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    have e := (cdf r).measure_singleton a
    rw [measure_cdf, r0, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at e
    have e' : Function.leftLim (cdf r) a = cdf r a := le_antisymm ((monotone_cdf r).leftLim_le le_rfl) e
    refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
    · exact (monotone_cdf r).continuousWithinAt_Iio_iff_leftLim_eq.2 e'
    · exact ((cdf r).right_continuous a).mono Ioi_subset_Ici_self
  obtain ⟨x, hx⟩ : ∃ x, cdf r x = 1 / 2 := by
    obtain ⟨x1, h1⟩ := ((tendsto_cdf_atBot r).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
    obtain ⟨x2, h2⟩ := ((tendsto_cdf_atTop r).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨x1, h1.le⟩ ⟨x2, h2.le⟩
  have e : μ (Iic x ∩ s) = μ s * ENNReal.ofReal (1 / 2) := by
    rw [← hx, ofReal_cdf, hr, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul,
      Measure.restrict_apply measurableSet_Iic]
  have h2 : ENNReal.ofReal (1 / 2) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  have h3 : ENNReal.ofReal (1 / 2) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  refine ⟨Iic x ∩ s, inter_subset_right, ?_, ?_⟩
  · rw [e]; exact ENNReal.mul_pos h0 h3
  · rw [e]
    conv_rhs => rw [← mul_one (μ s)]
    exact ENNReal.mul_lt_mul_right h0 h1 h2

theorem nullSingleton_of_noAtoms (μ : Measure ℝ) (h : NoAtoms μ) : NullSingletonClass μ :=
  ⟨fun x => by_contra fun h0 => h.not_isAtom _ (Measure.isAtom_singleton_iff.2 (pos_iff_ne_zero.2 h0))⟩

/-- one step keeps full support and the absence of atoms -/
theorem step_support (ε : Coeff) {p q : PTwo ℝ} (hm : HasGaussianMoment p.meas) (hs : p.meas.IsOpenPosMeasure) (h : ℝ)
    (hq : HasGaussianMoment q.meas) (h01 : h ∈ Icc (0 : ℝ) 1) (ho : q.meas.IsOpenPosMeasure) (ha : NoAtoms q.meas) :
    (step ε p h q).meas.IsOpenPosMeasure ∧ NoAtoms (step ε p h q).meas := by
  set T : ℝ → ℝ := fun x => x + h • velocity ε q p x with hT
  have eT : (step ε p h q).meas = q.meas.map T := by rw [step_meas]
  have an : AnalyticOnNhd ℝ T univ := by
    have a1 := analyticOnNhd_condMean ε (q := q) (ν := p) (.inl hm)
    have a2 := analyticOnNhd_condMean ε (q := q) (ν := q) (.inr rfl)
    exact analyticOnNhd_id.add ((a1.sub a2).const_smul (c := h))
  have cT : Continuous T := continuousOn_univ.1 an.continuousOn
  have hsurj : Function.Surjective T := by
    obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
    obtain ⟨f1, g1, hc⟩ := exists_isDualPair ε q p
    have r1 (x : ℝ) := hf.rowFinite (.inr rfl) x
    have r2 (x : ℝ) := hc.rowFinite (.inl hm) x
    have big (σ : ℝ) (hσ : σ ^ 2 = 1) (M : ℝ) : ∃ x, M ≤ σ * T x := by
      obtain ⟨R, hR⟩ := exists_cross_ge hc r2 hs hσ M
      obtain ⟨x, hx, hself⟩ := exists_self_le hf r1 hq hσ (max R M)
      refine ⟨x, ?_⟩
      have h1 := hR x ((le_max_left _ _).trans hx)
      have h2 : M ≤ σ * x := (le_max_right _ _).trans hx
      have e : σ * T x = (1 - h) * (σ * x) + h * (σ * condMean ε q p x) - h * (σ * (condMean ε q q x - x)) := by
        simp only [hT, velocity, smul_eq_mul]; ring
      have k1 := mul_le_mul_of_nonneg_left h2 (by linarith [h01.2] : (0 : ℝ) ≤ 1 - h)
      have k2 := mul_le_mul_of_nonneg_left h1 h01.1
      have k3 := mul_nonpos_of_nonneg_of_nonpos h01.1 hself
      linarith
    intro y
    obtain ⟨x1, h1⟩ := big (-1) (by norm_num) (-y)
    obtain ⟨x2, h2⟩ := big 1 (by norm_num) y
    exact mem_range_of_exists_le_of_exists_ge cT ⟨x1, by linarith⟩ ⟨x2, by linarith⟩
  have hcount (y : ℝ) : {x | T x = y}.Countable := by
    have disc : DiscreteTopology {x | T x = y} := by
      rw [discreteTopology_subtype_iff']
      intro x hx
      have h1 : ∀ᶠ z in 𝓝[≠] x, T z ≠ y := by
        rcases (an x (mem_univ x)).eventually_eq_or_eventually_ne (g := fun _ => y) analyticAt_const with h2 | h2
        · exfalso
          have h3 : EqOn T (fun _ => y) univ :=
            an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ x) h2
          obtain ⟨z, hz⟩ := hsurj (y + 1)
          rw [h3 (mem_univ z)] at hz
          linarith
        · exact h2
      rw [eventually_nhdsWithin_iff] at h1
      obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 h1
      refine ⟨U, hUo, Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
      by_contra hne
      exact hU hz.1 hne hz.2
    exact countable_coe_iff.1 (countable_of_Lindelof_of_discrete)
  have nq := nullSingleton_of_noAtoms q.meas ha
  have n1 : NullSingletonClass (q.meas.map T) := by
    refine ⟨fun y => ?_⟩
    rw [Measure.map_apply cT.measurable (MeasurableSet.singleton y)]
    exact (hcount y).measure_zero q.meas
  refine ⟨?_, ?_⟩
  · rw [eT]; exact cT.isOpenPosMeasure_map hsurj
  · rw [eT]; exact noAtoms_of_nullSingleton _

end SGF.SupportProof

namespace SGF.IterationText
/-- **l. 12135–12136**, for every target with a Gaussian moment and full support: the update preserves full support and the absence of atoms; every population iterate from the
standard Gaussian law has both, and a Gaussian moment -/
theorem support_atoms (ε : Coeff) {p : PTwo ℝ} (hm : HasGaussianMoment p.meas) (hs : p.meas.IsOpenPosMeasure) :
    (∀ (q : PTwo ℝ) (h : ℝ), HasGaussianMoment q.meas → h ∈ Icc (0 : ℝ) 1 → q.meas.IsOpenPosMeasure → NoAtoms q.meas →
      (step ε p h q).meas.IsOpenPosMeasure ∧ NoAtoms (step ε p h q).meas) ∧
    ∀ (γ : PTwo ℝ) (h : ℕ → ℝ), γ.meas = gaussianReal 0 1 → (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ,
      HasGaussianMoment (iterate ε p h γ k).meas ∧ (iterate ε p h γ k).meas.IsOpenPosMeasure ∧ NoAtoms (iterate ε p h γ k).meas := by
  have hstep : ∀ (q : PTwo ℝ) (h : ℝ), HasGaussianMoment q.meas → h ∈ Icc (0 : ℝ) 1 → q.meas.IsOpenPosMeasure → NoAtoms q.meas →
      (step ε p h q).meas.IsOpenPosMeasure ∧ NoAtoms (step ε p h q).meas :=
    fun q h hq h01 ho ha => SGF.SupportProof.step_support ε hm hs h hq h01 ho ha
  refine ⟨hstep, fun γ h hγ hh => ?_⟩
  have hγm : HasGaussianMoment γ.meas := by
    rw [hγ]; exact IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  have gm : ∀ k : ℕ, HasGaussianMoment (iterate ε p h γ k).meas := by
    obtain ⟨a1, ha1, i1⟩ := hγm
    obtain ⟨a2, ha2, i2⟩ := hm
    set a := min a1 a2 with ha
    have a0 : 0 < a := lt_min ha1 ha2
    set C := max (∫ x, Real.exp (a1 * ‖x‖ ^ 2) ∂γ.meas) (∫ x, Real.exp (a2 * ‖x‖ ^ 2) ∂p.meas) with hC
    have low : ∀ (r : PTwo ℝ) (b : ℝ), a ≤ b → Integrable (fun x => Real.exp (b * ‖x‖ ^ 2)) r.meas →
        ∫ x, Real.exp (b * ‖x‖ ^ 2) ∂r.meas ≤ C → GaussianMomentLE a C r.meas := by
      intro r b hb hi hle
      refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))) ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hle
    obtain ⟨C1, hC1, hgm⟩ := gaussian_moment_iterate a C ε.1 a0
    intro k
    have hc : (0 : ℝ) < 1 / (4 * C1 ^ 2 * Real.exp 1) := by positivity
    have hsmall : 2 * (1 / (4 * C1 ^ 2 * Real.exp 1)) * C1 ^ 2 * Real.exp 1 < 1 := by
      have : 2 * (1 / (4 * C1 ^ 2 * Real.exp 1)) * C1 ^ 2 * Real.exp 1 = 1 / 2 := by
        have := (Real.exp_pos 1).ne'
        have := hC1.ne'
        field_simp; ring
      rw [this]; norm_num
    have h1 := ((hgm ε γ p le_rfl (low γ a1 (min_le_left _ _) i1 (le_max_left _ _))
      (low p a2 (min_le_right _ _) i2 (le_max_right _ _)) h hh k).2 _ hc hsmall).2
    refine ⟨_, hc, ⟨by fun_prop, ?_⟩⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  intro k
  refine ⟨gm k, ?_⟩
  induction k with
  | zero =>
    have h1 : (iterate ε p h γ 0).meas = gaussianReal 0 1 := hγ
    rw [h1]
    exact ⟨(gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure, by have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero; exact SGF.SupportProof.noAtoms_of_nullSingleton _⟩
  | succ k ih => exact hstep _ _ (gm k) (hh k) ih.1 ih.2

end SGF.IterationText
