module
public import Mathlib
public import SinkhornGradientFlow.Plans.Payoff
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Independent.LogCosh

/-!
# Remark `sc:nonanalytic` (line 8217): loss of analyticity at a Gaussian target
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF.LCosh

variable {ε : Coeff} {γ : PTwo ℝ}

lemma integrable_exp_gauss (a : ℝ) : Integrable (fun y => Real.exp (a * y)) (gaussianReal 0 1) :=
  integrable_exp_mul_gaussianReal a

lemma integral_tanh_gauss (a : ℝ) : ∫ y, Real.tanh (a * y) ∂gaussianReal 0 1 = 0 := by
  have h : ∫ y, Real.tanh (a * y) ∂(gaussianReal 0 1).map (fun y => -y)
      = ∫ y, Real.tanh (a * y) ∂gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  rw [integral_map (by fun_prop)] at h
  · simp only [mul_neg, Real.tanh_neg, integral_neg] at h
    linarith
  · have : Continuous fun y => Real.tanh (a * y) :=
      continuous_iff_continuousAt.2 fun y =>
        ((hasDerivAt_tanh' (a * y)).continuousAt).comp (f := fun y => a * y)
          (by fun_prop)
    exact this.aestronglyMeasurable

lemma exp_div_cosh (t : ℝ) : Real.exp t / Real.cosh t = 1 + Real.tanh t := by
  have h := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh, add_div, div_self h]

lemma integral_exp_div_cosh (a : ℝ) :
    Integrable (fun y => Real.exp (a * y) / Real.cosh (a * y)) (gaussianReal 0 1) ∧
      ∫ y, Real.exp (a * y) / Real.cosh (a * y) ∂gaussianReal 0 1 = 1 := by
  have c : Continuous fun y => Real.tanh (a * y) :=
    continuous_iff_continuousAt.2 fun y =>
      ((hasDerivAt_tanh' (a * y)).continuousAt).comp (f := fun y => a * y) (by fun_prop)
  have i : Integrable (fun y => Real.tanh (a * y)) (gaussianReal 0 1) :=
    Integrable.of_bound c.aestronglyMeasurable 1
      (Eventually.of_forall fun y => (Real.abs_tanh_lt_one _).le)
  simp only [exp_div_cosh]
  refine ⟨(integrable_const _).add i, ?_⟩
  rw [integral_add (integrable_const _) i, integral_tanh_gauss]
  simp

lemma integral_exp_sym (a : ℝ) {s : ℝ} (hs : s = a ∨ s = -a) :
    ∫ y, Real.exp (s * y) / Real.cosh (a * y) ∂gaussianReal 0 1 = 1 ∧
      Integrable (fun y => Real.exp (s * y) / Real.cosh (a * y)) (gaussianReal 0 1) := by
  have e : (fun y => Real.exp (s * y) / Real.cosh (a * y))
      = fun y => Real.exp (s * y) / Real.cosh (s * y) := by
    funext y
    rcases hs with h | h
    · rw [h]
    · rw [h, neg_mul, Real.cosh_neg]
  rw [e]
  exact ⟨(integral_exp_div_cosh s).2, (integral_exp_div_cosh s).1⟩

lemma continuous_L_mul (b : ℝ) : Continuous fun y => L (b * y) :=
  (continuous_Ld 0).comp (by fun_prop)

/-- `A(q_X, γ) = ε ∫ log cosh(xy/ε) dγ`, `X = (x,-x)` -/
lemma payoff_two (hγ : γ.meas = gaussianReal 0 1) (x : ℝ) :
    payoff ε (empirical ![x, -x]) γ = ε.1 * ∫ y, Real.log (Real.cosh (x * y / ε.1)) ∂γ.meas := by
  have h0 := ε.2
  set g : ℝ → ℝ := fun y => ε.1 * L (x / ε.1 * y) with hg
  have mg : Measurable g := ((continuous_L_mul _).const_mul _).measurable
  have eL : ∀ y, x * y / ε.1 = x / ε.1 * y := fun y => by ring
  set d : ℝ × ℝ → ℝ := fun z => Real.exp ((⟪z.1, z.2⟫ - (0 : ℝ → ℝ) z.1 - g z.2) / ε.1) with hd
  have md : Measurable d := by
    have := mg
    fun_prop
  have dval : ∀ z y : ℝ, d (z, y) = Real.exp (z / ε.1 * y) / Real.cosh (x / ε.1 * y) := by
    intro z y
    have e : (⟪z, y⟫ - (0 : ℝ) - g y) / ε.1 = z / ε.1 * y - L (x / ε.1 * y) := by
      simp only [hg, RCLike.inner_apply, conj_trivial]
      field_simp
      ring
    simp only [hd, Pi.zero_apply, e, Real.exp_sub, L, Real.exp_log (Real.cosh_pos _)]
  have qm : (empirical ![x, -x]).meas
      = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac (-x)) := by
    rw [empirical_meas]
    simp [empiricalMeasure, Fin.sum_univ_two]
  have hq : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac (-x))) := by
    rw [← qm]; infer_instance
  -- the two one-dimensional integrals of the density
  have inner_y : ∀ z, z = x ∨ z = -x →
      ∫⁻ y, ENNReal.ofReal (d (z, y)) ∂gaussianReal 0 1 = 1 := by
    intro z hz
    have hs : z / ε.1 = x / ε.1 ∨ z / ε.1 = -(x / ε.1) := by
      rcases hz with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, neg_div])
    obtain ⟨v, i⟩ := integral_exp_sym (x / ε.1) hs
    simp only [dval]
    rw [← ofReal_integral_eq_lintegral_ofReal i
      (Eventually.of_forall fun y => div_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le), v,
      ENNReal.ofReal_one]
  have two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have inner_z : ∀ y, ∫⁻ z, ENNReal.ofReal (d (z, y))
      ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac (-x))) = 1 := by
    intro y
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
      dval, dval, smul_eq_mul]
    set t := x / ε.1 * y with ht
    have e : -x / ε.1 * y = -t := by rw [ht]; ring
    have c := (Real.cosh_pos t).ne'
    rw [e, ← ENNReal.ofReal_add (div_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le)
      (div_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le)]
    have s : Real.exp t / Real.cosh t + Real.exp (-t) / Real.cosh t = 2 := by
      rw [← add_div, div_eq_iff c, Real.cosh_eq]
      ring
    rw [s, ENNReal.ofReal_ofNat, two]
  have D : IsDualPair ε (empirical ![x, -x]) γ 0 g := by
    refine ⟨measurable_const, mg, ?_⟩
    change IsCoupling (((empirical ![x, -x]).meas.prod γ.meas).withDensity
      fun z => ENNReal.ofReal (d z)) _ _
    rw [qm, hγ]
    refine ⟨?_, ?_⟩
    · ext s hs
      rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs),
        ← lintegral_indicator (measurable_fst hs),
        lintegral_prod _ ((md.ennreal_ofReal.indicator (measurable_fst hs)).aemeasurable)]
      have e : ∀ z, ∫⁻ y, (Prod.fst ⁻¹' s).indicator (fun w => ENNReal.ofReal (d w)) (z, y)
          ∂gaussianReal 0 1 = s.indicator (fun z => ∫⁻ y, ENNReal.ofReal (d (z, y))
            ∂gaussianReal 0 1) z := by
        intro z
        by_cases hz : z ∈ s <;> simp [hz]
      simp only [e]
      rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' _ (by
          exact (md.ennreal_ofReal.lintegral_prod_right').indicator hs),
        lintegral_dirac' _ (by exact (md.ennreal_ofReal.lintegral_prod_right').indicator hs),
        Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ hs]
      have ind : ∀ z, z = x ∨ z = -x → s.indicator
          (fun z => ∫⁻ y, ENNReal.ofReal (d (z, y)) ∂gaussianReal 0 1) z = s.indicator 1 z := by
        intro z hz
        by_cases h : z ∈ s
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, inner_y z hz, Pi.one_apply]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      rw [ind x (Or.inl rfl), ind (-x) (Or.inr rfl)]
    · ext s hs
      rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs),
        ← lintegral_indicator (measurable_snd hs),
        lintegral_prod_symm' _ (md.ennreal_ofReal.indicator (measurable_snd hs))]
      have e : ∀ y, ∫⁻ z, (Prod.snd ⁻¹' s).indicator (fun w => ENNReal.ofReal (d w)) (z, y)
          ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac (-x)))
            = s.indicator (fun _ => (1 : ℝ≥0∞)) y := by
        intro y
        by_cases hy : y ∈ s
        · simp only [Set.indicator_of_mem hy, ← inner_z y]
          exact lintegral_congr fun z => by simp [hy]
        · simp [hy]
      simp only [e]
      rw [lintegral_indicator hs, setLIntegral_one]
  rw [(payoff_spec ε _ γ).1 0 g D]
  simp only [Pi.zero_apply, integral_zero, zero_add, hg, integral_const_mul, L, eL]

/-! ### derivatives under the integral -/

def F (ε : Coeff) (n : ℕ) (x : ℝ) : ℝ := ∫ y, Ld n (x * y / ε.1) * (y / ε.1) ^ n ∂gaussianReal 0 1

lemma integrable_abs_pow (n : ℕ) : Integrable (fun y : ℝ => |y| ^ n) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) n (gaussianReal 0 1) := memLp_id_gaussianReal n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact h.integrable_norm_pow hn

lemma integrable_F (ε : Coeff) (n : ℕ) (x : ℝ) :
    Integrable (fun y => Ld n (x * y / ε.1) * (y / ε.1) ^ n) (gaussianReal 0 1) := by
  have h0 := ε.2
  have m : AEStronglyMeasurable (fun y => Ld n (x * y / ε.1) * (y / ε.1) ^ n)
      (gaussianReal 0 1) :=
    (((continuous_Ld n).comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  cases n with
  | zero =>
    refine Integrable.mono' ((integrable_abs_pow 1).const_mul (|x| / ε.1)) m
      (Eventually.of_forall fun y => ?_)
    rw [pow_zero, mul_one, Real.norm_eq_abs]
    refine (abs_L_le _).trans_eq ?_
    rw [abs_div, abs_mul, abs_of_pos h0, pow_one]
    ring
  | succ n =>
    obtain ⟨C, hC⟩ := abs_Ld_succ_le n
    refine Integrable.mono' ((integrable_abs_pow (n + 1)).const_mul (C / ε.1 ^ (n + 1))) m
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_pos h0, div_pow]
    refine (mul_le_mul_of_nonneg_right (hC _) (by positivity)).trans_eq ?_
    ring

lemma hasDerivAt_F (ε : Coeff) (n : ℕ) (x : ℝ) : HasDerivAt (F ε n) (F ε (n + 1) x) x := by
  have h0 := ε.2
  obtain ⟨C, hC⟩ := abs_Ld_succ_le n
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun x y => Ld n (x * y / ε.1) * (y / ε.1) ^ n)
    (F' := fun x y => Ld (n + 1) (x * y / ε.1) * (y / ε.1) ^ (n + 1))
    (bound := fun y => C / ε.1 ^ (n + 1) * |y| ^ (n + 1)) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun x => (integrable_F ε n x).aestronglyMeasurable)
    (integrable_F ε n x) (integrable_F ε (n + 1) x).aestronglyMeasurable
    (Eventually.of_forall fun y z _ => ?_) ((integrable_abs_pow _).const_mul _)
    (Eventually.of_forall fun y z _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_pos h0, div_pow]
    refine (mul_le_mul_of_nonneg_right (hC _) (by positivity)).trans_eq ?_
    ring
  · have h1 : HasDerivAt (fun x => x * y / ε.1) (y / ε.1) z := by
      simpa using ((hasDerivAt_id z).mul_const y).div_const ε.1
    refine (((hasDerivAt_Ld n _).comp z h1).mul_const _).congr_deriv ?_
    ring

lemma F_zero_point (ε : Coeff) (n : ℕ) :
    F ε n 0 = Ld n 0 * (ε.1 ^ n)⁻¹ * ∫ y, y ^ n ∂gaussianReal 0 1 := by
  simp only [F, zero_mul, zero_div, div_pow, integral_const_mul, integral_div]
  ring

/-- even moments of the Gaussian grow faster than any geometric sequence -/
lemma moment_large (K : ℝ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, Even n → K ^ n ≤ ∫ y, y ^ n ∂gaussianReal 0 1 := by
  set S : Set ℝ := Ici (2 * K) with hS
  have pos : 0 < (gaussianReal 0 1).real S := by
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have h' := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h
    rw [hS, Real.volume_Ici] at h'
    exact ENNReal.top_ne_zero h'
  have big : ∀ᶠ n : ℕ in atTop, 1 ≤ 2 ^ n * (gaussianReal 0 1).real S :=
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).atTop_mul_const pos).eventually_ge_atTop 1
  filter_upwards [big] with n hn he
  have i : Integrable (fun y : ℝ => y ^ n) (gaussianReal 0 1) :=
    (integrable_abs_pow n).congr (Eventually.of_forall fun y => he.pow_abs y)
  have h1 : (2 * K) ^ n * (gaussianReal 0 1).real S ≤ ∫ y in S, y ^ n ∂gaussianReal 0 1 := by
    refine le_trans (le_of_eq ?_) (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      i.integrableOn measurableSet_Ici fun y hy => pow_le_pow_left₀ (by positivity) hy n)
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 := setIntegral_le_integral (s := S) i (Eventually.of_forall fun y => he.pow_nonneg y)
  refine le_trans ?_ (h1.trans h2)
  rw [mul_pow, mul_comm (2 ^ n), mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hn

theorem cross_payoff_not_analytic_aux (ε : Coeff) {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) :
    let A (x : ℝ) : ℝ := payoff ε (empirical ![x, -x]) γ
    (∀ x, A x = ε.1 * ∫ y, Real.log (Real.cosh (x * y / ε.1)) ∂γ.meas) ∧ ContDiff ℝ ∞ A ∧
      (∀ r > 0, ¬ Summable fun n : ℕ => |iteratedDeriv n A 0 / n.factorial| * r ^ n) ∧ ¬ AnalyticAt ℝ A 0 := by
  intro A
  have h0 := ε.2
  have hA : ∀ x, A x = ε.1 * ∫ y, Real.log (Real.cosh (x * y / ε.1)) ∂γ.meas :=
    fun x => payoff_two hγ x
  have hAF : A = fun x => ε.1 * F ε 0 x := by
    funext x
    rw [hA, hγ]
    simp only [F, pow_zero, mul_one, Ld, L]
  have der : ∀ n, iteratedDeriv n A = fun x => ε.1 * F ε n x := by
    intro n
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact hAF
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun x => ((hasDerivAt_F ε n x).const_mul _).deriv
  have smooth : ContDiff ℝ ∞ A := by
    refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
    rw [der m]
    exact fun x => ((hasDerivAt_F ε m x).const_mul _).differentiableAt
  have nsum : ∀ r > 0, ¬ Summable fun n : ℕ => |iteratedDeriv n A 0 / n.factorial| * r ^ n := by
    intro r hr hs
    obtain ⟨R, hR, hR'⟩ := exists_not_summable
    have freq : ∃ᶠ n : ℕ in atTop, ((2 * R) ^ n)⁻¹ < |Ld n 0 / n !| := by
      intro hcon
      refine hR' (Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_)
      filter_upwards [hcon] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right (not_lt.1 hn) (by positivity)).trans_eq ?_
      rw [mul_pow, mul_inv, div_pow, one_pow]
      field_simp
    have small : ∀ᶠ n : ℕ in atTop, |iteratedDeriv n A 0 / n.factorial| * r ^ n < ε.1 :=
      hs.tendsto_atTop_zero.eventually_lt_const h0
    have K0 : 0 < 2 * R * ε.1 / r := by positivity
    obtain ⟨n, hn, hsm, hm⟩ := (freq.and_eventually (small.and (moment_large _ K0))).exists
    have even : Even n := by
      rcases Nat.even_or_odd n with h | h
      · exact h
      · rw [Ld_odd h, zero_div, abs_zero] at hn
        exact absurd hn (not_lt.2 (by positivity))
    have hm' := hm even
    set mo := ∫ y, y ^ n ∂gaussianReal 0 1 with hmo
    have mo0 : 0 ≤ mo := le_trans (by positivity) hm'
    have e : |iteratedDeriv n A 0 / n.factorial| * r ^ n
        = ε.1 * (|Ld n 0 / n !| * (ε.1 ^ n)⁻¹ * mo * r ^ n) := by
      rw [der n]
      simp only [F_zero_point, ← hmo]
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos h0,
        abs_of_pos (inv_pos.2 (pow_pos h0 n)), abs_of_nonneg mo0]
      ring
    have ge : 1 ≤ |Ld n 0 / n !| * (ε.1 ^ n)⁻¹ * mo * r ^ n := by
      have h1 : ((2 * R) ^ n)⁻¹ * (ε.1 ^ n)⁻¹ * (2 * R * ε.1 / r) ^ n * r ^ n
          ≤ |Ld n 0 / n !| * (ε.1 ^ n)⁻¹ * mo * r ^ n := by gcongr
      refine le_trans (le_of_eq ?_) h1
      rw [div_pow]
      simp only [mul_pow]
      field_simp
    rw [e] at hsm
    exact hsm.not_ge (le_mul_of_one_le_right h0.le ge)
  refine ⟨hA, smooth, nsum, fun han => ?_⟩
  obtain ⟨r, hr, h⟩ := (taylor_of_analyticAt han).1
  exact nsum r hr h

end SGF.LCosh
