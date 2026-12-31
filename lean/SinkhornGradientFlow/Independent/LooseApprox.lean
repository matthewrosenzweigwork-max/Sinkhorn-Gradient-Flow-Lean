module
public import SinkhornGradientFlow.Independent.LooseCells
import SinkhornGradientFlow.Scales.Potential
import SinkhornGradientFlow.Functional.Moments
import SinkhornGradientFlow.Flow.Empirical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # N300, l. 13493: the wider class is the closure of the targets of the text

`U_h(x) = h⁻¹ ∫_x^{x+h} U` has the second derivative `(U'(x+h) - U'(x))/h`, which lies in `[1/2, 2]`. After centering and normalization these functions are
potentials of targets, and they converge to `U` in `C¹_loc` by the compactness of the class. Estimates with constants that do not depend on the target
therefore pass to the wider class. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section

namespace SGF.LimitText

/-- a target from its first two derivatives -/
theorem isRankTarget_of_deriv {V V' V'' : ℝ → ℝ} {q : PTwo ℝ} (h1 : ∀ x, HasDerivAt V (V' x) x) (h2 : ∀ x, HasDerivAt V' (V'' x) x) (hc : Continuous V'')
    (hb : ∀ x, V'' x ∈ Icc (1 / 2 : ℝ) 2) (hq : HasPotential q V) (h0 : ∫ x, x ∂q.meas = 0) : IsRankTarget V q := by
  have e1 : deriv V = V' := funext fun x => (h1 x).deriv
  have e2 : deriv V' = V'' := funext fun x => (h2 x).deriv
  have c1 : ContDiff ℝ 1 V' := contDiff_one_iff_deriv.2 ⟨fun x => (h2 x).differentiableAt, by rw [e2]; exact hc⟩
  have c2 : ContDiff ℝ 2 V := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun x => (h1 x).differentiableAt, by simp, by rw [e1]; exact c1⟩
  have e (x v : ℝ) : iteratedFDeriv ℝ 2 V x ![v, v] = v ^ 2 * V'' x := by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two, iteratedDeriv_succ, iteratedDeriv_one, e1, e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
  refine ⟨c2, fun x v => ?_, fun x v => ?_, hq, h0⟩ <;> rw [e, Real.norm_eq_abs, sq_abs]
  · nlinarith [sq_nonneg v, (hb x).1]
  · nlinarith [sq_nonneg v, (hb x).2]

/-- the average over `[x, x+h]` and its two derivatives -/
theorem steklov {U : ℝ → ℝ} {p : PTwo ℝ} (hU : IsLoose U p) {h : ℝ} (hh : 0 < h) :
    (∀ x, HasDerivAt (fun x => h⁻¹ * ∫ t in x..x + h, U t) (h⁻¹ * (U (x + h) - U x)) x) ∧
    (∀ x, HasDerivAt (fun x => h⁻¹ * (U (x + h) - U x)) (h⁻¹ * (deriv U (x + h) - deriv U x)) x) ∧
    (Continuous fun x => h⁻¹ * (deriv U (x + h) - deriv U x)) ∧ (∀ x, h⁻¹ * (deriv U (x + h) - deriv U x) ∈ Icc (1 / 2 : ℝ) 2) ∧
    ∀ x, |h⁻¹ * (U (x + h) - U x) - deriv U x| ≤ h := by
  have hc := hU.contDiff.continuous
  have hc' := hU.lipschitz.continuous
  have ii (a b : ℝ) : IntervalIntegrable U volume a b := hc.intervalIntegrable a b
  refine ⟨fun x => ?_, fun x => ?_, by fun_prop, fun x => ?_, fun x => ?_⟩
  · have k (x : ℝ) : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, U t) (U x) x := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
    have k2 := (((k (x + h)).comp_add_const x h).sub (k x)).const_mul h⁻¹
    refine k2.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _)]
  · exact (((hU.hasDerivAt (x + h)).comp_add_const x h).sub (hU.hasDerivAt x)).const_mul h⁻¹
  · have := hU.deriv_sub (by linarith : x ≤ x + h)
    rw [add_sub_cancel_left] at this
    rw [inv_mul_eq_div]
    exact ⟨by rw [le_div_iff₀ hh]; linarith [this.1], by rw [div_le_iff₀ hh]; exact this.2⟩
  · have := hU.taylor x h
    have e : h⁻¹ * (U (x + h) - U x) - deriv U x = h⁻¹ * (U (x + h) - U x - h * deriv U x) := by field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hh), inv_mul_le_iff₀ hh, abs_le]
    constructor <;> nlinarith [this.1, this.2]

/-- the centred and normalized averages: targets with `V'(x) = h⁻¹ (U(x+m+h) - U(x+m))` -/
theorem exists_average {U : ℝ → ℝ} {p : PTwo ℝ} (hU : IsLoose U p) {h : ℝ} (hh : 0 < h) :
    ∃ (V : ℝ → ℝ) (q : PTwo ℝ) (m : ℝ), IsRankTarget V q ∧ IsLoose V q ∧ ∀ x, deriv V x = h⁻¹ * (U (x + m + h) - U (x + m)) := by
  obtain ⟨s1, s2, s3, s4, -⟩ := steklov hU hh
  set W : ℝ → ℝ := fun x => h⁻¹ * ∫ t in x..x + h, U t with hW
  have law (m : ℝ) : ∃ q : PTwo ℝ, HasPotential q fun x => W (x + m) := by
    have d1 (x : ℝ) := (s1 (x + m)).comp_add_const x m
    have d2 (x : ℝ) := (s2 (x + m)).comp_add_const x m
    have e1 := funext fun x => (d1 x).deriv
    have e2 := funext fun x => (d2 x).deriv
    have c1 : ContDiff ℝ 1 fun x => h⁻¹ * (U (x + m + h) - U (x + m)) :=
      contDiff_one_iff_deriv.2 ⟨fun x => (d2 x).differentiableAt, by rw [e2]; exact s3.comp (continuous_id.add continuous_const)⟩
    have c2 : ContDiff ℝ 2 fun x => W (x + m) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
      exact ⟨fun x => (d1 x).differentiableAt, by simp, by rw [e1]; exact c1⟩
    have g : HessianGE (1 / 2) fun x => W (x + m) := fun x v => by
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two, iteratedDeriv_succ, iteratedDeriv_one, e1, e2, Real.norm_eq_abs, sq_abs]
      have := (s4 (x + m)).1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      nlinarith [sq_nonneg v]
    obtain ⟨-, k1, k2, -⟩ := target_moments (by norm_num) c2 g
    exact ⟨WassersteinSpace.mk ⟨_, k1⟩ k2, PTwo.meas_mk _ _⟩
  obtain ⟨q₀, hq₀⟩ := law 0
  simp only [add_zero] at hq₀
  set m := ∫ x, x ∂q₀.meas with hm
  obtain ⟨q, hq⟩ := law m
  have cen : ∫ x, x ∂q.meas = 0 := by
    have k0 := hq₀.setIntegral_density MeasurableSet.univ fun x => x - m
    have k1 := hq.setIntegral_density MeasurableSet.univ fun x => x
    simp only [setIntegral_univ] at k0 k1
    have z : ∫ y, Real.exp (-W (y + m)) = ∫ y, Real.exp (-W y) := integral_add_right_eq_self (fun y => Real.exp (-W y)) m
    have t : ∫ x, x * lineDensity (fun x => W (x + m)) x = ∫ x, (x - m) * lineDensity W x := by
      rw [← integral_add_right_eq_self (fun x => (x - m) * lineDensity W x) m]
      simp only [lineDensity, z, add_sub_cancel_right]
    rw [k1, t, ← k0, integral_sub (integrable_id_PTwo q₀) (integrable_const _), ← hm, integral_const, probReal_univ, one_smul, sub_self]
  have T := isRankTarget_of_deriv (fun x => (s1 (x + m)).comp_add_const x m) (fun x => (s2 (x + m)).comp_add_const x m) (s3.comp (continuous_id.add continuous_const))
    (fun x => s4 (x + m)) hq cen
  have L := (loose_of_target T).1
  set c := Real.log (∫ y, Real.exp (-W (y + m))) with hc
  have d1 (x : ℝ) := ((s1 (x + m)).comp_add_const x m).add_const c
  exact ⟨_, q, m, isRankTarget_of_deriv d1 (fun x => (s2 (x + m)).comp_add_const x m) (s3.comp (continuous_id.add continuous_const)) (fun x => s4 (x + m)) L.potential cen, L,
    fun x => (d1 x).deriv⟩

/-- convergence in the class together with the derivatives -/
structure Conv₁ (U : ℕ → ℝ → ℝ) (p : ℕ → PTwo ℝ) (U₀ : ℝ → ℝ) (p₀ : PTwo ℝ) : Prop where
  conv : Conv U p U₀ p₀
  deriv : TendstoLocallyUniformly (fun i => deriv (U i)) (deriv U₀) atTop

/-- **l. 13493**: every potential of the wider class is a limit of potentials of targets -/
theorem exists_approx {U : ℝ → ℝ} {p : PTwo ℝ} (hU : IsLoose U p) :
    ∃ (V : ℕ → ℝ → ℝ) (q : ℕ → PTwo ℝ), (∀ i, IsRankTarget (V i) (q i)) ∧ Conv₁ V q U p := by
  have h0 (i : ℕ) : (0 : ℝ) < 1 / ((i : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose V q m hV hL hd using fun i : ℕ => exists_average hU (h0 i)
  obtain ⟨φ, U₀, p₀, hφ, l0, -, c0, c1, -, c4⟩ := loose_compact (τ := 0) V q hL fun i => by
    rw [zero_pow two_ne_zero]; exact integral_nonneg fun _ => sq_nonneg _
  have hl' := hl.comp hφ.tendsto_atTop
  -- the derivatives and the shifts
  have near (i : ℕ) (x : ℝ) : |deriv (V i) x - deriv U (x + m i)| ≤ 1 / ((i : ℝ) + 1) := by
    rw [hd i x]; exact (steklov hU (h0 i)).2.2.2.2 (x + m i)
  have ld (x : ℝ) : Tendsto (fun i => deriv (V (φ i)) x) atTop (𝓝 (deriv U₀ x)) := (c1.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have ld' (x : ℝ) : Tendsto (fun i => deriv U (x + m (φ i))) atTop (𝓝 (deriv U₀ x)) := by
    have k : Tendsto (fun i => deriv (V (φ i)) x - deriv U (x + m (φ i))) atTop (𝓝 0) := squeeze_zero_norm (fun i => near (φ i) x) hl'
    simpa using (ld x).sub k
  obtain ⟨a, ha⟩ : ∃ a, deriv U a = deriv U₀ 0 := by
    have b1 := hU.deriv_sub (x := 0) (y := 2 * |deriv U₀ 0 - deriv U 0|) (by positivity)
    have b2 := hU.deriv_sub (x := -(2 * |deriv U₀ 0 - deriv U 0|)) (y := 0) (by linarith [abs_nonneg (deriv U₀ 0 - deriv U 0)])
    exact mem_range_of_exists_le_of_exists_ge hU.lipschitz.continuous
      ⟨-(2 * |deriv U₀ 0 - deriv U 0|), by linarith [b2.1, neg_abs_le (deriv U₀ 0 - deriv U 0)]⟩
      ⟨2 * |deriv U₀ 0 - deriv U 0|, by linarith [b1.1, le_abs_self (deriv U₀ 0 - deriv U 0)]⟩
  have inv (x y : ℝ) : |x - y| ≤ 2 * |deriv U x - deriv U y| := by
    rcases le_total x y with h | h
    · have := (hU.deriv_sub h).1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; linarith [neg_abs_le (deriv U x - deriv U y)]
    · have := (hU.deriv_sub h).1
      rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith [le_abs_self (deriv U x - deriv U y)]
  have lm : Tendsto (fun i => m (φ i)) atTop (𝓝 a) := by
    have k := ((ld' 0).sub_const (deriv U a)).abs.const_mul 2
    simp only [zero_add] at k
    rw [ha, sub_self, abs_zero, mul_zero] at k
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) k)
    rw [← ha]; exact inv _ _
  have e1 (x : ℝ) : deriv U₀ x = deriv U (x + a) :=
    tendsto_nhds_unique (ld' x) ((hU.lipschitz.continuous.tendsto _).comp (lm.const_add x))
  -- the constant and the shift vanish
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, U₀ x = U (x + a) + c := by
    refine ⟨U₀ 0 - U a, fun x => ?_⟩
    have k (x : ℝ) : HasDerivAt (fun x => U₀ x - U (x + a)) 0 x :=
      ((l0.hasDerivAt x).sub ((hU.hasDerivAt (x + a)).comp_add_const x a)).congr_deriv (by rw [e1, sub_self])
    have := is_const_of_deriv_eq_zero (fun x => (k x).differentiableAt) (fun x => (k x).deriv) x 0
    simp only [zero_add] at this; linarith
  have c00 : c = 0 := by
    have k := l0.mass
    have e (x : ℝ) : Real.exp (-U₀ x) = Real.exp (-U (x + a)) * Real.exp (-c) := by rw [hc, neg_add, Real.exp_add]
    simp only [e] at k
    rw [integral_mul_const, integral_add_right_eq_self (fun x => Real.exp (-U x)), hU.mass, one_mul, Real.exp_eq_one_iff] at k
    linarith
  subst c00
  simp only [add_zero] at hc
  have a0 : a = 0 := by
    have k0 := l0.setIntegral (fun x => x) MeasurableSet.univ
    have k1 := hU.setIntegral (fun x => x - a) MeasurableSet.univ
    simp only [setIntegral_univ, hc] at k0 k1
    have t : ∫ x, Real.exp (-U (x + a)) * x = ∫ x, Real.exp (-U x) * (x - a) := by
      rw [← integral_add_right_eq_self (fun x => Real.exp (-U x) * (x - a)) a]; simp only [add_sub_cancel_right]
    rw [l0.centered, t, ← k1, integral_sub (integrable_id_PTwo p) (integrable_const _), hU.centered, integral_const, probReal_univ, one_smul] at k0
    linarith
  subst a0
  simp only [add_zero] at hc
  obtain rfl : U₀ = U := funext hc
  obtain rfl : p₀ = p := PTwo.ext_meas (l0.potential.trans hU.potential.symm)
  exact ⟨fun i => V (φ i), fun i => q (φ i), fun i => hV (φ i), ⟨fun i => hL (φ i), hU, c0, c4⟩, c1⟩

end SGF.LimitText
