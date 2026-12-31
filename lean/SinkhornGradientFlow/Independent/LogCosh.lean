module
public import Mathlib

/-!
# Taylor series of `log cosh` has finite radius (used in Remark `sc:nonanalytic`, line 8232)
-/

@[expose] public section
open Filter Topology Set Real Polynomial
open scoped ContDiff Nat NNReal
noncomputable section
namespace SGF.LCosh

def L (x : ℝ) : ℝ := Real.log (Real.cosh x)

/-- `tanh`-polynomials: `L^{(n+1)} = P n (tanh)` -/
def P : ℕ → ℝ[X]
  | 0 => X
  | n + 1 => (P n).derivative * (1 - X ^ 2)

/-- the derivatives of `log cosh` -/
def Ld : ℕ → ℝ → ℝ
  | 0 => L
  | n + 1 => fun x => (P n).eval (Real.tanh x)

lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine h.congr_deriv ?_
  simp only
  field_simp

lemma hasDerivAt_Ld (n : ℕ) (x : ℝ) : HasDerivAt (Ld n) (Ld (n + 1) x) x := by
  cases n with
  | zero =>
    have h := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
    refine h.congr_deriv ?_
    simp [Ld, P, Real.tanh_eq_sinh_div_cosh]
  | succ n =>
    have h := ((P n).hasDerivAt (Real.tanh x)).comp x (hasDerivAt_tanh' x)
    refine h.congr_deriv ?_
    simp [Ld, P]

lemma iteratedDeriv_L (n : ℕ) : iteratedDeriv n L = Ld n := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (hasDerivAt_Ld n x).deriv

lemma continuous_Ld (n : ℕ) : Continuous (Ld n) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Ld n x).continuousAt

lemma abs_Ld_succ_le (n : ℕ) : ∃ C, ∀ x, |Ld (n + 1) x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (P n).continuous.continuousOn
  refine ⟨C, fun x => ?_⟩
  have h := (Real.abs_tanh_lt_one x).le
  exact hC _ (abs_le.1 h)

lemma abs_L_le (x : ℝ) : |L x| ≤ |x| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := L) (f' := Ld 1)
    (C := 1) (x := 0) (y := x) (fun y _ => (hasDerivAt_Ld 0 y).hasDerivWithinAt)
    (fun y _ => by simpa [Ld, P] using (Real.abs_tanh_lt_one y).le) (mem_univ _) (mem_univ _)
  simpa [L] using h

lemma analyticAt_L : AnalyticAt ℝ L 0 := by
  have h1 : AnalyticAt ℝ Real.log (Real.cosh 0) := analyticAt_log (by simp)
  exact h1.comp Real.analyticAt_cosh

/-- an analytic function has a summable Taylor series near the point, with sum `f` -/
lemma taylor_of_analyticAt {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    (∃ r > 0, Summable fun n : ℕ => |iteratedDeriv n f 0 / n !| * r ^ n) ∧
      ∀ᶠ y in 𝓝 (0 : ℝ), HasSum (fun n => iteratedDeriv n f 0 / n ! * y ^ n) (f y) := by
  obtain ⟨p, r, hp⟩ := h
  have coeff : ∀ n, p.coeff n = iteratedDeriv n f 0 / n ! := by
    intro n
    have h := hp.factorial_smul (1 : ℝ) n
    rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at h
    rw [eq_div_iff (Nat.cast_ne_zero.2 n.factorial_ne_zero), mul_comm]
    exact h
  constructor
  · obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hp.r_pos.trans_le hp.r_le)
    refine ⟨s, by exact_mod_cast hs0, ?_⟩
    refine (p.summable_norm_mul_pow hs).congr fun n => ?_
    rw [p.norm_apply_eq_norm_coef, coeff, Real.norm_eq_abs]
  · filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hp.r_pos] with y hy
    have h := hp.hasSum hy
    rw [zero_add] at h
    refine h.congr_fun fun n => ?_
    rw [p.apply_eq_pow_smul_coeff, coeff, smul_eq_mul, mul_comm]

/-- the Taylor series of `log cosh` at `0` has finite radius: the nearest poles of `tanh` are `±iπ/2` -/
lemma exists_not_summable : ∃ R > 0, ¬Summable fun n : ℕ => |Ld n 0 / n !| * R ^ n := by
  by_contra hcon
  push Not at hcon
  set a : ℕ → ℂ := fun n => ((Ld n 0 / n ! : ℝ) : ℂ) with ha
  set p := FormalMultilinearSeries.ofScalars ℂ a with hp
  have rad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    have h : Summable fun n : ℕ => |Ld n 0 / n !| * (r : ℝ) ^ n := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (hcon (r + 1) (by positivity))
      gcongr
      linarith
    refine h.congr fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, ha]
    simp only [Complex.norm_real, Real.norm_eq_abs]
  have hb := p.hasFPowerSeriesOnBall (by rw [rad]; exact ENNReal.zero_lt_top)
  have an : AnalyticOnNhd ℂ p.sum univ := fun z _ =>
    hb.analyticAt_of_mem (by rw [rad]; simp)
  have hL := (taylor_of_analyticAt analyticAt_L).2
  have real : ∀ᶠ y : ℝ in 𝓝 0, Complex.exp (p.sum (y : ℂ)) = Complex.cosh (y : ℂ) := by
    filter_upwards [hL] with y hy
    have e : p.sum (y : ℂ) = (L y : ℂ) := by
      refine (Complex.hasSum_ofReal.2 hy).tsum_eq ▸ tsum_congr fun n => ?_
      rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, ha, iteratedDeriv_L, smul_eq_mul]
      push_cast
      rfl
    rw [e, ← Complex.ofReal_exp, L, Real.exp_log (Real.cosh_pos y), Complex.ofReal_cosh]
  have t : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Complex.ofReal_ne_zero.2 hy
  have freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Complex.exp (p.sum z) = Complex.cosh z :=
    t.frequently (real.filter_mono nhdsWithin_le_nhds).frequently
  have an1 : AnalyticOnNhd ℂ (fun z => Complex.exp (p.sum z)) univ := fun z _ =>
    (an z (mem_univ _)).cexp
  have an2 : AnalyticOnNhd ℂ Complex.cosh univ := fun z _ =>
    Complex.differentiable_cosh.analyticAt z
  have eq := an1.eqOn_of_preconnected_of_frequently_eq an2 isPreconnected_univ (mem_univ 0) freq
  have h := eq (mem_univ ((π / 2 : ℝ) * Complex.I))
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero] at h
  exact Complex.exp_ne_zero _ h

lemma Ld_odd {n : ℕ} (hn : Odd n) : Ld n 0 = 0 := by
  have h := iteratedDeriv_comp_neg n L 0
  have e : (fun x => L (-x)) = L := funext fun x => by simp [L]
  rw [e, neg_zero, hn.neg_one_pow, neg_one_smul, iteratedDeriv_L] at h
  linarith

end SGF.LCosh
