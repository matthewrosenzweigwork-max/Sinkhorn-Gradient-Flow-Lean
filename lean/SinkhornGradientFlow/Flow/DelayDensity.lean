module
public import SinkhornGradientFlow.Defs.Shared
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The scalar factors of the delay example: derivatives and curvature

Support for Proposition 2.4 (manuscript lines 4757–4815). The density with respect to `N(0,1)` is
`w = 1 + a (cos (ν x) - e^{-ν²/2}) + c (cos x - e^{-1/2})`; the last term corrects the variance. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF

/-- the density with respect to the standard Gaussian law -/
def delayDensity (a c n x : ℝ) : ℝ :=
  1 + a * (Real.cos (n * x) - Real.exp (-(n ^ 2 / 2))) + c * (Real.cos x - Real.exp (-(1 / 2)))

/-- the potential of the law with this density -/
def delayPot (a c n x : ℝ) : ℝ := x ^ 2 / 2 + Real.log (√(2 * Real.pi)) - Real.log (delayDensity a c n x)

variable {a c n A : ℝ}

theorem continuous_delayDensity : Continuous (delayDensity a c n) := by unfold delayDensity; fun_prop

theorem abs_cos_sub_exp_le (x s : ℝ) (hs : 0 ≤ s) : |Real.cos x - Real.exp (-s)| ≤ 2 := by
  have h1 := abs_le.1 (Real.abs_cos_le_one x)
  have h2 := Real.exp_pos (-s)
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_delayDensity_sub_one_le (x : ℝ) : |delayDensity a c n x - 1| ≤ 2 * |a| + 2 * |c| := by
  have h1 := abs_cos_sub_exp_le (n * x) (n ^ 2 / 2) (by positivity)
  have h2 := abs_cos_sub_exp_le x (1 / 2) (by positivity)
  have e : delayDensity a c n x - 1 = a * (Real.cos (n * x) - Real.exp (-(n ^ 2 / 2))) +
    c * (Real.cos x - Real.exp (-(1 / 2))) := by unfold delayDensity; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg c]

theorem delayDensity_mem (h : 2 * |a| + 2 * |c| ≤ 1 / 5) (x : ℝ) :
    4 / 5 ≤ delayDensity a c n x ∧ delayDensity a c n x ≤ 6 / 5 := by
  have := abs_le.1 ((abs_delayDensity_sub_one_le (n := n) x).trans h)
  constructor <;> linarith

theorem delayDensity_neg (x : ℝ) : delayDensity a c n (-x) = delayDensity a c n x := by
  simp [delayDensity]

theorem delayPot_neg (x : ℝ) : delayPot a c n (-x) = delayPot a c n x := by
  simp [delayPot, delayDensity_neg]

theorem analyticOnNhd_delayPot (h : 2 * |a| + 2 * |c| ≤ 1 / 5) : AnalyticOnNhd ℝ (delayPot a c n) univ := by
  intro x _
  have h1 : AnalyticAt ℝ (delayDensity a c n) x := by
    have h2 : AnalyticAt ℝ (fun x : ℝ => Real.cos (n * x)) x :=
      Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
    exact (analyticAt_const.add (analyticAt_const.mul (h2.sub analyticAt_const))).add
      (analyticAt_const.mul (Real.analyticAt_cos.sub analyticAt_const))
  exact (((analyticAt_id.pow 2).div_const).add analyticAt_const).sub
    (h1.log (by linarith [(delayDensity_mem h (n := n) x).1]))

theorem hasDerivAt_delayDensity (x : ℝ) :
    HasDerivAt (delayDensity a c n) (-(a * n * Real.sin (n * x)) - c * Real.sin x) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.cos (n * x)) (-Real.sin (n * x) * (n * 1)) x :=
    ((hasDerivAt_id x).const_mul n).cos
  have h := (((h1.sub_const (Real.exp (-(n ^ 2 / 2)))).const_mul a).const_add 1).add
    (((Real.hasDerivAt_cos x).sub_const (Real.exp (-(1 / 2)))).const_mul c)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_delayDensity' (x : ℝ) : HasDerivAt (fun x => -(a * n * Real.sin (n * x)) - c * Real.sin x)
    (-(a * n ^ 2 * Real.cos (n * x)) - c * Real.cos x) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sin (n * x)) (Real.cos (n * x) * (n * 1)) x :=
    ((hasDerivAt_id x).const_mul n).sin
  exact ((h1.const_mul (a * n)).neg.sub ((Real.hasDerivAt_sin x).const_mul c)).congr_deriv (by ring)

theorem iteratedDeriv_two_delayPot (h : 2 * |a| + 2 * |c| ≤ 1 / 5) (x : ℝ) :
    iteratedDeriv 2 (delayPot a c n) x = 1 - ((-(a * n ^ 2 * Real.cos (n * x)) - c * Real.cos x) * delayDensity a c n x -
      (-(a * n * Real.sin (n * x)) - c * Real.sin x) * (-(a * n * Real.sin (n * x)) - c * Real.sin x)) /
        delayDensity a c n x ^ 2 := by
  have h0 (x : ℝ) : delayDensity a c n x ≠ 0 := by linarith [(delayDensity_mem h (n := n) x).1]
  have h1 (x : ℝ) : HasDerivAt (delayPot a c n)
      (x - (-(a * n * Real.sin (n * x)) - c * Real.sin x) / delayDensity a c n x) x := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_id x).pow 2).div_const 2
    exact (h2.add_const _).sub ((hasDerivAt_delayDensity x).log (h0 x))
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun x => (h1 x).deriv]
  exact ((hasDerivAt_id x).sub ((hasDerivAt_delayDensity' x).div (hasDerivAt_delayDensity x) (h0 x))).deriv

/-- **the curvature of the factors** -/
theorem abs_iteratedDeriv_two_delayPot_le {A : ℝ} (hA : A ≤ 1 / 20) (ha : |a| ≤ A) (hc : |c| ≤ A)
    (ha1 : |a * n| ≤ A) (ha2 : |a * n ^ 2| ≤ A) (x : ℝ) : |iteratedDeriv 2 (delayPot a c n) x - 1| ≤ 4 * A := by
  have h : 2 * |a| + 2 * |c| ≤ 1 / 5 := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg a).trans ha
  obtain ⟨hw1, hw2⟩ := delayDensity_mem h (n := n) x
  rw [iteratedDeriv_two_delayPot h]
  set w := delayDensity a c n x
  have k1 : |-(a * n * Real.sin (n * x)) - c * Real.sin x| ≤ 2 * A := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul c]
    have := mul_le_mul ha1 (Real.abs_sin_le_one (n * x)) (abs_nonneg _) hA0
    have := mul_le_mul hc (Real.abs_sin_le_one x) (abs_nonneg _) hA0
    linarith
  have k2 : |-(a * n ^ 2 * Real.cos (n * x)) - c * Real.cos x| ≤ 2 * A := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul c]
    have := mul_le_mul ha2 (Real.abs_cos_le_one (n * x)) (abs_nonneg _) hA0
    have := mul_le_mul hc (Real.abs_cos_le_one x) (abs_nonneg _) hA0
    linarith
  set u1 := -(a * n * Real.sin (n * x)) - c * Real.sin x
  set u2 := -(a * n ^ 2 * Real.cos (n * x)) - c * Real.cos x
  have hw0 : 0 < w := by linarith
  have e : 1 - (u2 * w - u1 * u1) / w ^ 2 - 1 = -((u2 * w - u1 * u1) / w ^ 2) := by ring
  rw [e, abs_neg, abs_div, abs_of_pos (pow_pos hw0 2), div_le_iff₀ (pow_pos hw0 2)]
  have k3 : |u2 * w - u1 * u1| ≤ 2 * A * w + 2 * A * (2 * A) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hw0]
    gcongr
  have k4 : 2 * w + 4 * A ≤ 4 * w ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left k4 hA0]

end SGF
