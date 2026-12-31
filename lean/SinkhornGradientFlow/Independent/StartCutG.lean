module

public import SinkhornGradientFlow.Independent.StartHerm
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Polynomial

/-! # The bounded analytic input `m̃_T` (lines 17230 to 17256)

The cutoff is the Gaussian mollification of an indicator: it is entire, and the sum needs no further smoothing. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

local notation "p01" => gaussianPDFReal 0 1

lemma pdf01_eq (x : ℝ) : p01 x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]

lemma continuous_pdf01 : Continuous p01 := by
  rw [show p01 = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) from funext pdf01_eq]
  fun_prop

lemma pdf01_le (x : ℝ) : p01 x ≤ Real.exp (-x ^ 2 / 2) := by
  rw [pdf01_eq]
  refine mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_))
  have := Real.pi_gt_three
  linarith

lemma pdf01_neg (x : ℝ) : p01 (-x) = p01 x := by rw [pdf01_eq, pdf01_eq, neg_sq]

lemma hasDerivAt_pdf01 (x : ℝ) : HasDerivAt p01 (-(x * p01 x)) x := by
  rw [show p01 = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) from funext pdf01_eq]
  refine ((((hasDerivAt_pow 2 x).neg).div_const 2).exp.const_mul (√(2 * Real.pi))⁻¹).congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.neg_apply]
  ring

/-- the primitive of the density -/
def prim (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, p01 z

lemma hasDerivAt_prim (x : ℝ) : HasDerivAt prim (p01 x) x :=
  (continuous_pdf01.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma analyticAt_prim (x : ℝ) : AnalyticAt ℝ prim x := by
  set f : ℂ → ℂ := fun z => ((√(2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-z ^ 2 / 2) with hf
  have df : Differentiable ℂ f := by
    rw [hf]
    fun_prop
  obtain ⟨G, hG⟩ := df.isExactOn_univ
  have dG : Differentiable ℂ G := fun z => (hG z (mem_univ z)).differentiableAt
  have d : ∀ y : ℝ, HasDerivAt (fun s : ℝ => (G s).re) (p01 y) y := fun y => by
    have h := (hG (y : ℂ) (mem_univ _)).comp_ofReal
    have r := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h)
    have e : Complex.reCLM (f y) = p01 y := by
      have c : f y = ((p01 y : ℝ) : ℂ) := by
        rw [hf, pdf01_eq]
        dsimp only
        push_cast
        rfl
      rw [c]
      exact Complex.ofReal_re _
    rw [e] at r
    exact r
  have eq : prim = fun s : ℝ => (G s).re - (G 0).re := by
    funext s
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun y _ => d y)
      (continuous_pdf01.intervalIntegrable _ _)
    rw [prim, h, Complex.ofReal_zero]
  have aG : AnalyticAt ℝ G (x : ℂ) := (dG.analyticAt (x : ℂ)).restrictScalars
  have a : AnalyticAt ℝ (fun s : ℝ => (G s).re) x :=
    (Complex.reCLM.analyticAt _).comp (aG.comp (Complex.ofRealCLM.analyticAt x))
  rw [eq]
  exact a.sub analyticAt_const

/-- the Gaussian mollification of the indicator of `[-R, R]` -/
def cutG (R u : ℝ) : ℝ := prim (R - u) + prim (R + u)

lemma cutG_neg (R u : ℝ) : cutG R (-u) = cutG R u := by
  unfold cutG
  rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

lemma prim_neg (x : ℝ) : prim (-x) = -prim x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) p01
  rw [neg_zero] at h
  have e : (fun z => p01 (-z)) = p01 := funext pdf01_neg
  rw [e] at h
  unfold prim
  rw [intervalIntegral.integral_symm, ← h]

lemma cutG_eq_measure {R u : ℝ} (R0 : 0 ≤ R) : cutG R u = (gaussianReal 0 1).real (Icc (-R - u) (R - u)) := by
  have le : -R - u ≤ R - u := by linarith
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun _ _ => gaussianPDFReal_nonneg _ _ _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le le]
  have h := intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := R - u) (c := -R - u)
    (continuous_pdf01.intervalIntegrable (μ := volume) _ _) (continuous_pdf01.intervalIntegrable _ _)
  unfold cutG
  rw [← h]
  have e : -R - u = -(R + u) := by ring
  change _ = prim (R - u) - prim (-R - u)
  rw [e, prim_neg, sub_neg_eq_add]

lemma cutG_nonneg {R u : ℝ} (R0 : 0 ≤ R) : 0 ≤ cutG R u := by
  rw [cutG_eq_measure R0]
  exact measureReal_nonneg

lemma cutG_le_one {R u : ℝ} (R0 : 0 ≤ R) : cutG R u ≤ 1 := by
  rw [cutG_eq_measure R0]
  exact measureReal_le_one

/-- the Gaussian tail -/
lemma gauss_tail {t : ℝ} (t0 : 0 ≤ t) : (gaussianReal 0 1).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) := by
  have i : Integrable (fun x => Real.exp (t * id x)) (gaussianReal 0 1) := integrable_exp_mul_gaussianReal t
  refine (measure_ge_le_exp_mul_mgf t t0 i).trans (le_of_eq ?_)
  rw [mgf_id_gaussianReal]
  dsimp only
  rw [NNReal.coe_one, ← Real.exp_add]
  congr 1
  ring

lemma gauss_tail_neg {t : ℝ} (t0 : 0 ≤ t) : (gaussianReal 0 1).real {x | x ≤ -t} ≤ Real.exp (-t ^ 2 / 2) := by
  have h := measurePreserving_neg_gauss.measureReal_preimage (s := {x | t ≤ x})
    (measurableSet_le measurable_const measurable_id).nullMeasurableSet
  have e : (fun u : ℝ => -u) ⁻¹' {x | t ≤ x} = {x | x ≤ -t} := by
    ext x
    exact le_neg
  rw [e] at h
  rw [h]
  exact gauss_tail t0

/-- far outside `[-R, R]` the cutoff is small -/
lemma cutG_tail {R u : ℝ} (R0 : 0 ≤ R) : cutG R u ≤ Real.exp (-(max 0 (|u| - R)) ^ 2 / 2) := by
  rcases le_or_gt |u| R with h | h
  · rw [max_eq_left (by linarith)]
    simpa using cutG_le_one (u := u) R0
  have key : ∀ v : ℝ, R < v → cutG R v ≤ Real.exp (-(v - R) ^ 2 / 2) := fun v hv => by
    rw [cutG_eq_measure R0]
    refine (measureReal_mono (μ := gaussianReal 0 1) (s₂ := {x | x ≤ -(v - R)}) fun x hx => ?_).trans (gauss_tail_neg (by linarith))
    have := hx.2
    change x ≤ -(v - R)
    linarith
  rw [max_eq_right (by linarith)]
  rcases le_or_gt 0 u with s | s
  · rw [abs_of_nonneg s] at h ⊢
    exact key u h
  · rw [abs_of_neg s] at h ⊢
    rw [← cutG_neg]
    exact key (-u) h

/-- well inside `[-R, R]` the cutoff is close to one -/
lemma one_sub_cutG_le {R u : ℝ} (R0 : 0 ≤ R) (h : |u| ≤ R / 2) : 1 - cutG R u ≤ 2 * Real.exp (-R ^ 2 / 8) := by
  have u1 := (abs_le.1 h).1
  have u2 := (abs_le.1 h).2
  have R2 : 0 ≤ R / 2 := by linarith
  have c : (Icc (-R - u) (R - u))ᶜ ⊆ {x | x ≤ -(R / 2)} ∪ {x | R / 2 ≤ x} := by
    intro x hx
    rcases lt_or_ge x (-R - u) with a | a
    · exact Or.inl (show x ≤ -(R / 2) by linarith)
    · have b : ¬ x ≤ R - u := fun b => hx ⟨a, b⟩
      exact Or.inr (show R / 2 ≤ x by linarith [not_le.1 b])
  rw [cutG_eq_measure R0, ← probReal_compl_eq_one_sub measurableSet_Icc]
  refine (measureReal_mono c).trans ((measureReal_union_le _ _).trans ?_)
  have e : -(R / 2) ^ 2 / 2 = -R ^ 2 / 8 := by ring
  have a := gauss_tail_neg R2
  have b := gauss_tail R2
  rw [e] at a b
  linarith

/-- the derivatives of the cutoff -/
def cutG₁ (R u : ℝ) : ℝ := p01 (R + u) - p01 (R - u)

def cutG₂ (R u : ℝ) : ℝ := -((R + u) * p01 (R + u)) - (R - u) * p01 (R - u)

lemma hasDerivAt_cutG (R u : ℝ) : HasDerivAt (cutG R) (cutG₁ R u) u := by
  have a := (hasDerivAt_prim (R - u)).comp u ((hasDerivAt_id u).const_sub R)
  have b := (hasDerivAt_prim (R + u)).comp u ((hasDerivAt_id u).const_add R)
  refine (a.add b).congr_deriv ?_
  unfold cutG₁
  ring

lemma hasDerivAt_cutG₁ (R u : ℝ) : HasDerivAt (cutG₁ R) (cutG₂ R u) u := by
  have a := (hasDerivAt_pdf01 (R + u)).comp u ((hasDerivAt_id u).const_add R)
  have b := (hasDerivAt_pdf01 (R - u)).comp u ((hasDerivAt_id u).const_sub R)
  refine (a.sub b).congr_deriv ?_
  unfold cutG₂
  ring

lemma analyticAt_cutG (R u : ℝ) : AnalyticAt ℝ (cutG R) u := by
  have a : AnalyticAt ℝ (fun v => prim (R - v)) u :=
    (analyticAt_prim (R - u)).comp (f := fun v => R - v) (analyticAt_const.sub analyticAt_id)
  have b : AnalyticAt ℝ (fun v => prim (R + v)) u :=
    (analyticAt_prim (R + u)).comp (f := fun v => R + v) (analyticAt_const.add analyticAt_id)
  exact a.add b

/-- the cutoff and its two derivatives are at most `2(1+t) e^{-t²/2}`, `t` the distance to `[-R, R]` -/
lemma cutG_bounds {R u : ℝ} (R0 : 0 ≤ R) :
    let t := max 0 (|u| - R)
    |cutG R u| ≤ 2 * (1 + t) * Real.exp (-t ^ 2 / 2) ∧ |cutG₁ R u| ≤ 2 * (1 + t) * Real.exp (-t ^ 2 / 2) ∧
      |cutG₂ R u| ≤ 2 * (1 + t) * Real.exp (-t ^ 2 / 2) := by
  intro t
  have t0 : 0 ≤ t := le_max_left _ _
  have E0 : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
  have far : ∀ x : ℝ, t ≤ |x| → p01 x ≤ Real.exp (-t ^ 2 / 2) ∧ |x * p01 x| ≤ (1 + t) * Real.exp (-t ^ 2 / 2) := by
    intro x hx
    have sq : t ^ 2 ≤ x ^ 2 := by
      have := pow_le_pow_left₀ t0 hx 2
      rwa [sq_abs] at this
    refine ⟨(pdf01_le x).trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    refine (mul_le_mul_of_nonneg_left (pdf01_le x) (abs_nonneg x)).trans ?_
    have sx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [sx]
    set y := |x| with hy
    -- `y e^{-y²/2} ≤ (1+t) e^{-t²/2}` for `t ≤ y`
    have e : y ≤ (1 + t) * Real.exp ((y ^ 2 - t ^ 2) / 2) := by
      have a := Real.add_one_le_exp ((y ^ 2 - t ^ 2) / 2)
      have b := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1 + t)
      refine le_trans ?_ b
      nlinarith [mul_nonneg t0 (sq_nonneg (y - t)), sq_nonneg (y - t - 1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 hx)]
    have m := mul_le_mul_of_nonneg_right e (Real.exp_pos (-y ^ 2 / 2)).le
    refine m.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have tu : t ≤ |R + u| ∧ t ≤ |R - u| := by
    have a : |u| - R ≤ |R + u| := by
      have := abs_sub_abs_le_abs_add u R
      rwa [abs_of_nonneg R0, add_comm u R] at this
    have b : |u| - R ≤ |R - u| := by
      have := abs_sub_abs_le_abs_sub u R
      rwa [abs_of_nonneg R0, abs_sub_comm u R] at this
    exact ⟨max_le (abs_nonneg _) a, max_le (abs_nonneg _) b⟩
  have P := far _ tu.1
  have M := far _ tu.2
  have big : Real.exp (-t ^ 2 / 2) ≤ (1 + t) * Real.exp (-t ^ 2 / 2) := le_mul_of_one_le_left E0.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (cutG_nonneg R0)]
    have a := cutG_tail (u := u) R0
    linarith
  · unfold cutG₁
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    linarith [P.1, M.1]
  · unfold cutG₂
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith [P.2, M.2]

end SGF.StartText
