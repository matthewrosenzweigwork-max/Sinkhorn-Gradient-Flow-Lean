module

public import SinkhornGradientFlow.Independent.TargetProps
public import SinkhornGradientFlow.Independent.StartTextDefs
public import SinkhornGradientFlow.Flow.MeanDivergence
public import SinkhornGradientFlow.Plans.BasePoint
public import SinkhornGradientFlow.Empirical.ConditionalCovariance

/-! # The field near the origin for a source in a small ball (lines 17400 to 17433) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- uniform exponential moments of the tilts of a law with a Gaussian moment -/
lemma tilt_moment {μ : Measure V} [IsProbabilityMeasure μ] {a M : ℝ} (ha : 0 < a)
    (hi : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) μ) (hM : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂μ ≤ M) {s : V}
    (hs : ‖s‖ ≤ 2) :
    Integrable (fun y => Real.exp (6 * ‖y‖)) (μ.tilted fun y => ⟪s, y⟫) ∧
      ∫ y, Real.exp (6 * ‖y‖) ∂(μ.tilted fun y => ⟪s, y⟫) ≤
        Real.exp (16 / a) * M * Real.exp (2 * (1 / (4 * a) + M)) := by
  have dom : ∀ c : ℝ, 0 ≤ c → ∀ y : V, Real.exp (c * ‖y‖) ≤ Real.exp (c ^ 2 / (4 * a)) * Real.exp (a * ‖y‖ ^ 2) :=
    fun c _ y => by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h : c ^ 2 / (4 * a) + a * ‖y‖ ^ 2 - c * ‖y‖ = (c - 2 * a * ‖y‖) ^ 2 / (4 * a) := by
        field_simp
        ring
      have : 0 ≤ (c - 2 * a * ‖y‖) ^ 2 / (4 * a) := by positivity
      linarith
  have ie : ∀ c : ℝ, 0 ≤ c → Integrable (fun y : V => Real.exp (c * ‖y‖)) μ := fun c c0 =>
    (hi.const_mul (Real.exp (c ^ 2 / (4 * a)))).mono' (by fun_prop) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact dom c c0 y)
  have inner_le : ∀ y : V, |⟪s, y⟫| ≤ 2 * ‖y‖ := fun y =>
    (abs_real_inner_le_norm s y).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg y))
  have is : Integrable (fun y => Real.exp ⟪s, y⟫) μ := (ie 2 (by norm_num)).mono' (by fun_prop)
    (.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (inner_le y)))
  have i1 : Integrable (fun y : V => ‖y‖) μ := (ie 1 zero_le_one).mono' (by fun_prop) (.of_forall fun y => by
    rw [norm_norm, one_mul]
    linarith [Real.add_one_le_exp ‖y‖])
  have m1 : ∫ y, ‖y‖ ∂μ ≤ 1 / (4 * a) + M := by
    have le : ∫ y, ‖y‖ ∂μ ≤ ∫ y, (1 / (4 * a) + Real.exp (a * ‖y‖ ^ 2)) ∂μ := by
      refine integral_mono i1 ((integrable_const _).add hi) fun y => ?_
      have h : 1 / (4 * a) + a * ‖y‖ ^ 2 - ‖y‖ = (1 - 2 * a * ‖y‖) ^ 2 / (4 * a) := by
        field_simp
        ring
      have : 0 ≤ (1 - 2 * a * ‖y‖) ^ 2 / (4 * a) := by positivity
      have := Real.add_one_le_exp (a * ‖y‖ ^ 2)
      change ‖y‖ ≤ 1 / (4 * a) + Real.exp (a * ‖y‖ ^ 2)
      linarith
    rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul] at le
    linarith
  have iin : Integrable (fun y : V => ⟪s, y⟫) μ := (i1.const_mul 2).mono' (by fun_prop) (.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact inner_le y)
  have den : Real.exp (-(2 * (1 / (4 * a) + M))) ≤ ∫ y, Real.exp ⟪s, y⟫ ∂μ := by
    set m := ∫ y, ⟪s, y⟫ ∂μ with hm
    have j : Real.exp m ≤ ∫ y, Real.exp ⟪s, y⟫ ∂μ := by
      have l : ∫ y, Real.exp m * (⟪s, y⟫ - m + 1) ∂μ ≤ ∫ y, Real.exp ⟪s, y⟫ ∂μ := by
        refine integral_mono (((iin.sub (integrable_const m)).add (integrable_const 1)).const_mul _) is fun y => ?_
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (⟪s, y⟫ - m)) (Real.exp_pos m).le
        rwa [← Real.exp_add, add_sub_cancel] at h
      have p : Integrable (fun y => ⟪s, y⟫ - m) μ := iin.sub (integrable_const m)
      rw [integral_const_mul, integral_add p (integrable_const 1), integral_sub iin (integrable_const m),
        integral_const, integral_const, probReal_univ, one_smul, one_smul, ← hm, sub_self, zero_add, mul_one] at l
      exact l
    refine (Real.exp_le_exp.2 ?_).trans j
    have b : |m| ≤ 2 * ∫ y, ‖y‖ ∂μ := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (i1.const_mul 2) (.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact inner_le y)
    linarith [neg_abs_le m]
  have num : ∀ y : V, Real.exp ⟪s, y⟫ * Real.exp (6 * ‖y‖) ≤ Real.exp (16 / a) * Real.exp (a * ‖y‖ ^ 2) := fun y => by
    have h1 : Real.exp ⟪s, y⟫ * Real.exp (6 * ‖y‖) ≤ Real.exp (8 * ‖y‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [(le_abs_self _).trans (inner_le y)]
    refine h1.trans ((dom 8 (by norm_num) y).trans (le_of_eq ?_))
    congr 2
    ring
  have inum : Integrable (fun y => Real.exp ⟪s, y⟫ * Real.exp (6 * ‖y‖)) μ :=
    (hi.const_mul (Real.exp (16 / a))).mono' (by fun_prop) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact num y)
  have vnum : ∫ y, Real.exp ⟪s, y⟫ * Real.exp (6 * ‖y‖) ∂μ ≤ Real.exp (16 / a) * M := by
    have h := integral_mono inum (hi.const_mul (Real.exp (16 / a))) num
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le)
  have Z0 : 0 < ∫ y, Real.exp ⟪s, y⟫ ∂μ := (Real.exp_pos _).trans_le den
  refine ⟨(integrable_tilted_iff is _).2 (inum.congr (.of_forall fun y => by simp only [smul_eq_mul])), ?_⟩
  have e : ∫ y, Real.exp (6 * ‖y‖) ∂(μ.tilted fun y => ⟪s, y⟫)
      = (∫ y, Real.exp ⟪s, y⟫ * Real.exp (6 * ‖y‖) ∂μ) / ∫ y, Real.exp ⟪s, y⟫ ∂μ := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (.of_forall fun y => by
      simp only [smul_eq_mul]
      ring)
  rw [e, div_le_iff₀ Z0]
  have M0 : 0 ≤ Real.exp (16 / a) * M :=
    (integral_nonneg fun y => by positivity).trans vnum
  refine vnum.trans ?_
  have h := mul_le_mul_of_nonneg_left den (mul_nonneg M0 (Real.exp_pos (2 * (1 / (4 * a) + M))).le)
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h

/-- the change of an expectation under a small tilt -/
lemma tilt_difference {μ : Measure V} [IsProbabilityMeasure μ] {K c δ : ℝ} (hi : Integrable (fun y => Real.exp (6 * ‖y‖)) μ)
    (hK : ∫ y, Real.exp (6 * ‖y‖) ∂μ ≤ K) {s : V} (hs : ‖s‖ ≤ δ) (hδ : δ ≤ 2) {g : V → ℝ} (mg : Continuous g)
    (hc : 0 ≤ c) (hg : ∀ y, |g y| ≤ c * Real.exp (2 * ‖y‖)) :
    |∫ y, g y ∂(μ.tilted fun y => ⟪s, y⟫) - ∫ y, g y ∂μ| ≤ c * ((K + K ^ 2) * Real.exp (2 * K)) * δ := by
  have δ0 : 0 ≤ δ := (norm_nonneg s).trans hs
  have ex : ∀ (k : ℝ), k ≤ 6 → ∀ y : V, Real.exp (k * ‖y‖) ≤ Real.exp (6 * ‖y‖) := fun k hk y =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk (norm_nonneg y))
  have K0 : 0 ≤ K := (integral_nonneg fun y => (Real.exp_pos _).le).trans hK
  have inner_le : ∀ y : V, |⟪s, y⟫| ≤ δ * ‖y‖ := fun y =>
    (abs_real_inner_le_norm s y).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg y))
  have inner_le2 : ∀ y : V, |⟪s, y⟫| ≤ 2 * ‖y‖ := fun y =>
    (inner_le y).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg y))
  have fdiff : ∀ y : V, |Real.exp ⟪s, y⟫ - 1| ≤ δ * Real.exp (3 * ‖y‖) := fun y => by
    have h1 : |Real.exp ⟪s, y⟫ - 1| ≤ |⟪s, y⟫| * Real.exp |⟪s, y⟫| := by
      have key : ∀ x : ℝ, |Real.exp x - 1| ≤ |x| * Real.exp |x| := fun x => by
        have a := Real.add_one_le_exp x
        have b := Real.add_one_le_exp (-x)
        have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have p := Real.exp_pos x
        have q := mul_le_mul_of_nonneg_left b p.le
        rw [e] at q
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
          nlinarith only [q]
        · have one : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h
          rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
          have : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
          nlinarith only [a, this, h]
      exact key _
    have h2 : Real.exp |⟪s, y⟫| ≤ Real.exp (2 * ‖y‖) := Real.exp_le_exp.2 (inner_le2 y)
    have h3 : ‖y‖ ≤ Real.exp ‖y‖ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    refine h1.trans ((mul_le_mul ((inner_le y).trans (mul_le_mul_of_nonneg_left h3 δ0)) h2 (Real.exp_pos _).le
      (by positivity)).trans (le_of_eq ?_))
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have mf : Continuous fun y : V => Real.exp ⟪s, y⟫ := by fun_prop
  have is : Integrable (fun y => Real.exp ⟪s, y⟫) μ := hi.mono' mf.aestronglyMeasurable (.of_forall fun y => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_exp.2 ((le_abs_self _).trans (inner_le2 y))).trans (ex 2 (by norm_num) y))
  have ig : Integrable g μ := (hi.const_mul c).mono' mg.aestronglyMeasurable (.of_forall fun y =>
    (hg y).trans (mul_le_mul_of_nonneg_left (ex 2 (by norm_num) y) hc))
  have b1 : ∀ y, |g y * (Real.exp ⟪s, y⟫ - 1)| ≤ c * δ * Real.exp (6 * ‖y‖) := fun y => by
    rw [abs_mul]
    refine (mul_le_mul (hg y) (fdiff y) (abs_nonneg _) (by positivity)).trans ?_
    have e : c * Real.exp (2 * ‖y‖) * (δ * Real.exp (3 * ‖y‖)) = c * δ * Real.exp (5 * ‖y‖) := by
      have : Real.exp (5 * ‖y‖) = Real.exp (2 * ‖y‖) * Real.exp (3 * ‖y‖) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [this]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (ex 5 (by norm_num) y) (mul_nonneg hc δ0)
  have i1 : Integrable (fun y => g y * (Real.exp ⟪s, y⟫ - 1)) μ :=
    (hi.const_mul (c * δ)).mono' (mg.mul (mf.sub continuous_const)).aestronglyMeasurable (.of_forall b1)
  have v1 : |∫ y, g y * (Real.exp ⟪s, y⟫ - 1) ∂μ| ≤ c * δ * K := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul (c * δ)) (.of_forall b1)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hK (mul_nonneg hc δ0)
  have v2 : |∫ y, g y ∂μ| ≤ c * K := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul c) (.of_forall fun y =>
      (hg y).trans (mul_le_mul_of_nonneg_left (ex 2 (by norm_num) y) hc))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hK hc
  have v3 : |∫ y, Real.exp ⟪s, y⟫ ∂μ - 1| ≤ δ * K := by
    have e : ∫ y, Real.exp ⟪s, y⟫ ∂μ - 1 = ∫ y, (Real.exp ⟪s, y⟫ - 1) ∂μ := by
      rw [integral_sub is (integrable_const 1), integral_const, probReal_univ, one_smul]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul δ) (.of_forall fun y =>
      (fdiff y).trans (mul_le_mul_of_nonneg_left (ex 3 (by norm_num) y) δ0))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hK δ0
  have den : Real.exp (-(2 * K)) ≤ ∫ y, Real.exp ⟪s, y⟫ ∂μ := by
    have low : ∀ y : V, Real.exp (-(2 * K)) * (1 + 2 * K - 2 * Real.exp (6 * ‖y‖)) ≤ Real.exp ⟪s, y⟫ := fun y => by
      have h1 : 1 + 2 * K - 2 * Real.exp (6 * ‖y‖) ≤ Real.exp (2 * K - 2 * ‖y‖) := by
        have a := Real.add_one_le_exp (2 * K - 2 * ‖y‖)
        have b : ‖y‖ ≤ Real.exp (6 * ‖y‖) := by
          have := Real.add_one_le_exp (6 * ‖y‖)
          linarith [norm_nonneg y]
        linarith
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [neg_abs_le ⟪s, y⟫, inner_le2 y]
    have ip : Integrable (fun y : V => 1 + 2 * K - 2 * Real.exp (6 * ‖y‖)) μ :=
      (integrable_const _).sub (hi.const_mul 2)
    have l := integral_mono (ip.const_mul (Real.exp (-(2 * K)))) is low
    rw [integral_const_mul, integral_sub (integrable_const _) (hi.const_mul 2), integral_const, probReal_univ, one_smul,
      integral_const_mul] at l
    refine le_trans ?_ l
    refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
    linarith
  have Z0 : 0 < ∫ y, Real.exp ⟪s, y⟫ ∂μ := (Real.exp_pos _).trans_le den
  set Z := ∫ y, Real.exp ⟪s, y⟫ ∂μ with hZ
  have e : ∫ y, g y ∂(μ.tilted fun y => ⟪s, y⟫) - ∫ y, g y ∂μ
      = ((∫ y, g y * (Real.exp ⟪s, y⟫ - 1) ∂μ) - (∫ y, g y ∂μ) * (Z - 1)) / Z := by
    have a : ∫ y, g y ∂(μ.tilted fun y => ⟪s, y⟫) = (∫ y, g y * Real.exp ⟪s, y⟫ ∂μ) / Z := by
      rw [integral_tilted, ← integral_div]
      exact integral_congr_ae (.of_forall fun y => by
        simp only [smul_eq_mul, hZ]
        ring)
    have b : ∫ y, g y * (Real.exp ⟪s, y⟫ - 1) ∂μ = (∫ y, g y * Real.exp ⟪s, y⟫ ∂μ) - ∫ y, g y ∂μ := by
      have ie : Integrable (fun y => g y * Real.exp ⟪s, y⟫) μ :=
        (i1.add ig).congr (.of_forall fun y => by
          simp only [Pi.add_apply]
          ring)
      rw [← integral_sub ie ig]
      exact integral_congr_ae (.of_forall fun y => by ring)
    rw [a, b]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos Z0, div_le_iff₀ Z0]
  have top : |(∫ y, g y * (Real.exp ⟪s, y⟫ - 1) ∂μ) - (∫ y, g y ∂μ) * (Z - 1)| ≤ c * (K + K ^ 2) * δ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul v2 v3 (abs_nonneg _) (mul_nonneg hc K0)
    refine (add_le_add v1 this).trans_eq ?_
    ring
  refine top.trans ?_
  have p : 0 ≤ c * (K + K ^ 2) * δ := by
    have : 0 ≤ K + K ^ 2 := add_nonneg K0 (sq_nonneg K)
    positivity
  have h := mul_le_mul_of_nonneg_left den (mul_nonneg p (Real.exp_pos (2 * K)).le)
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
  refine h.trans_eq ?_
  ring

end SGF.StartText
