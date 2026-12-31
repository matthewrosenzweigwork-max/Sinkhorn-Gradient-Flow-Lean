module
public import SinkhornGradientFlow.Flow.ProductPlan
public import SinkhornGradientFlow.Defs.Basic
public import Mathlib.Probability.Moments.SubGaussian

/-! # Bounded tests from sums over the coordinates

Support for Proposition 2.4 (manuscript lines 4858–4918): the concentration of a sum over the coordinates of a product
law, the sum of cosines, and the passage from a separated Lipschitz function to a bounded test and to total variation. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ}

/-- **Hoeffding's inequality** for a sum over the coordinates of a product law -/
theorem piLaw_hoeffding (r : Fin d → PTwo ℝ) {J : Finset (Fin d)} (hJ : J.Nonempty) {h : Fin d → ℝ → ℝ}
    (hm : ∀ i, Measurable (h i)) {k : Fin d → ℝ} {b : ℝ≥0} (hb : 0 < b) (hh : ∀ i ∈ J, ∀ x, |h i x - k i| ≤ b)
    {s : ℝ} (hs : 0 ≤ s) :
    (piLaw r).meas.real {x | s ≤ ∑ i ∈ J, h i (x i) - ∑ i ∈ J, ∫ y, h i y ∂(r i).meas} ≤
      Real.exp (-(s ^ 2 / (2 * (d * b ^ 2)))) := by
  set μ := Measure.pi fun i => (r i).meas
  have hS : MeasurableSet {x : E d | s ≤ ∑ i ∈ J, h i (x i) - ∑ i ∈ J, ∫ y, h i y ∂(r i).meas} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hm' (i : Fin d) : Measurable fun y => h i y - ∫ y, h i y ∂(r i).meas := (hm i).sub_const _
  have hind : iIndepFun (fun (i : Fin d) (w : Fin d → ℝ) => h i (w i) - ∫ y, h i y ∂(r i).meas) μ :=
    iIndepFun_pi (X := fun i y => h i y - ∫ y, h i y ∂(r i).meas) fun i => (hm' i).aemeasurable
  have hsub (i : Fin d) (hi : i ∈ J) :
      HasSubgaussianMGF (fun w : Fin d → ℝ => h i (w i) - ∫ y, h i y ∂(r i).meas) (b ^ 2) μ := by
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun w : Fin d → ℝ => h i (w i)) (a := k i - b) (b := k i + b)
      ((hm i).comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ fun w => by
        have := abs_le.1 (hh i hi (w i)); exact ⟨by linarith, by linarith⟩)
    have h2 : ∫ w, h i (w i) ∂μ = ∫ y, h i y ∂(r i).meas :=
      integral_comp_eval (μ := fun i => (r i).meas) (i := i) (hm i).aestronglyMeasurable
    rw [h2] at h1
    have h3 : ‖k i + b - (k i - b)‖₊ / 2 = b := by
      ext
      have h4 : k i + b - (k i - b) = 2 * b := by ring
      rw [h4]; simp
    rwa [h3] at h1
  rw [← (measurePreserving_toLp r).measureReal_preimage hS.nullMeasurableSet]
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => b ^ 2) (s := J) hsub hs
  have e : (WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' {x : E d | s ≤ ∑ i ∈ J, h i (x i) - ∑ i ∈ J, ∫ y, h i y ∂(r i).meas} =
      {w | s ≤ ∑ i ∈ J, (h i (w i) - ∫ y, h i y ∂(r i).meas)} := by
    ext w; simp [Finset.sum_sub_distrib]
  rw [e]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hcd : (J.card : ℝ) ≤ d := by exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin d)
  have e2 : ((∑ _i ∈ J, b ^ 2 : ℝ≥0) : ℝ) = J.card * b ^ 2 := by simp
  have hb' : (0 : ℝ) < b := hb
  rw [e2, neg_div]
  refine neg_le_neg ?_
  gcongr

/-! ## The sum of cosines -/

/-- the test function on `ℝ^d` before truncation -/
def delayTest (J : Finset (Fin d)) (n e : Fin d → ℝ) (x : E d) : ℝ :=
  ∑ i ∈ J, (√d)⁻¹ * ((Real.cos (n i * x i) - e i) / n i)

variable {J : Finset (Fin d)} {n e : Fin d → ℝ}

theorem abs_cos_div_sub_le {n : ℝ} (hn : 0 < n) (x y e : ℝ) :
    |(Real.cos (n * x) - e) / n - (Real.cos (n * y) - e) / n| ≤ |x - y| := by
  have h1 := Real.abs_cos_sub_cos_le (n * x) (n * y)
  have e1 : (Real.cos (n * x) - e) / n - (Real.cos (n * y) - e) / n = (Real.cos (n * x) - Real.cos (n * y)) / n := by ring
  rw [e1, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h1.trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos hn, mul_comm]

theorem lipschitzWith_delayTest (hn : ∀ i, 0 < n i) : LipschitzWith 1 (delayTest J n e) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [delayTest, Finset.eq_empty_of_isEmpty J]
  have hd' : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h1 : ∑ i, |(x - y) i| ≤ √d * ‖x - y‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(x - y) i|)
    simpa using this
  calc |delayTest J n e x - delayTest J n e y|
      = |∑ i ∈ J, (√d)⁻¹ * ((Real.cos (n i * x i) - e i) / n i - (Real.cos (n i * y i) - e i) / n i)| := by
        simp only [delayTest, ← Finset.sum_sub_distrib, mul_sub]
    _ ≤ ∑ i ∈ J, (√d)⁻¹ * |(x - y) i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_pos (inv_pos.2 hd')]
        exact mul_le_mul_of_nonneg_left (abs_cos_div_sub_le (hn i) _ _ _) (by positivity)
    _ ≤ ∑ i, (√d)⁻¹ * |(x - y) i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun i _ _ => by positivity
    _ ≤ (√d)⁻¹ * (√d * ‖x - y‖) := by rw [← Finset.mul_sum]; gcongr
    _ = ‖x - y‖ := by field_simp

/-- the mean of the sum of cosines under a product law -/
def testMean (J : Finset (Fin d)) (n e : Fin d → ℝ) (r : Fin d → PTwo ℝ) : ℝ :=
  ∑ i ∈ J, (√d)⁻¹ * ((∫ y, Real.cos (n i * y) ∂(r i).meas - e i) / n i)

theorem integral_testTerm (r : PTwo ℝ) (n e k : ℝ) : ∫ y, k * ((Real.cos (n * y) - e) / n) ∂r.meas =
    k * ((∫ y, Real.cos (n * y) ∂r.meas - e) / n) := by
  have hi : Integrable (fun y : ℝ => Real.cos (n * y)) r.meas :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
  rw [integral_const_mul, integral_div, integral_sub hi (integrable_const _)]
  simp

/-- **concentration of the sum of cosines** under every product law -/
theorem delayTest_tails (r : Fin d → PTwo ℝ) (hJ : J.Nonempty) {M : ℝ} (hM : 0 < M) (hn : ∀ i, 0 < n i)
    (hnM : ∀ i ∈ J, M ≤ n i ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    (piLaw r).meas.real {x | delayTest J n e x ≤ testMean J n e r - s} ≤ Real.exp (-(s ^ 2 * M / 2)) ∧
      (piLaw r).meas.real {x | testMean J n e r + s ≤ delayTest J n e x} ≤ Real.exp (-(s ^ 2 * M / 2)) := by
  have hd : (0 : ℝ) < d := by
    obtain ⟨i, -⟩ := hJ
    exact_mod_cast i.pos
  have hd' : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd
  have hM' : 0 < √M := Real.sqrt_pos.2 hM
  set b : ℝ≥0 := ⟨(√d)⁻¹ * (√M)⁻¹, by positivity⟩ with hb
  have hbv : (b : ℝ) = (√d)⁻¹ * (√M)⁻¹ := rfl
  have hb0 : 0 < b := by
    rw [← NNReal.coe_pos, hbv]; positivity
  have hB : s ^ 2 / (2 * (d * (b : ℝ) ^ 2)) = s ^ 2 * M / 2 := by
    rw [hbv, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hM.le]
    field_simp
  have key (i : Fin d) (hi : i ∈ J) (x : ℝ) :
      |(√d)⁻¹ * ((Real.cos (n i * x) - e i) / n i) - (√d)⁻¹ * (-e i / n i)| ≤ b := by
    have h1 : √M ≤ n i := (Real.sqrt_le_left (hn i).le).2 (hnM i hi)
    have e1 : (√d)⁻¹ * ((Real.cos (n i * x) - e i) / n i) - (√d)⁻¹ * (-e i / n i) =
        (√d)⁻¹ * (n i)⁻¹ * Real.cos (n i * x) := by ring
    rw [e1, abs_mul, abs_of_pos (mul_pos (inv_pos.2 hd') (inv_pos.2 (hn i))), hbv]
    calc _ ≤ (√d)⁻¹ * (n i)⁻¹ * 1 := by
          have := hn i
          gcongr; exact Real.abs_cos_le_one _
      _ ≤ _ := by rw [mul_one]; gcongr
  constructor
  · have h := piLaw_hoeffding r hJ (h := fun i y => -((√d)⁻¹ * ((Real.cos (n i * y) - e i) / n i)))
      (fun i => by fun_prop) (k := fun i => -((√d)⁻¹ * (-e i / n i))) hb0 (fun i hi x => by
        rw [neg_sub_neg, abs_sub_comm]
        exact key i hi x) hs
    rw [hB] at h
    refine le_trans (measureReal_mono fun x hx => ?_) h
    have hx' : delayTest J n e x ≤ testMean J n e r - s := hx
    show s ≤ _
    simp only [integral_neg, integral_testTerm, Finset.sum_neg_distrib]
    unfold delayTest testMean at hx'
    linarith
  · have h := piLaw_hoeffding r hJ (h := fun i y => (√d)⁻¹ * ((Real.cos (n i * y) - e i) / n i))
      (fun i => by fun_prop) (k := fun i => (√d)⁻¹ * (-e i / n i)) hb0 key hs
    rw [hB] at h
    refine le_trans (measureReal_mono fun x hx => ?_) h
    have hx' : testMean J n e r + s ≤ delayTest J n e x := hx
    show s ≤ _
    simp only [integral_testTerm]
    unfold delayTest testMean at hx'
    linarith

/-! ## From a separated function to a bounded test -/

/-- the truncated test -/
def clampHalf (F : E d → ℝ) (x : E d) : ℝ := 1 / 2 * max 0 (min (F x) 1)

theorem isTest_clampHalf {F : E d → ℝ} (hF : LipschitzWith 1 F) : IsTest (clampHalf F) := by
  refine ⟨1 / 2, 1 / 2, (add_halves 1).le, fun x => ?_, ?_⟩
  · have h1 : 0 ≤ max 0 (min (F x) 1) := le_max_left _ _
    have h2 : max 0 (min (F x) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [clampHalf, abs_of_nonneg (by positivity)]
    push_cast; linarith
  · have h1 : LipschitzWith 1 fun x => max 0 (min (F x) 1) := (hF.min_const 1).const_max 0
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h2 := h1.dist_le_mul x y
    simp only [Real.dist_eq, clampHalf, NNReal.coe_one, one_mul, ← mul_sub, abs_mul] at h2 ⊢
    push_cast; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

/-- separated values of a function give separated integrals of the truncated test and a large total variation -/
theorem separation {F : E d → ℝ} (hF : Continuous F) {μ ν : Measure (E d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r τ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 4) (h1 : μ.real {x | F x < 3 * r} ≤ τ) (h2 : ν.real {x | r < F x} ≤ τ) :
    r - τ ≤ ∫ x, clampHalf F x ∂μ - ∫ x, clampHalf F x ∂ν ∧
      1 - 2 * τ ≤ μ.real {x | 2 * r < F x} - ν.real {x | 2 * r < F x} := by
  have hτ : 0 ≤ τ := measureReal_nonneg.trans h1
  have mA : MeasurableSet {x | F x < 3 * r} := (isOpen_lt hF continuous_const).measurableSet
  have mB : MeasurableSet {x | r < F x} := (isOpen_lt continuous_const hF).measurableSet
  have hc : Continuous (clampHalf F) := by unfold clampHalf; fun_prop
  have hi (κ : Measure (E d)) [IsProbabilityMeasure κ] : Integrable (clampHalf F) κ :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      have h1 : 0 ≤ max 0 (min (F x) 1) := le_max_left _ _
      have h2 : max 0 (min (F x) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      rw [clampHalf, Real.norm_of_nonneg (by positivity)]; linarith)
  have a1 : 3 * r / 2 - 3 * r / 2 * τ ≤ ∫ x, clampHalf F x ∂μ := by
    have h3 : ∫ x, (3 * r / 2 - {x | F x < 3 * r}.indicator (fun _ => 3 * r / 2) x) ∂μ ≤ ∫ x, clampHalf F x ∂μ := by
      refine integral_mono ((integrable_const _).sub ((integrable_const _).indicator mA)) (hi μ) fun x => ?_
      by_cases hx : F x < 3 * r
      · simp only [indicator_of_mem (show x ∈ {x | F x < 3 * r} from hx), sub_self, clampHalf]
        have : 0 ≤ max 0 (min (F x) 1) := le_max_left _ _
        linarith
      · simp only [indicator_of_notMem (show x ∉ {x | F x < 3 * r} from hx), clampHalf]
        have : 3 * r ≤ max 0 (min (F x) 1) := le_max_of_le_right (le_min (not_lt.1 hx) (by linarith))
        linarith
    refine le_trans ?_ h3
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator mA), integral_indicator_const _ mA]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith
  have a2 : ∫ x, clampHalf F x ∂ν ≤ r / 2 + 1 / 2 * τ := by
    have h3 : ∫ x, clampHalf F x ∂ν ≤ ∫ x, (r / 2 + {x | r < F x}.indicator (fun _ => 1 / 2) x) ∂ν := by
      refine integral_mono (hi ν) ((integrable_const _).add ((integrable_const _).indicator mB)) fun x => ?_
      by_cases hx : r < F x
      · simp only [indicator_of_mem (show x ∈ {x | r < F x} from hx), clampHalf]
        have : max 0 (min (F x) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
        linarith
      · simp only [indicator_of_notMem (show x ∉ {x | r < F x} from hx), clampHalf]
        have : max 0 (min (F x) 1) ≤ r := max_le hr.le ((min_le_left _ _).trans (not_lt.1 hx))
        linarith
    refine h3.trans ?_
    rw [integral_add (integrable_const _) ((integrable_const _).indicator mB), integral_indicator_const _ mB]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  have mC : MeasurableSet {x | 2 * r < F x} := (isOpen_lt continuous_const hF).measurableSet
  have b1 : 1 - τ ≤ μ.real {x | 2 * r < F x} := by
    have h3 : μ.real {x | 2 * r < F x}ᶜ ≤ τ :=
      (measureReal_mono fun x hx => by
        have : F x ≤ 2 * r := not_lt.1 hx
        show F x < 3 * r; linarith).trans h1
    rw [probReal_compl_eq_one_sub mC] at h3
    linarith
  have b2 : ν.real {x | 2 * r < F x} ≤ τ :=
    (measureReal_mono fun x hx => by
      have : 2 * r < F x := hx
      show r < F x; linarith).trans h2
  linarith

end SGF
