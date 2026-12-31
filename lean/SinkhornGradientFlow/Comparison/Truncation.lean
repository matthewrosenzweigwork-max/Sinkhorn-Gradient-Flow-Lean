module
public import SinkhornGradientFlow.Comparison.StepTail
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic

/-! # Truncation of the potential in space

Appendix A.2 of the manuscript, for `sc:bridgecompare`: outside `[-R, R]`, with `R` of the order
`L + √(N log(2 + N + L))`, the potential may be replaced by its boundary values, at the cost of a bounded amount in
total. Inside, it is a constant plus a difference of two bounded increasing functions. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- the nearest point of `[-R, R]` -/
@[expose] noncomputable def clampTo (R x : ℝ) : ℝ := max (-R) (min R x)

theorem clampTo_mono (R : ℝ) : Monotone (clampTo R) := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_clampTo (R : ℝ) : Continuous (clampTo R) := by unfold clampTo; fun_prop

theorem clampTo_mem {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clampTo R x ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampTo_eq {R x : ℝ} (h : |x| ≤ R) : clampTo R x = x := by
  rw [clampTo, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem abs_clampTo_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampTo R x| ≤ |x| := by
  rcases le_total |x| R with h | h
  · rw [clampTo_eq h]
  · exact (abs_le.2 (clampTo_mem hR x)).trans h

/-- a function of bounded variation on `[-R, R]`, extended by its boundary values, is a constant plus the difference of
two bounded increasing functions -/
theorem exists_monotone_decomp {f : ℝ → ℝ} {R V : ℝ} (hR : 0 ≤ R)
    (hV : eVariationOn f (Icc (-R) R) ≤ ENNReal.ofReal V) (hV0 : 0 ≤ V) :
    ∃ p q : ℝ → ℝ, Monotone p ∧ Monotone q ∧ (∀ z, 0 ≤ p z) ∧ (∀ z, p z ≤ 2 * V) ∧ (∀ z, 0 ≤ q z) ∧
      (∀ z, q z ≤ 2 * V) ∧ (∀ z, f (clampTo R z) = f (-R) + p z - q z) ∧ |f (-R)| ≤ |f 0| + V := by
  set s := Icc (-R) R with hs
  have hbv : BoundedVariationOn f s := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have hl := hbv.locallyBoundedVariationOn
  have ha : -R ∈ s := ⟨le_rfl, by linarith⟩
  have hd (x y) (hx : x ∈ s) (hy : y ∈ s) : |f x - f y| ≤ V := by
    have := (eVariationOn.edist_le f hx hy).trans hV
    rw [edist_dist, Real.dist_eq] at this
    exact (ENNReal.ofReal_le_ofReal_iff hV0).1 this
  let P := variationOnFromTo f s (-R)
  have hPm : MonotoneOn P s := variationOnFromTo.monotoneOn hl ha
  have hQm : MonotoneOn (P - f) s := variationOnFromTo.sub_self_monotoneOn hl ha
  have hPV (x) (hx : x ∈ s) : P x ≤ V := by
    simp only [P]
    rw [variationOnFromTo.eq_of_le f s hx.1]
    exact ENNReal.toReal_le_of_le_ofReal hV0 ((eVariationOn.mono f inter_subset_left).trans hV)
  have hP0 (x) (hx : x ∈ s) : 0 ≤ P x := variationOnFromTo.nonneg_of_le f s hx.1
  have hm := clampTo_mem hR
  have hP1 : P (-R) = 0 := variationOnFromTo.self f s (-R)
  refine ⟨fun z => P (clampTo R z), fun z => P (clampTo R z) - f (clampTo R z) + f (-R),
    fun x y h => hPm (hm x) (hm y) (clampTo_mono R h), fun x y h => ?_, fun z => hP0 _ (hm z),
    fun z => (hPV _ (hm z)).trans (by linarith), fun z => ?_, fun z => ?_, fun z => by ring, ?_⟩
  · have := hQm (hm x) (hm y) (clampTo_mono R h)
    simp only [Pi.sub_apply] at this
    linarith
  · have := hQm ha (hm z) (hm z).1
    simp only [Pi.sub_apply, hP1] at this
    linarith
  · have h1 := hPV _ (hm z)
    have h2 := (abs_le.1 (hd _ _ (hm z) ha)).1
    linarith
  · have h1 := hd _ _ ha (show (0 : ℝ) ∈ s from ⟨by linarith, hR⟩)
    have h2 := abs_sub_abs_le_abs_sub (f (-R)) (f 0)
    linarith

/-- the truncated tail -/
theorem trunc_pointwise {C R L K : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 2 * (L + 1) ≤ R) (hK : 16 * K ≤ R ^ 2) {f : ℝ → ℝ}
    (hf : ∀ x, f x ≤ C) (hf2 : ∀ x, -(C * (1 + x ^ 2)) ≤ f x) (u : ℝ) :
    |f u - f (clampTo R u)| ≤ 32 * C * Real.exp (-K) * tailFun (L + 1) |u| := by
  have hR0 : 0 ≤ R := by linarith
  rcases le_or_gt |u| R with h | h
  · rw [clampTo_eq h, sub_self, abs_zero]
    have := zero_le_one.trans (one_le_tailFun (L + 1) |u|)
    positivity
  have h1 : (clampTo R u) ^ 2 ≤ u ^ 2 := sq_le_sq.2 (abs_clampTo_le hR0 u)
  have h2 : |f u - f (clampTo R u)| ≤ 2 * C * (1 + u ^ 2) := by
    have a1 := hf u
    have a2 := hf2 u
    have a3 := hf (clampTo R u)
    have a4 := hf2 (clampTo R u)
    have a5 : C * (1 + clampTo R u ^ 2) ≤ C * (1 + u ^ 2) := by gcongr
    have a6 : C ≤ C * (1 + u ^ 2) := le_mul_of_one_le_right hC (by linarith [sq_nonneg u])
    rw [abs_le]; constructor <;> linarith
  have h3 : 1 + u ^ 2 ≤ 16 * Real.exp (u ^ 2 / 16) := by linarith [Real.add_one_le_exp (u ^ 2 / 16)]
  have h4 : u ^ 2 / 16 ≤ -K + max (|u| - (L + 1)) 0 ^ 2 / 2 := by
    have b1 : |u| / 2 ≤ max (|u| - (L + 1)) 0 := le_max_of_le_left (by linarith)
    have b2 : (|u| / 2) ^ 2 ≤ max (|u| - (L + 1)) 0 ^ 2 := pow_le_pow_left₀ (by positivity) b1 2
    have b3 : R ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ hR0 h.le 2
    rw [div_pow, sq_abs] at b2
    linarith
  have h5 : Real.exp (u ^ 2 / 16) ≤ Real.exp (-K) * tailFun (L + 1) |u| := by
    rw [tailFun, ← Real.exp_add]; exact Real.exp_le_exp.2 h4
  calc _ ≤ 2 * C * (16 * (Real.exp (-K) * tailFun (L + 1) |u|)) := by
        refine h2.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)); linarith
    _ = _ := by ring

theorem abs_exp_sub_exp_le_mul {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) : |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
  have h1 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (y - x)
  calc Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (y - x)) := by rw [h1]; ring
    _ ≤ Real.exp x * (x - y) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (sub_nonneg.2 h)

theorem abs_log_sub_log_le {x y e : ℝ} (he : 0 < e) (hx : e ≤ x) (hy : e ≤ y) : |Real.log x - Real.log y| ≤ |x - y| / e := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge h)
  have hy0 := he.trans_le hy
  have hx0 := he.trans_le hx
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy0 h)), abs_of_nonneg (sub_nonneg.2 h), ← Real.log_div hx0.ne' hy0.ne']
  calc _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    _ = (x - y) / y := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.2 h) he hy

variable {C δ : ℝ} {t : ℕ → ℝ} (ht : IsMesh t) {d : ℕ → ℝ → ℝ} (hd : IsMeshPotential C t d) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
  {N : ℕ} (hn : n ≤ N) {L : ℝ} (hL : 2 ≤ L) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y)
  (hXL : ∀ i, |X i| ≤ L) (hYL : ∀ i, |Y i| ≤ L) {j : ℕ} (hj : j * δ ≤ 1)
include ht hd hC hδ hn hL hX hY hXL hYL hj

/-- **the error of the truncation at one mesh time** -/
theorem abs_log_trunc_le {A R K : ℝ} (hA1 : 1 ≤ A)
    (hA : momentBound C N L (meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y) ≤ A)
    (hK : tailExp C N L (meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y) ≤ K)
    (hR : 2 * (L + 1) ≤ R) (hKR : 16 * K ≤ R ^ 2) (hsmall : δ * (C * N * A) ≤ 1) :
    |Real.log (∫ Z, ∏ i, expWeight δ d j (Z i) ∂stepLaw t (expWeight δ d) j X Y) -
      Real.log (∫ Z, ∏ i, Real.exp (δ * d j (clampTo R (Z i))) ∂stepLaw t (expWeight δ d) j X Y)| ≤ 256 * C * δ := by
  have hw := hd.isMeshWeight hδ
  have := isProbabilityMeasure_stepLaw ht hw j hX hY
  have hR0 : 0 ≤ R := by linarith
  have hTi := integrable_tailSum_stepLaw ht hd hC hδ hn hL hX hY hXL hYL hj
  have hTb := (integral_tailSum_stepLaw_le ht hd hC hδ hn hL hX hY hXL hYL hj).trans (Real.exp_le_exp.2 hK)
  have hs : δ * (C * N) ≤ 1 := by
    exact le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hA1) hδ) hsmall
  have ht0 := (ht.mem j).1
  have hfc : Continuous fun z => d j (clampTo R z) := (hd.continuous j).comp (continuous_clampTo R)
  have hclow (x : ℝ) : -(C * (1 + x ^ 2)) ≤ d j (clampTo R x) := by
    refine le_trans (neg_le_neg ?_) (hd.ge_sq j (clampTo R x))
    have : clampTo R x ^ 2 ≤ x ^ 2 := sq_le_sq.2 (abs_clampTo_le hR0 x)
    gcongr
  have l1 := exp_neg_le_integral_weight ht hd hC hδ hn hL hX hY hXL hYL hj (hd.continuous j) (hd.le j) (hd.ge_sq j) (hd.ge_inv j) hA
  have l2 := exp_neg_le_integral_weight ht hd hC hδ hn hL hX hY hXL hYL hj hfc (fun x => hd.le j _) hclow (fun x => hd.ge_inv j _) hA
  have hmin : C * N * (δ * min A (1 / t j)) ≤ 1 := by
    calc _ ≤ C * N * (δ * A) := by gcongr; exact min_le_left _ _
      _ = δ * (C * N * A) := by ring
      _ ≤ 1 := hsmall
  have l3 : Real.exp (-1) ≤ Real.exp (-(C * N * (δ * min A (1 / t j)))) := Real.exp_le_exp.2 (neg_le_neg hmin)
  have hvw : IsMeshWeight (fun z => Real.exp (δ * d j (clampTo R z))) (Real.exp (δ * C)) :=
    ⟨Real.continuous_exp.comp (hfc.const_mul δ), fun z => Real.exp_pos _, fun z =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hd.le j _) hδ)⟩
  have hi1 := integrable_prod_weight ht hw j hX hY (hw j)
  have hi2 := integrable_prod_weight ht hw j hX hY hvw
  have hpt (Z : Fin n → ℝ) : |(∏ i, expWeight δ d j (Z i)) - ∏ i, Real.exp (δ * d j (clampTo R (Z i)))| ≤
      Real.exp 1 * (δ * (32 * C * Real.exp (-K))) * tailSum (L + 1) Z := by
    simp only [expWeight]
    rw [← Real.exp_sum, ← Real.exp_sum]
    have hb (f : Fin n → ℝ) (hf : ∀ i, f i ≤ C) : ∑ i, δ * f i ≤ 1 := by
      refine le_trans ?_ hs
      calc _ ≤ ∑ _i : Fin n, δ * C := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) hδ
        _ = n * (δ * C) := by simp
        _ ≤ N * (δ * C) := by gcongr
        _ = _ := by ring
    refine (abs_exp_sub_exp_le_mul (hb _ fun i => hd.le j _) (hb _ fun i => hd.le j _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
    rw [← Finset.sum_sub_distrib, tailSum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg hδ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (trunc_pointwise hC (by linarith) hR hKR (hd.le j) (hd.ge_sq j) (Z i)) hδ
  refine (abs_log_sub_log_le (Real.exp_pos (-1)) (l3.trans l1) (l3.trans l2)).trans ?_
  have hdiff : |(∫ Z, ∏ i, expWeight δ d j (Z i) ∂stepLaw t (expWeight δ d) j X Y) -
      ∫ Z, ∏ i, Real.exp (δ * d j (clampTo R (Z i))) ∂stepLaw t (expWeight δ d) j X Y| ≤ Real.exp 1 * (δ * (32 * C)) := by
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (hi1.sub hi2).abs (hTi.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    calc _ ≤ Real.exp 1 * (δ * (32 * C * Real.exp (-K))) * Real.exp K := by gcongr
      _ = Real.exp 1 * (δ * (32 * C)) * (Real.exp (-K) * Real.exp K) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  have he : Real.exp 1 * Real.exp 1 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  calc _ ≤ Real.exp 1 * (δ * (32 * C)) / Real.exp (-1) :=
        div_le_div_of_nonneg_right hdiff (Real.exp_pos _).le
    _ = (Real.exp 1 * Real.exp 1) * (δ * (32 * C)) := by rw [Real.exp_neg]; field_simp
    _ ≤ 8 * (δ * (32 * C)) := by gcongr
    _ = _ := by ring

end SGF
