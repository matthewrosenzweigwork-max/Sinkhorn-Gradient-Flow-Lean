module
public import SinkhornGradientFlow.Comparison.StepMeasure
import Mathlib.Tactic

/-! # Tails at one mesh time, and the lower bound for one more weight

Appendix A.2 (`sc:bridge`) of the manuscript, for `sc:Zlower`: the tail for the free bridges controls the second
moments at one mesh time in terms of the ratio already lost, and Jensen's inequality bounds the next loss. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

/-- `N log(2 + N + L)` -/
@[expose] noncomputable def logSize (N : ℕ) (L : ℝ) : ℝ := N * Real.log (2 + N + L)

theorem tail_const_le (N : ℕ) {L : ℝ} (hL : 2 ≤ L) :
    4 * Real.exp 1 * (N : ℝ) ^ (2 * N + 1) ≤ Real.exp (6 * logSize N L) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [logSize]
  set P : ℝ := 2 + N + L with hP
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP5 : 5 ≤ P := by rw [hP]; linarith
  have e : Real.exp (6 * logSize N L) = P ^ (6 * N) := by
    rw [logSize, ← hP, show 6 * (N * Real.log P) = ((6 * N : ℕ) : ℝ) * Real.log P by push_cast; ring, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  rw [e]
  have h1 : 4 * Real.exp 1 ≤ P ^ 2 := by nlinarith [Real.exp_one_lt_d9]
  have h2 : (N : ℝ) ^ (2 * N + 1) ≤ P ^ (2 * N + 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _; rw [hP]; linarith
  calc _ ≤ P ^ 2 * P ^ (2 * N + 1) := by gcongr
    _ = P ^ (2 * N + 3) := by rw [← pow_add]; congr 1; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by lia)

/-- the exponent for the tail at the time `t j` -/
@[expose] noncomputable def tailExp (C : ℝ) (N : ℕ) (L S : ℝ) : ℝ := C * N + S + 6 * logSize N L

/-- the bound for the second moments -/
@[expose] noncomputable def momentBound (C : ℝ) (N : ℕ) (L S : ℝ) : ℝ := 1 + 2 * (L + 1) ^ 2 + 4 * tailExp C N L S

theorem one_add_sq_le {a u T B : ℝ} (ha : 0 ≤ a) (hT : tailFun a |u| ≤ T) :
    1 + u ^ 2 ≤ 1 + 2 * a ^ 2 + 4 * (B + T * Real.exp (-B) - 1) := by
  set r := max (|u| - a) 0 with hr
  have h0 : 0 ≤ r := le_max_right _ _
  have h1 : |u| ≤ a + r := by linarith [le_max_left (|u| - a) 0]
  have h2 : u ^ 2 ≤ 2 * a ^ 2 + 2 * r ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u, sq_nonneg (a - r), pow_le_pow_left₀ (abs_nonneg u) h1 2]
  have h3 : r ^ 2 / 2 - B + 1 ≤ T * Real.exp (-B) := by
    refine (Real.add_one_le_exp _).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
  linarith

variable {C δ : ℝ} {t : ℕ → ℝ} (ht : IsMesh t) {d : ℕ → ℝ → ℝ} (hd : IsMeshPotential C t d) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
  {N : ℕ} (hn : n ≤ N) {L : ℝ} (hL : 2 ≤ L) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y)
  (hXL : ∀ i, |X i| ≤ L) (hYL : ∀ i, |Y i| ≤ L) {j : ℕ} (hj : j * δ ≤ 1)
include ht hd hC hδ hn hL hX hY hXL hYL hj

theorem lintegral_tailSum_stepLaw_le : ∫⁻ Z, ENNReal.ofReal (tailSum (L + 1) Z) ∂stepLaw t (expWeight δ d) j X Y ≤
    ENNReal.ofReal (Real.exp (tailExp C N L (meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y))) := by
  set w := expWeight δ d
  have hw := hd.isMeshWeight hδ
  have htj := ht.mem j
  have hf : Measurable fun Z : Fin n → ℝ => ENNReal.ofReal (tailSum (L + 1) Z) :=
    (continuous_tailSum _).measurable.ennreal_ofReal
  have hM0 := meshKernel_det_pos ht hw 0 hX hY
  have hMj := meshKernel_det_pos ht hw j hX hY
  set K := 4 * Real.exp 1 * (N : ℝ) ^ (2 * N + 1)
  have h1 : oneMass (heatPair (1 - t j)) (meshLeft t w j) X Y (fun Z => ENNReal.ofReal (tailSum (L + 1) Z)) ≤
      ENNReal.ofReal (Real.exp (δ * C)) ^ (n * j) * (ENNReal.ofReal K * ordDet (meshKernel t w 0) X Y) := by
    refine le_trans ?_ (mul_le_mul_right (oneMass_tailSum_le htj.1 htj.2 hn hX hY hXL hYL) _)
    have hm : Measurable fun Z => ENNReal.ofReal (tailSum (L + 1) Z) * oneDensity (heatPair (1 - t j)) (heatPair (t j)) X Y Z :=
      hf.mul (measurable_oneDensity (measurable_heatPair (sub_pos.2 htj.2)) (measurable_heatPair htj.1) X Y)
    rw [oneMass, oneMass, ← lintegral_const_mul _ hm]
    refine lintegral_mono fun Z => ?_
    calc _ ≤ ENNReal.ofReal (tailSum (L + 1) Z) * (ordDet (heatPair (1 - t j)) X Z *
          (ENNReal.ofReal (Real.exp (δ * C)) ^ (n * j) * ordDet (heatPair (t j)) Z Y)) := by
          rw [oneDensity]; gcongr; exact ordDet_meshLeft_le ht hw j Z Y
      _ = _ := by rw [oneDensity]; ring
  rw [lintegral_stepLaw ht hw j X Y hf]
  refine (mul_le_mul_right h1 _).trans ?_
  have e0 : ordDet (meshKernel t w 0) X Y = ENNReal.ofReal (Real.exp (meshLog t w 0 X Y)) := by
    rw [meshLog, Real.exp_log hM0, ENNReal.ofReal_toReal (ordDet_ne_top _ _ _)]
  have ej : (ordDet (meshKernel t w j) X Y)⁻¹ = ENNReal.ofReal (Real.exp (-meshLog t w j X Y)) := by
    rw [meshLog, Real.exp_neg, Real.exp_log hMj, ENNReal.ofReal_inv_of_pos hMj, ENNReal.ofReal_toReal (ordDet_ne_top _ _ _)]
  rw [e0, ej, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (δ * C) ^ (n * j) ≤ Real.exp (C * N) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc (n : ℝ) * j * (δ * C) = n * C * (j * δ) := by ring
      _ ≤ n * C * 1 := by gcongr
      _ ≤ C * N := by nlinarith
  calc _ ≤ Real.exp (-meshLog t w j X Y) * (Real.exp (C * N) * (Real.exp (6 * logSize N L) * Real.exp (meshLog t w 0 X Y))) := by
        gcongr; exact tail_const_le N hL
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, tailExp]; congr 1; ring

theorem integrable_tailSum_stepLaw : Integrable (fun Z => tailSum (L + 1) Z) (stepLaw t (expWeight δ d) j X Y) := by
  refine ⟨(continuous_tailSum _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun Z => tailSum_nonneg _ Z)]
  exact (lintegral_tailSum_stepLaw_le ht hd hC hδ hn hL hX hY hXL hYL hj).trans_lt ENNReal.ofReal_lt_top

theorem integral_tailSum_stepLaw_le : ∫ Z, tailSum (L + 1) Z ∂stepLaw t (expWeight δ d) j X Y ≤
    Real.exp (tailExp C N L (meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y)) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun Z => tailSum_nonneg _ Z) (continuous_tailSum _).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
    (lintegral_tailSum_stepLaw_le ht hd hC hδ hn hL hX hY hXL hYL hj)

/-- the expectation of one more weight is bounded below -/
theorem exp_neg_le_integral_weight {v : ℝ → ℝ} (hvc : Continuous v) (hvC : ∀ x, v x ≤ C)
    (hv : ∀ x, -(C * (1 + x ^ 2)) ≤ v x) (hvt : ∀ x, -(C / t j) ≤ v x) {A : ℝ}
    (hA : momentBound C N L (meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y) ≤ A) :
    Real.exp (-(C * N * (δ * min A (1 / t j)))) ≤
      ∫ Z, ∏ i, Real.exp (δ * v (Z i)) ∂stepLaw t (expWeight δ d) j X Y := by
  have hw := hd.isMeshWeight hδ
  have := isProbabilityMeasure_stepLaw ht hw j hX hY
  set P := stepLaw t (expWeight δ d) j X Y
  have ht0 := (ht.mem j).1
  set s := 1 / t j with hs
  have hs0 : 0 < s := by positivity
  set B := tailExp C N L (meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y) with hB
  have hTi := integrable_tailSum_stepLaw ht hd hC hδ hn hL hX hY hXL hYL hj
  have hTb := integral_tailSum_stepLaw_le ht hd hC hδ hn hL hX hY hXL hYL hj
  -- one coordinate
  let g : ℝ → ℝ := fun u => min (1 + u ^ 2) s
  have hgc : Continuous g := by fun_prop
  have hg0 (u) : 0 ≤ g u := le_min (by positivity) hs0.le
  have hgi (i : Fin n) : Integrable (fun Z : Fin n → ℝ => g (Z i)) P :=
    (integrable_const s).mono' (hgc.comp (continuous_apply i)).aestronglyMeasurable (.of_forall fun Z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact min_le_right _ _)
  have h1 (i : Fin n) : ∫ Z, g (Z i) ∂P ≤ min A s := by
    refine le_min ?_ ((integral_mono (hgi i) (integrable_const s) fun Z => min_le_right _ _).trans (by simp))
    have hi2 : Integrable (fun Z : Fin n → ℝ => 1 + 2 * (L + 1) ^ 2 + 4 * (B - 1) + 4 * Real.exp (-B) * tailSum (L + 1) Z) P :=
      (integrable_const _).add (hTi.const_mul _)
    refine (integral_mono (hgi i) hi2 fun Z => ?_).trans ?_
    · have := one_add_sq_le (B := B) (by linarith : 0 ≤ L + 1) (tailFun_le_tailSum (L + 1) Z i)
      exact (min_le_left _ _).trans (this.trans (le_of_eq (by ring)))
    · rw [integral_add (integrable_const _) (hTi.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
      have h2 : 4 * Real.exp (-B) * ∫ Z, tailSum (L + 1) Z ∂P ≤ 4 := by
        calc _ ≤ 4 * Real.exp (-B) * Real.exp B := by gcongr
          _ = 4 := by rw [mul_assoc, ← Real.exp_add]; simp
      rw [momentBound, ← hB] at hA
      linarith
  let G : (Fin n → ℝ) → ℝ := fun Z => ∑ i, δ * C * g (Z i)
  have hGi : Integrable G P := integrable_finsetSum _ fun i _ => (hgi i).const_mul _
  have hGb : ∫ Z, G Z ∂P ≤ C * N * (δ * min A s) := by
    have hm0 : ∀ i : Fin n, 0 ≤ min A s := fun i => (integral_nonneg fun Z => hg0 _).trans (h1 i)
    simp only [G]
    rw [integral_finsetSum _ fun i _ => (hgi i).const_mul _]
    calc _ ≤ ∑ _i : Fin n, δ * C * min A s := Finset.sum_le_sum fun i _ => by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (h1 i) (by positivity)
      _ = n * (δ * C * min A s) := by simp
      _ ≤ N * (δ * C * min A s) := by
          rcases Nat.eq_zero_or_pos n with h | h
          · have hsz : min A s = min A s := rfl
            rw [h, Nat.cast_zero, zero_mul]
            have hA0 : 0 ≤ A := by
              have hS : 0 ≤ momentBound C N L (meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y) := by
                subst h
                have e0 (k) : meshLog t (expWeight δ d) k X Y = 0 := by
                  rw [meshLog, ordDet_of_strictMono _ hX hY]; simp
                rw [e0, e0, momentBound, tailExp, logSize]
                have : 0 ≤ Real.log (2 + N + L) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
                positivity
              exact hS.trans hA
            have : 0 ≤ min A s := le_min hA0 hs0.le
            positivity
          · have := hm0 ⟨0, h⟩
            gcongr
      _ = _ := by ring
  have hexp (Z : Fin n → ℝ) : Real.exp (-G Z) ≤ ∏ i, Real.exp (δ * v (Z i)) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    simp only [G]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have : -(C * g (Z i)) ≤ v (Z i) := by
      rcases min_choice (1 + Z i ^ 2) s with h | h <;> simp only [g, h]
      · exact hv _
      · rw [hs, mul_one_div]; exact hvt _
    calc _ = δ * -(C * g (Z i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hδ
  have hvw : IsMeshWeight (fun z => Real.exp (δ * v z)) (Real.exp (δ * C)) :=
    ⟨by fun_prop, fun z => Real.exp_pos _, fun z => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hvC z) hδ)⟩
  have hGc : Continuous G := continuous_finsetSum _ fun i _ => (hgc.comp (continuous_apply i)).const_mul _
  have hG0 (Z) : 0 ≤ G Z := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hg0 _)
  have hEi : Integrable (fun Z => Real.exp (-G Z)) P :=
    (integrable_const (1 : ℝ)).mono' (Real.continuous_exp.comp hGc.neg).aestronglyMeasurable (.of_forall fun Z => by
      rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hG0 Z)))
  have hJ := convexOn_exp.map_integral_le (μ := P) (f := fun Z => -G Z) Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ => mem_univ _) hGi.neg hEi
  rw [integral_neg] at hJ
  calc _ ≤ Real.exp (-∫ Z, G Z ∂P) := Real.exp_le_exp.2 (neg_le_neg hGb)
    _ ≤ _ := hJ
    _ ≤ _ := integral_mono hEi (integrable_prod_weight ht hw j hX hY hvw) hexp

end SGF
