module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.SignalSplit
import SinkhornGradientFlow.Slow.CurveMoments
import SinkhornGradientFlow.Slow.CurveField
import SinkhornGradientFlow.Slow.RhoCurve
import SinkhornGradientFlow.Slow.MomentLipschitz
import SinkhornGradientFlow.Slow.PolyLog

/-! # Proposition C.11: the projected field follows the curve `Y_ρ` (l. 18125–18168) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

/-- the mean square of a combination -/
theorem integral_combo_sq_le {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω} (I : Finset A) (c : A → ℝ) {f : A → Ω → ℝ} {a B : ℝ} (ha : 0 ≤ a) (hf : ∀ i ∈ I, Integrable (fun w => f i w ^ 2) P)
    (hc : ∀ i ∈ I, |c i| ≤ a) (hB : ∀ i ∈ I, ∫ w, f i w ^ 2 ∂P ≤ B) (hm : ∀ i ∈ I, AEStronglyMeasurable (f i) P) :
    Integrable (fun w => (∑ i ∈ I, c i * f i w) ^ 2) P ∧ ∫ w, (∑ i ∈ I, c i * f i w) ^ 2 ∂P ≤ (I.card * a ^ 2) * (I.card * B) := by
  have p : ∀ w, (∑ i ∈ I, c i * f i w) ^ 2 ≤ (I.card * a ^ 2) * ∑ i ∈ I, f i w ^ 2 := fun w => by
    refine (Finset.sum_mul_sq_le_sq_mul_sq I c fun i => f i w).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc i hi) 2
  have i1 : Integrable (fun w => (I.card * a ^ 2) * ∑ i ∈ I, f i w ^ 2) P := (integrable_finsetSum _ hf).const_mul _
  have i2 : Integrable (fun w => (∑ i ∈ I, c i * f i w) ^ 2) P :=
    i1.mono' ((Finset.aestronglyMeasurable_fun_sum _ fun i hi => (hm i hi).const_mul _).pow 2) (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact p w)
  refine ⟨i2, (integral_mono i2 i1 p).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hB

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the coefficients `ξ(Y_ρ)` -/
theorem xi_curve {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {b b' : s.idxR → ℝ}
    (hb : ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (w : Λ.Ω), Λ.colMap s H b w = D.T0 (Λ.lab w).1 ∧ Λ.colMap s H b' w = H w) (Λ : D.Space) :
    Λ.xi s (fun w => D.Y ρ (Λ.lab w)) = (2 - ρ) • b + (D.kappa * (2 - ρ) * ρ) • b' := by
  classical
  set Y : Λ.Ω → ℝ := fun w => D.Y ρ (Λ.lab w) with hYd
  obtain ⟨-, h2, h3, -⟩ := curve_field s hcs hρ Λ
  have hY : MemLp Y 400 Λ.P := Λ.memLp_curve ρ
  have hG := gram_curve s hcs hρ Λ
  have eU : Λ.U Y = (D.kappa * (2 - ρ)) • (fun w => D.F (Λ.lab w) - ρ * Y w) + Λ.colMap s Y ((2 - ρ) • b + (D.kappa * (2 - ρ) * ρ) • b') := by
    funext w
    rw [h2 w, Pi.add_apply, Λ.colMap_add, Λ.colMap_smul, Λ.colMap_smul, (hb Λ Y w).1, (hb Λ Y w).2, Pi.smul_apply, smul_eq_mul]
    ring
  have hF : MemLp (fun w => D.F (Λ.lab w) - ρ * Y w) 2 Λ.P := Λ.memLp_curve_diff ρ
  have e0 : Λ.colAdj s Y (fun w => D.F (Λ.lab w) - ρ * Y w) = 0 := funext h3
  rw [Space.xi, eU, Λ.colAdj_add s hY (hF.const_smul _) (Λ.memLp_colMap s hY _), Λ.colAdj_smul, e0, smul_zero, zero_add, Λ.colAdj_colMap s hY]
  exact inv_mulVec hcs.1 (Λ.form_of_gram s hY hG) _

/-- `ξ` is Lipschitz at the curve, with a constant that does not depend on the position -/
theorem xi_lipschitz {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (Λ : D.Space) (H : Λ.Ω → ℝ), MemLp H 400 Λ.P → eLpNorm H 400 Λ.P ≤ ENNReal.ofReal K →
    eLpNorm (fun w => D.Y ρ (Λ.lab w)) 400 Λ.P ≤ ENNReal.ofReal K → (∀ b : s.idxR → ℝ, cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) →
    (∀ γ γ', |Λ.gram s H γ γ' - Λ.gram s (fun w => D.Y ρ (Λ.lab w)) γ γ'| ≤ C * √(∫ w, (H w - D.Y ρ (Λ.lab w)) ^ 2 ∂Λ.P)) ∧
    ∀ γ, |Λ.xi s H γ - Λ.xi s (fun w => D.Y ρ (Λ.lab w)) γ| ≤ C * √(∫ w, (H w - D.Y ρ (Λ.lab w)) ^ 2 ∂Λ.P) := by
  classical
  obtain ⟨C₁, C10, h1⟩ := exists_moment_lipschitz D hK
  obtain ⟨C₂, C20, h2⟩ := exists_rhs_lipschitz D hK
  obtain ⟨b, b', -, hb⟩ := (signal_split s).2.2
  have k0 := D.kappa_pos
  have c0 := hcs.1
  set B := ∑ γ, (2 * |b γ| + 2 * D.kappa * |b' γ|) with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  set n : ℝ := (Fintype.card s.idxR : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨C₁ + (n * C₂ + n * (n * (C₁ * B))) / cs, by positivity, fun ρ hρ Λ H hH k kY hG => ?_⟩
  set Y : Λ.Ω → ℝ := fun w => D.Y ρ (Λ.lab w) with hYd
  have hY : MemLp Y 400 Λ.P := Λ.memLp_curve ρ
  have hGY := gram_curve s hcs hρ Λ
  set d := √(∫ w, (H w - Y w) ^ 2 ∂Λ.P) with hd
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have hM : ∀ γ γ' : s.idxR, |Λ.gram s H γ γ' - Λ.gram s Y γ γ'| ≤ C₁ * d := fun γ γ' => (h1 Λ H Y hH hY k kY).1 _ _ (degree_of_idxR s γ) (degree_of_idxR s γ')
  refine ⟨fun γ γ' => (hM γ γ').trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) d0), fun γ => ?_⟩
  have hx : (Λ.gram s H).mulVec (Λ.xi s H) = Λ.colAdj s H (Λ.U H) := mulVec_inv c0 (Λ.form_of_gram s hH hG) _
  have hx' : (Λ.gram s Y).mulVec (Λ.xi s Y) = Λ.colAdj s Y (Λ.U Y) := mulVec_inv c0 (Λ.form_of_gram s hY hGY) _
  have bx : ∀ γ, |Λ.xi s Y γ| ≤ B := fun γ => by
    rw [xi_curve s hcs hρ hb Λ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine le_trans ((abs_add_le _ _).trans ?_) (Finset.single_le_sum (f := fun γ => 2 * |b γ| + 2 * D.kappa * |b' γ|) (fun _ _ => by positivity) (Finset.mem_univ γ))
    have r2 : |2 - ρ| ≤ 2 := by rw [abs_of_nonneg (by linarith [hρ.2])]; linarith [hρ.1]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos k0, abs_of_nonneg hρ.1]
    refine add_le_add (mul_le_mul_of_nonneg_right r2 (abs_nonneg _)) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    calc D.kappa * |2 - ρ| * ρ ≤ D.kappa * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left r2 k0.le) hρ.2 hρ.1 (by positivity)
      _ = _ := by ring
  refine (abs_solve_sub_le c0 (Λ.form_of_gram s hH hG) hx hx' γ).trans ?_
  have s1 : ∑ j, |Λ.colAdj s H (Λ.U H) j - Λ.colAdj s Y (Λ.U Y) j| ≤ n * (C₂ * d) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => (h2 Λ s H Y hH hY k kY j).2).trans_eq ?_
    rw [nsmul_eq_mul]; rfl
  have s2 : ∑ j, ∑ k, |Λ.gram s H j k - Λ.gram s Y j k| * |Λ.xi s Y k| ≤ n * (n * (C₁ * d * B)) := by
    refine (Finset.sum_le_card_nsmul _ _ (n * (C₁ * d * B)) fun j _ => (Finset.sum_le_card_nsmul _ _ (C₁ * d * B) fun k _ => mul_le_mul (hM j k) (bx k) (abs_nonneg _) (by positivity)).trans_eq ?_).trans_eq ?_
    · rw [nsmul_eq_mul]; rfl
    · rw [nsmul_eq_mul]; rfl
  calc _ ≤ (n * (C₂ * d) + n * (n * (C₁ * d * B))) / cs := div_le_div_of_nonneg_right (add_le_add s1 s2) c0.le
    _ = (n * C₂ + n * (n * (C₁ * B))) / cs * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left C10) d0

/-- **l. 18134–18158**: the coefficients at `Y` with the polynomials at `H`, and the Lipschitz bounds of the coefficients -/
theorem tracking_coefficients (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (Λ : D.Space)
    (H : Λ.Ω → ℝ), IsLast Λ s cs Ccut t H →
      let Y : Λ.Ω → ℝ := fun w => D.Y ρ (Λ.lab w)
      let d : ℝ := √(∫ w, (H w - Y w) ^ 2 ∂Λ.P)
      (∀ w, Λ.colMap s H (Λ.xi s Y) w = (2 - ρ) * (D.T0 (Λ.lab w).1 + D.kappa * ρ * H w)) ∧
      (∀ w, ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt Y α) / fact α * Λ.col H α w - Λ.colMap s H (Λ.xi s Y) w =
        D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * H w)) ∧
      (∀ α ∈ orders J e e' 1 49, |Λ.dAt H α - Λ.dAt Y α| ≤ C * d) ∧
      (∀ γ γ', |Λ.gram s H γ γ' - Λ.gram s Y γ γ'| ≤ C * d) ∧ ∀ γ, |Λ.xi s H γ - Λ.xi s Y γ| ≤ C * d := by
  obtain ⟨K₀, hK0, hKY⟩ := exists_curve_bound D
  have T0 := D.top400_nonneg
  set K := max K₀ (1 + D.top400) with hK
  have K0 : 0 ≤ K := hK0.trans (le_max_left _ _)
  obtain ⟨C₁, C10, h1⟩ := xi_lipschitz s hcs K0
  obtain ⟨C₂, C20, h2⟩ := exists_moment_lipschitz D K0
  obtain ⟨b, b', -, hb⟩ := (signal_split s).2.2
  refine ⟨C₁ + C₂, 1, one_pos, fun t _ ρ hρ Λ H hH => ?_⟩
  intro Y d
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have nH : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal K := hH.norm400.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have nY : eLpNorm Y 400 Λ.P ≤ ENNReal.ofReal K := (hKY ρ hρ Λ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have a := h1 ρ hρ Λ H hH.memLp nH nY hH.gram
  have a2 := (h2 Λ H Y hH.memLp (Λ.memLp_curve ρ) nH nY).2
  have l1 : C₁ * d ≤ (C₁ + C₂) * d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right C20) d0
  have l2 : C₂ * d ≤ (C₁ + C₂) * d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left C10) d0
  have e1 : ∀ w, Λ.colMap s H (Λ.xi s Y) w = (2 - ρ) * (D.T0 (Λ.lab w).1 + D.kappa * ρ * H w) := fun w => by
    rw [xi_curve s hcs hρ hb Λ, Λ.colMap_add, Λ.colMap_smul, Λ.colMap_smul, (hb Λ H w).1, (hb Λ H w).2]
    ring
  refine ⟨e1, fun w => ?_, fun α hα => (a2 α (mem_orders.1 hα).2).trans l2, fun γ γ' => (a.1 γ γ').trans l1, fun γ => (a.2 γ).trans l1⟩
  have e2 : ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt Y α) / fact α * Λ.col H α w = (2 - ρ) * (D.kappa * D.F (Λ.lab w) + D.T0 (Λ.lab w).1) := by
    have e := (signal_split s).2.1 (Λ.lab w).1 (H w)
    change _ = (2 - ρ) * (D.kappa * nodeF D.h D.S D.S' (Λ.lab w).1 + D.T0 (Λ.lab w).1)
    rw [← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [show Λ.dAt Y α = ρ * D.dF α from Λ.dAt_curve hρ (mem_orders.1 hα).2, Space.col, Space.pos]
    ring
  rw [e2, e1 w]
  ring

omit hcs in
theorem tracking_identity (Λ : D.Space) {H Y : Λ.Ω → ℝ} {R : Λ.Ω → ℝ}
    (e2 : ∀ w, ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt Y α) / fact α * Λ.col H α w - Λ.colMap s H (Λ.xi s Y) w = R w) (w : Λ.Ω) :
    Λ.f s H w - R w = ∑ α ∈ orders J e e' 49 49, (Λ.dAt Y α - Λ.dAt H α) / fact α * Λ.col H α w + ∑ γ : s.idxR, (Λ.xi s Y γ - Λ.xi s H γ) * Λ.col H γ w := by
  have hf : Λ.f s H w = Λ.U H w - Λ.colMap s H (Λ.xi s H) w := rfl
  rw [← e2 w, hf, Space.U, Space.colMap, Space.colMap]
  have s1 : ∑ α ∈ orders J e e' 49 49, (Λ.dAt Y α - Λ.dAt H α) / fact α * Λ.col H α w =
      ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt H α) / fact α * Λ.col H α w - ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt Y α) / fact α * Λ.col H α w := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have s2 : ∑ γ : s.idxR, (Λ.xi s Y γ - Λ.xi s H γ) * Λ.col H γ w = ∑ γ : s.idxR, Λ.xi s Y γ * Λ.col H γ w - ∑ γ : s.idxR, Λ.xi s H γ * Λ.col H γ w := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun γ _ => by ring
  rw [s1, s2]
  ring

omit [NeZero J] hcs in
/-- the size of the sum of two combinations, in the mean and pointwise -/
theorem two_combos {Ω A A' : Type*} [MeasurableSpace Ω] {P : Measure Ω} (I : Finset A) (I' : Finset A') {c : A → ℝ} {c' : A' → ℝ} {f : A → Ω → ℝ} {f' : A' → Ω → ℝ} {a d B M : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hB : 0 ≤ B) (hc : ∀ i ∈ I, |c i| ≤ a * d) (hc' : ∀ i ∈ I', |c' i| ≤ a * d)
    (hf : ∀ i ∈ I, Integrable (fun w => f i w ^ 2) P ∧ ∫ w, f i w ^ 2 ∂P ≤ B ∧ AEStronglyMeasurable (f i) P)
    (hf' : ∀ i ∈ I', Integrable (fun w => f' i w ^ 2) P ∧ ∫ w, f' i w ^ 2 ∂P ≤ B ∧ AEStronglyMeasurable (f' i) P)
    (hM : ∀ᵐ w ∂P, (∀ i ∈ I, |f i w| ≤ M) ∧ ∀ i ∈ I', |f' i w| ≤ M) :
    √(∫ w, (∑ i ∈ I, c i * f i w + ∑ i ∈ I', c' i * f' i w) ^ 2 ∂P) ≤ √(2 * ((I.card : ℝ) ^ 2 * a ^ 2 * B + (I'.card : ℝ) ^ 2 * a ^ 2 * B)) * d ∧
    ∀ᵐ w ∂P, |∑ i ∈ I, c i * f i w + ∑ i ∈ I', c' i * f' i w| ≤ ((I.card : ℝ) + I'.card) * a * M * d := by
  have ad : 0 ≤ a * d := mul_nonneg ha hd
  constructor
  · have b1 := integral_combo_sq_le I c ad (fun i hi => (hf i hi).1) hc (fun i hi => (hf i hi).2.1) (fun i hi => (hf i hi).2.2)
    have b2 := integral_combo_sq_le I' c' ad (fun i hi => (hf' i hi).1) hc' (fun i hi => (hf' i hi).2.1) (fun i hi => (hf' i hi).2.2)
    have tot : ∫ w, (∑ i ∈ I, c i * f i w + ∑ i ∈ I', c' i * f' i w) ^ 2 ∂P ≤ 2 * ((I.card : ℝ) ^ 2 * a ^ 2 * B + (I'.card : ℝ) ^ 2 * a ^ 2 * B) * d ^ 2 := by
      calc _ ≤ ∫ w, (2 * (∑ i ∈ I, c i * f i w) ^ 2 + 2 * (∑ i ∈ I', c' i * f' i w) ^ 2) ∂P := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((b1.1.const_mul 2).add (b2.1.const_mul 2)) (ae_of_all _ fun w => ?_)
            exact add_sq_le.trans_eq (mul_add _ _ _)
        _ = 2 * ∫ w, (∑ i ∈ I, c i * f i w) ^ 2 ∂P + 2 * ∫ w, (∑ i ∈ I', c' i * f' i w) ^ 2 ∂P := by
            rw [integral_add (b1.1.const_mul 2) (b2.1.const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left b1.2 zero_le_two) (mul_le_mul_of_nonneg_left b2.2 zero_le_two)
        _ = _ := by ring
    calc _ ≤ √(2 * ((I.card : ℝ) ^ 2 * a ^ 2 * B + (I'.card : ℝ) ^ 2 * a ^ 2 * B) * d ^ 2) := Real.sqrt_le_sqrt tot
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd]
  · filter_upwards [hM] with w hw
    have b1 : |∑ i ∈ I, c i * f i w| ≤ I.card * (a * d * M) := by
      rw [← nsmul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_)
      rw [abs_mul]
      exact mul_le_mul (hc i hi) (hw.1 i hi) (abs_nonneg _) ad
    have b2 : |∑ i ∈ I', c' i * f' i w| ≤ I'.card * (a * d * M) := by
      rw [← nsmul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_)
      rw [abs_mul]
      exact mul_le_mul (hc' i hi) (hw.2 i hi) (abs_nonneg _) ad
    calc _ ≤ I.card * (a * d * M) + I'.card * (a * d * M) := (abs_add_le _ _).trans (add_le_add b1 b2)
      _ = _ := by ring

omit hcs in
theorem ae_col_bound {Λ : D.Space} {H : Λ.Ω → ℝ} {M : ℝ} (h : ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → ∀ᵐ w ∂Λ.P, |Λ.col H α w| ≤ M) :
    ∀ᵐ w ∂Λ.P, (∀ α ∈ orders J e e' 49 49, |Λ.col H α w| ≤ M) ∧ ∀ γ ∈ (Finset.univ : Finset s.idxR), |Λ.col H γ w| ≤ M := by
  have h1 : ∀ᵐ w ∂Λ.P, ∀ α ∈ orders J e e' 49 49, |Λ.col H α w| ≤ M := (Finset.eventually_all _).2 fun α hα => h α (mem_orders.1 hα).2
  have h2 : ∀ᵐ w ∂Λ.P, ∀ γ ∈ (Finset.univ : Finset s.idxR), |Λ.col H γ w| ≤ M := (Finset.eventually_all _).2 fun γ _ => h γ (degree_of_idxR s γ)
  exact h1.and h2

/-- **l. 18125–18168, (ng:eq:tracking)**: the constant of the `L²` bound does not depend on `t` -/
theorem tracking (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (Λ : D.Space)
    (H : Λ.Ω → ℝ), IsLast Λ s cs Ccut t H →
      let d : ℝ := √(∫ w, (H w - D.Y ρ (Λ.lab w)) ^ 2 ∂Λ.P)
      √(∫ w, (Λ.f s H w - D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * H w)) ^ 2 ∂Λ.P) ≤ C * d ∧
      ∀ᵐ w ∂Λ.P, |Λ.f s H w - D.kappa * (2 - ρ) * (D.F (Λ.lab w) - ρ * H w)| ≤ cP Ccut t C * d := by
  obtain ⟨C₁, t₀, t00, h1⟩ := tracking_coefficients s hcs Ccut
  have T0 := D.top400_nonneg
  obtain ⟨C₂, C20, h2⟩ := exists_moment_bound D (K := 1 + D.top400) (by linarith)
  obtain ⟨C₃, C30, h3⟩ := exists_col_cP D
  have a0 : 0 ≤ |C₁| := abs_nonneg _
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = √(2 * (((orders J e e' 49 49).card : ℝ) ^ 2 * |C₁| ^ 2 * C₂ + ((Finset.univ : Finset s.idxR).card : ℝ) ^ 2 * |C₁| ^ 2 * C₂)) := ⟨_, rfl⟩
  have B0 : 0 ≤ B' := hB' ▸ Real.sqrt_nonneg _
  obtain ⟨C₄, C41, hC₄⟩ : Pl Ccut fun t => (((orders J e e' 49 49).card : ℝ) + ((Finset.univ : Finset s.idxR).card : ℝ)) * |C₁| * cP Ccut t C₃ := by pl
  refine ⟨B' + C₄, t₀, t00, fun t ht ρ hρ Λ H hH => ?_⟩
  intro d
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  obtain ⟨-, e2, l1, -, l3⟩ := h1 t ht ρ hρ Λ H hH
  have hL := hH.cutL_nonneg
  have mH := hH.memLp
  have le1 : C₁ * d ≤ |C₁| * d := mul_le_mul_of_nonneg_right (le_abs_self _) d0
  have mb := (h2 Λ H mH hH.norm400).1
  have q : ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → Integrable (fun w => Λ.col H α w ^ 2) Λ.P ∧ ∫ w, Λ.col H α w ^ 2 ∂Λ.P ≤ C₂ ∧ AEStronglyMeasurable (Λ.col H α) Λ.P := fun α hα =>
    ⟨(Λ.memLp_col mH hα).integrable_sq, by simpa only [sq] using (le_abs_self _).trans (mb α α hα hα), (Λ.memLp_col mH hα).aestronglyMeasurable⟩
  have fin := two_combos (P := Λ.P) (orders J e e' 49 49) (Finset.univ : Finset s.idxR) (c := fun α => (Λ.dAt (fun w => D.Y ρ (Λ.lab w)) α - Λ.dAt H α) / fact α)
    (c' := fun γ => Λ.xi s (fun w => D.Y ρ (Λ.lab w)) γ - Λ.xi s H γ) (f := Λ.col H) (f' := fun γ => Λ.col H γ) a0 d0 C20
    (fun α hα => by
      refine (abs_div_fact_le α _).trans ?_
      rw [abs_sub_comm]
      exact (l1 α (mem_orders.2 ⟨le_trans (by norm_num) (mem_orders.1 hα).1, (mem_orders.1 hα).2⟩)).trans le1)
    (fun γ _ => by rw [abs_sub_comm]; exact (l3 γ).trans le1)
    (fun α hα => q α (mem_orders.1 hα).2) (fun γ _ => q γ (degree_of_idxR s γ)) (ae_col_bound s (h3 s cs Ccut t Λ H hH))
  simp only [← tracking_identity s Λ e2, ← hB'] at fin
  refine ⟨fin.1.trans (mul_le_mul_of_nonneg_right (by linarith) d0), fin.2.mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right ?_ d0)⟩
  exact ((le_abs_self _).trans (hC₄ t hL)).trans (cP_mono hL (le_add_of_nonneg_left B0) (add_nonneg B0 (by linarith)))

end SGF.SlowText.Data
