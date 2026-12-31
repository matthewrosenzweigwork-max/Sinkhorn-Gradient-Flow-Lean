module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # A pointwise estimate by the `L¹` norm

Manuscript lines 11746-11766: if the translates of `P` lie in a space of dimension at most `n`, then
`δ |P(y₀)| ≤ n ∫_{|y - y₀| ≤ δ} |P|`. The proof here uses points that maximize a determinant (Fekete points) in place of the trace of
an operator on `L²(0, δ)`; the constant is the same. -/

public section
open MeasureTheory Set Matrix
namespace SGF

/-- interpolation at points of a compact set with fundamental functions bounded by one -/
theorem exists_fekete {κ : Type*} [Fintype κ] (φ : κ → ℝ → ℝ) (hφ : ∀ i, Continuous (φ i)) {S : Set ℝ} (hS : IsCompact S) :
    ∃ (m : ℕ) (u : Fin m → ℝ) (l : Fin m → ℝ → ℝ), m ≤ Fintype.card κ ∧ (∀ j, u j ∈ S) ∧ (∀ j, ∀ x ∈ S, |l j x| ≤ 1) ∧
      ∀ i, ∀ x ∈ S, φ i x = ∑ j, φ i (u j) * l j x := by
  let P : ℕ → Prop := fun m => ∃ (I : Fin m → κ) (u : Fin m → ℝ), (∀ j, u j ∈ S) ∧ (Matrix.of fun a b => φ (I a) (u b)).det ≠ 0
  have hP {m : ℕ} (h : P m) : m ≤ Fintype.card κ := by
    obtain ⟨I, u, -, hd⟩ := h
    have : Function.Injective I := fun a b hab => by
      by_contra hne
      exact hd (det_zero_of_row_eq hne (by funext j; simp [hab]))
    simpa using Fintype.card_le_of_injective I this
  obtain ⟨m, hm, hmax⟩ : ∃ m, P m ∧ ¬ P (m + 1) := by
    by_contra hcon
    push Not at hcon
    have hall (m : ℕ) : P m := by
      induction m with
      | zero => exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
      | succ m ih => exact hcon m ih
    have := hP (hall (Fintype.card κ + 1))
    lia
  have hmn := hP hm
  obtain ⟨I, u₀, hu₀, hd₀⟩ := hm
  let A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun u => .of fun a b => φ (I a) (u b)
  have hAc : Continuous fun u => |(A u).det| := by
    have : Continuous A := continuous_pi fun a => continuous_pi fun b => (hφ _).comp (continuous_apply b)
    exact this.matrix_det.abs
  obtain ⟨u, hu, humax⟩ := (isCompact_univ_pi fun _ : Fin m => hS).exists_isMaxOn ⟨u₀, fun j _ => hu₀ j⟩ hAc.continuousOn
  have hu' (j : Fin m) : u j ∈ S := hu j (mem_univ j)
  have hd : (A u).det ≠ 0 := abs_pos.1 ((abs_pos.2 hd₀).trans_le (humax (show u₀ ∈ _ from fun j _ => hu₀ j)))
  have hinv : Invertible (A u) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hd)
  let l : Fin m → ℝ → ℝ := fun j x => ((A u)⁻¹ *ᵥ fun a => φ (I a) x) j
  refine ⟨m, u, l, hmn, hu', fun j x hx => ?_, fun i x hx => ?_⟩
  · have h1 := congrFun (det_smul_inv_mulVec_eq_cramer (A u) (fun a => φ (I a) x) (isUnit_iff_ne_zero.2 hd)) j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (A u).updateCol j (fun a => φ (I a) x) = A (Function.update u j x) := by
      ext a b
      rcases eq_or_ne b j with rfl | hb
      · simp [A]
      · simp [A, updateCol_ne hb, Function.update_of_ne hb]
    rw [h2] at h1
    have h3 : |(A (Function.update u j x)).det| ≤ |(A u).det| := humax (show Function.update u j x ∈ _ from fun b _ => by
      rcases eq_or_ne b j with rfl | hb
      · rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne hb]; exact hu' b)
    rw [← h1, abs_mul] at h3
    exact le_of_mul_le_mul_left (h3.trans_eq (mul_one _).symm) (abs_pos.2 hd)
  · -- the bordered determinant vanishes
    have h0 : (fromBlocks (A u) (.of fun a (_ : Unit) => φ (I a) x) (.of fun (_ : Unit) b => φ i (u b)) (.of fun _ _ => φ i x)).det = 0 := by
      by_contra hne
      refine hmax ?_
      let e : Fin (m + 1) ≃ Fin m ⊕ Unit := (finSuccEquiv m).trans (Equiv.optionEquivSumPUnit _)
      refine ⟨fun a => Sum.elim I (fun _ => i) (e a), fun b => Sum.elim u (fun _ => x) (e b), fun b => ?_, ?_⟩
      · change Sum.elim u (fun _ => x) (e b) ∈ S
        rcases e b with b | b
        · exact hu' b
        · exact hx
      · have h2 : (Matrix.of fun a b => φ (Sum.elim I (fun _ => i) (e a)) (Sum.elim u (fun _ => x) (e b))) =
            (fromBlocks (A u) (.of fun a (_ : Unit) => φ (I a) x) (.of fun (_ : Unit) b => φ i (u b)) (.of fun _ _ => φ i x)).submatrix e e := by
          ext a b
          simp only [of_apply, submatrix_apply]
          rcases e a with a | a <;> rcases e b with b | b <;> rfl
        rw [h2, det_submatrix_equiv_self]
        exact hne
    rw [det_fromBlocks₁₁, mul_eq_zero, or_iff_right hd, det_unique, Matrix.sub_apply, invOf_eq_nonsing_inv, Matrix.mul_assoc, sub_eq_zero] at h0
    exact h0

/-- the pointwise estimate -/
theorem mul_abs_le_integral {κ : Type*} [Fintype κ] {P : ℝ → ℝ} (hP : Continuous P) (φ : κ → ℝ → ℝ) (hφ : ∀ i, Continuous (φ i))
    (hspan : ∀ v, ∃ c : κ → ℝ, ∀ u, P (u - v) = ∑ i, c i * φ i u) (y₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ * |P y₀| ≤ Fintype.card κ * ∫ y in (y₀ - δ)..(y₀ + δ), |P y| := by
  obtain ⟨m, u, l, hm, hu, hl, hi⟩ := exists_fekete φ hφ (isCompact_Icc (a := (0 : ℝ)) (b := δ))
  have key {v : ℝ} (hv : v ∈ Icc 0 δ) : |P y₀| ≤ ∑ j, |P (u j - (v - y₀))| := by
    obtain ⟨c, hc⟩ := hspan (v - y₀)
    have h1 : P y₀ = ∑ j, P (u j - (v - y₀)) * l j v := by
      calc P y₀ = P (v - (v - y₀)) := by congr 1; ring
        _ = ∑ i, c i * ∑ j, φ i (u j) * l j v := by rw [hc]; exact Finset.sum_congr rfl fun i _ => by rw [hi i v hv]
        _ = ∑ j, (∑ i, c i * φ i (u j)) * l j v := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [hc]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hl j v hv)
  have hc (j : Fin m) : Continuous fun v => |P (u j - (v - y₀))| := by fun_prop
  have hint : IntervalIntegrable (fun y => |P y|) volume (y₀ - δ) (y₀ + δ) := hP.abs.intervalIntegrable _ _
  have hpos : 0 ≤ ∫ y in (y₀ - δ)..(y₀ + δ), |P y| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
  calc δ * |P y₀| = ∫ _ in (0 : ℝ)..δ, |P y₀| := by simp
    _ ≤ ∫ v in (0 : ℝ)..δ, ∑ j, |P (u j - (v - y₀))| := by
        refine intervalIntegral.integral_mono_on hδ (by simp) ((continuous_finsetSum _ fun j _ => hc j).intervalIntegrable _ _) fun v hv => key hv
    _ = ∑ j, ∫ v in (0 : ℝ)..δ, |P (u j - (v - y₀))| :=
        intervalIntegral.integral_finsetSum fun j _ => (hc j).intervalIntegrable _ _
    _ ≤ ∑ _j : Fin m, ∫ y in (y₀ - δ)..(y₀ + δ), |P y| := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : ∫ v in (0 : ℝ)..δ, |P (u j - (v - y₀))| = ∫ y in (y₀ + u j - δ)..(y₀ + u j), |P y| := by
          have := intervalIntegral.integral_comp_sub_left (a := 0) (b := δ) (fun y => |P y|) (y₀ + u j)
          rw [sub_zero] at this
          rw [← this]
          refine intervalIntegral.integral_congr fun v _ => ?_
          congr 2; ring
        rw [h1]
        have := hu j
        exact intervalIntegral.integral_mono_interval (by linarith [this.1]) (by linarith) (by linarith [this.2])
          (.of_forall fun _ => abs_nonneg _) hint
    _ = m * ∫ y in (y₀ - δ)..(y₀ + δ), |P y| := by simp
    _ ≤ _ := by gcongr

end SGF
