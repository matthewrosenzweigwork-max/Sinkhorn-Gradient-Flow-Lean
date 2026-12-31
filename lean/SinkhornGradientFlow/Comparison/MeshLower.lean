module
public import SinkhornGradientFlow.Comparison.StepTail
import Mathlib.Tactic

/-! # The lower bound of the determinant ratio along the mesh

Appendix A.2 of the manuscript, `sc:Zlower`: `det K^D / det k ≥ e^{-C N log(2 + N + L)}`, for the mesh kernels, by
induction along the mesh. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF
variable {n : ℕ}

theorem one_le_log_size (N : ℕ) {L : ℝ} (hL : 2 ≤ L) : 1 ≤ Real.log (2 + N + L) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith [Real.exp_one_lt_d9]

theorem natCast_le_logSize (N : ℕ) {L : ℝ} (hL : 2 ≤ L) : (N : ℝ) ≤ logSize N L :=
  le_mul_of_one_le_right (Nat.cast_nonneg N) (one_le_log_size N hL)

theorem logSize_nonneg (N : ℕ) {L : ℝ} (hL : 2 ≤ L) : 0 ≤ logSize N L :=
  (Nat.cast_nonneg N).trans (natCast_le_logSize N hL)

/-- the bound for the second moments as long as the loss is at most `κ N log(2 + N + L)` -/
@[expose] noncomputable def momentMax (C κ : ℝ) (N : ℕ) (L : ℝ) : ℝ := 1 + 2 * (L + 1) ^ 2 + 4 * (C + κ + 6) * logSize N L

theorem momentBound_le {C κ S L : ℝ} (hC : 0 ≤ C) (N : ℕ) (hL : 2 ≤ L) (hS : S ≤ κ * logSize N L) :
    momentBound C N L S ≤ momentMax C κ N L := by
  have := mul_le_mul_of_nonneg_left (natCast_le_logSize N hL) hC
  rw [momentBound, momentMax, tailExp]
  linarith

theorem one_le_momentMax {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (N : ℕ) {L : ℝ} (hL : 2 ≤ L) : 1 ≤ momentMax C κ N L := by
  have := logSize_nonneg N hL
  have h : 0 ≤ 4 * (C + κ + 6) * logSize N L := by positivity
  rw [momentMax]; linarith [sq_nonneg (L + 1)]

theorem log_momentMax_le {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (N : ℕ) {L : ℝ} (hL : 2 ≤ L) :
    Real.log (momentMax C κ N L) ≤ Real.log (27 + 4 * C + 4 * κ) + 2 * Real.log (2 + N + L) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set P : ℝ := 2 + N + L with hP
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have h1 : logSize N L ≤ P ^ 2 := by
    rw [logSize, ← hP]
    have : Real.log P ≤ P := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : (N : ℝ) ≤ P := by rw [hP]; linarith
    calc (N : ℝ) * Real.log P ≤ P * P := mul_le_mul h2 this (Real.log_nonneg hP1) (by linarith)
      _ = P ^ 2 := by ring
  have h2 : momentMax C κ N L ≤ (27 + 4 * C + 4 * κ) * P ^ 2 := by
    rw [momentMax]
    have h3 : (L + 1) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) (by rw [hP]; linarith) 2
    have h4 : 4 * (C + κ + 6) * logSize N L ≤ 4 * (C + κ + 6) * P ^ 2 := by gcongr
    nlinarith [one_le_pow₀ (n := 2) hP1]
  calc _ ≤ Real.log ((27 + 4 * C + 4 * κ) * P ^ 2) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_momentMax hC hκ N hL)) h2
    _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num

/-- the constant of the lower bound -/
theorem exists_lossConst {C : ℝ} (hC : 1 ≤ C) : ∃ κ : ℝ, 0 ≤ κ ∧ 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ := by
  have hl : 0 ≤ Real.log (24 * C) := Real.log_nonneg (by linarith)
  refine ⟨2 * (9 * C + (27 + 4 * C) / 8 + 3 * C * Real.log (24 * C)), by positivity, ?_⟩
  set κ := 2 * (9 * C + (27 + 4 * C) / 8 + 3 * C * Real.log (24 * C)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h1 : Real.log (27 + 4 * C + 4 * κ) ≤ (27 + 4 * C + 4 * κ) / (24 * C) + Real.log (24 * C) := by
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (27 + 4 * C + 4 * κ) / (24 * C) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h2
    linarith
  have h3 : 3 * C * ((27 + 4 * C + 4 * κ) / (24 * C)) = (27 + 4 * C + 4 * κ) / 8 := by field_simp; ring
  calc _ ≤ 3 * C * (3 + ((27 + 4 * C + 4 * κ) / (24 * C) + Real.log (24 * C))) := by gcongr
    _ = 9 * C + (27 + 4 * C + 4 * κ) / 8 + 3 * C * Real.log (24 * C) := by rw [mul_add, mul_add, h3]; ring
    _ = κ := by rw [hκ]; ring

variable {C κ δ : ℝ} {t : ℕ → ℝ} (ht : IsMesh t) {d : ℕ → ℝ → ℝ} (hd : IsMeshPotential C t d) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
  (hκ0 : 0 ≤ κ) (hκ : 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) ≤ κ)
  {N : ℕ} (hn : n ≤ N) {L : ℝ} (hL : 2 ≤ L) {X Y : Fin n → ℝ} (hX : StrictMono X) (hY : StrictMono Y)
  (hXL : ∀ i, |X i| ≤ L) (hYL : ∀ i, |Y i| ≤ L) {m : ℕ} (hm : m * δ ≤ 1)
  (hsum : ∑ j ∈ Finset.range m, δ * min (momentMax C κ N L) (1 / t j) ≤ 3 * (1 + Real.log (momentMax C κ N L)))
include ht hd hC hδ hκ0 hκ hn hL hX hY hXL hYL hm hsum

/-- **the lower bound along the mesh** -/
theorem meshLog_loss_le {j : ℕ} (hj : j ≤ m) :
    meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) j X Y ≤ κ * logSize N L := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set A := momentMax C κ N L with hA
  have hA1 : 1 ≤ A := one_le_momentMax hC0 hκ0 N hL
  have hw := hd.isMeshWeight hδ
  have hterm (i : ℕ) : 0 ≤ δ * min A (1 / t i) :=
    mul_nonneg hδ (le_min (by linarith) (by have := (ht.mem i).1; positivity))
  -- the sum of the losses is small enough
  have hS (k : ℕ) (hk : k ≤ m) : C * N * ∑ i ∈ Finset.range k, δ * min A (1 / t i) ≤ κ * logSize N L := by
    have h1 : ∑ i ∈ Finset.range k, δ * min A (1 / t i) ≤ 3 * (1 + Real.log A) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun i _ _ => hterm i).trans hsum
    have hΛ := one_le_log_size N hL
    have h2 := log_momentMax_le hC0 hκ0 N hL
    have h3 : 0 ≤ Real.log (27 + 4 * C + 4 * κ) := Real.log_nonneg (by linarith)
    have h4 : 3 * (1 + Real.log A) ≤ 3 * (3 + Real.log (27 + 4 * C + 4 * κ)) * Real.log (2 + N + L) := by nlinarith
    calc _ ≤ C * N * (3 * (3 + Real.log (27 + 4 * C + 4 * κ)) * Real.log (2 + N + L)) := by gcongr; exact h1.trans h4
      _ = 3 * C * (3 + Real.log (27 + 4 * C + 4 * κ)) * logSize N L := by rw [logSize]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ (logSize_nonneg N hL)
  suffices h : ∀ k ≤ m, meshLog t (expWeight δ d) 0 X Y - meshLog t (expWeight δ d) k X Y ≤
      C * N * ∑ i ∈ Finset.range k, δ * min A (1 / t i) from (h j hj).trans (hS j hj)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ m := (Nat.le_succ k).trans hk
    have h1 := ih hk'
    have hkδ : k * δ ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hδ).trans hm
    have h2 := exp_neg_le_integral_weight ht hd hC0 hδ hn hL hX hY hXL hYL hkδ (hd.continuous k) (hd.le k) (hd.ge_sq k)
      (hd.ge_inv k) (momentBound_le hC0 N hL (h1.trans (hS k hk')))
    have h3 := meshLog_succ ht hw k hX hY
    have h4 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h2)).2 h2
    rw [Finset.sum_range_succ, mul_add]
    simp only [expWeight] at h3 h4 h1 ⊢
    linarith

end SGF
