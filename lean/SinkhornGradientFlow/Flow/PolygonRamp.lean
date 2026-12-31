module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Piecewise linear interpolation of a finite sum of increments, l. 18664–18671 -/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace SGF.Polygon

/-- the length of `[a,b] ∩ [a,u]` -/
def ramp (a b u : ℝ) : ℝ := max (min u b - a) 0

theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop

theorem ramp_of_ge {a b u : ℝ} (h : a ≤ b) (hu : b ≤ u) : ramp a b u = b - a := by
  rw [ramp, min_eq_right hu, max_eq_left (by linarith)]

theorem ramp_of_le {a b u : ℝ} (hu : u ≤ a) : ramp a b u = 0 := by
  rw [ramp, max_eq_right]; linarith [min_le_left u b]

theorem ramp_of_mem {a b u : ℝ} (h : a ≤ u) (hu : u ≤ b) : ramp a b u = u - a := by
  rw [ramp, min_eq_left hu, max_eq_left (by linarith)]

theorem ramp_nonneg (a b u : ℝ) : 0 ≤ ramp a b u := le_max_right _ _

theorem ramp_le {a b : ℝ} (u : ℝ) (h : a ≤ b) : ramp a b u ≤ b - a :=
  max_le (by linarith [min_le_right u b]) (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem intervalIntegrable_step (a b u : ℝ) (c : E) : IntervalIntegrable ((Ico a b).indicator fun _ => c) volume 0 u :=
  ((integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp) (by simp))).intervalIntegrable

theorem integral_step {a b u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (c : E) : ∫ s in (0 : ℝ)..u, (Ico a b).indicator (fun _ => c) s = ramp a b u • c := by
  rw [intervalIntegral.integral_of_le hu, setIntegral_indicator measurableSet_Ico, setIntegral_const]
  congr 1
  have e : (Ioc 0 u ∩ Ico a b : Set ℝ) =ᵐ[volume] (Ioc 0 u ∩ Ioc a b : Set ℝ) := ae_eq_set_inter .rfl Ico_ae_eq_Ioc
  rw [measureReal_congr e, Ioc_inter_Ioc, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal', ramp, max_eq_right ha]

/-- the nodes `t 0 ≤ t 1 ≤ …`; every `u < t (k+1)` lies in one of the first intervals -/
theorem exists_mem_Ico {t : ℕ → ℝ} {k : ℕ} {u : ℝ} (h0 : t 0 ≤ u) (hu : u < t (k + 1)) : ∃ j ≤ k, u ∈ Ico (t j) (t (j + 1)) := by
  classical
  have hex : ∃ j, u < t (j + 1) := ⟨k, hu⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hu, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | n
  · exact h0
  · exact not_lt.1 (Nat.find_min hex (m := n) (by omega))

variable {t : ℕ → ℝ} (ht : Monotone t)
include ht

theorem sum_ramp {k j : ℕ} (hj : j ≤ k) {u : ℝ} (hu : u ∈ Icc (t j) (t (j + 1))) (g : ℕ → E) :
    ∑ i ∈ Finset.range (k + 1), ramp (t i) (t (i + 1)) u • g i = ∑ i ∈ Finset.range j, (t (i + 1) - t i) • g i + (u - t j) • g j := by
  have h1 : ∀ i ∈ Finset.range j, ramp (t i) (t (i + 1)) u • g i = (t (i + 1) - t i) • g i := fun i hi => by
    rw [ramp_of_ge (ht (Nat.le_succ i)) ((ht (Finset.mem_range.1 hi)).trans hu.1)]
  rw [← Finset.sum_subset (Finset.range_mono (show j + 1 ≤ k + 1 by omega)) fun i _ hi => ?_, Finset.sum_range_succ, Finset.sum_congr rfl h1, ramp_of_mem hu.1 hu.2]
  rw [ramp_of_le (hu.2.trans (ht (by simpa using hi))), zero_smul]

theorem sum_step {k j : ℕ} (hj : j ≤ k) {u : ℝ} (hu : u ∈ Ico (t j) (t (j + 1))) (g : ℕ → E) :
    ∑ i ∈ Finset.range (k + 1), (Ico (t i) (t (i + 1))).indicator (fun _ => g i) u = g j := by
  rw [Finset.sum_eq_single_of_mem j (by simpa using Nat.lt_succ_of_le hj) fun i _ hi => ?_, indicator_of_mem hu]
  refine indicator_of_notMem (fun h => ?_) _
  rcases lt_or_gt_of_ne hi with h1 | h1
  · exact absurd (h.2.trans_le ((ht h1).trans hu.1)) (lt_irrefl _)
  · exact absurd (hu.2.trans_le ((ht h1).trans h.1)) (lt_irrefl _)

end SGF.Polygon
