module

public import SinkhornGradientFlow.Slow.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Proposition C.11: rules for the factors `𝒫 = C(1+L)^C` -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

theorem cP_nonneg {Ccut t C : ℝ} (hL : 0 ≤ EndText.cutL Ccut t) (hC : 0 ≤ C) : 0 ≤ cP Ccut t C := mul_nonneg hC (Real.rpow_nonneg (by linarith) _)

theorem cP_mono {Ccut t C C' : ℝ} (hL : 0 ≤ EndText.cutL Ccut t) (h : C ≤ C') (h0 : 0 ≤ C') : cP Ccut t C ≤ cP Ccut t C' :=
  (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by linarith) _)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) h) h0)

theorem le_cP {Ccut t C : ℝ} (hL : 0 ≤ EndText.cutL Ccut t) (hC : 0 ≤ C) : C ≤ cP Ccut t C :=
  le_mul_of_one_le_right hC (Real.one_le_rpow (by linarith) hC)

/-- a function of `t` bounded by some `𝒫` -/
@[expose] def Pl (Ccut : ℝ) (f : ℝ → ℝ) : Prop := ∃ C ≥ 1, ∀ t, 0 ≤ EndText.cutL Ccut t → |f t| ≤ cP Ccut t C

namespace Pl

variable {Ccut : ℝ} {f g : ℝ → ℝ}

theorem const (K : ℝ) : Pl Ccut fun _ => K :=
  ⟨max 1 |K|, le_max_left _ _, fun _ hL => (le_max_right _ _).trans (le_cP hL (zero_le_one.trans (le_max_left _ _)))⟩

theorem self (C : ℝ) : Pl Ccut fun t => cP Ccut t C := by
  refine ⟨max 1 |C|, le_max_left _ _, fun t hL => ?_⟩
  have h0 : 0 ≤ max 1 |C| := zero_le_one.trans (le_max_left _ _)
  change |C * _| ≤ _
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + EndText.cutL Ccut t by linarith) C)]
  exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_abs_self C).trans (le_max_right _ _))) (Real.rpow_nonneg (by linarith) _) h0

theorem cut : Pl Ccut fun t => EndText.cutL Ccut t :=
  ⟨1, le_rfl, fun t hL => by rw [abs_of_nonneg hL, cP, one_mul, Real.rpow_one]; linarith⟩

theorem add (hf : Pl Ccut f) (hg : Pl Ccut g) : Pl Ccut fun t => f t + g t := by
  obtain ⟨C, C1, hC⟩ := hf
  obtain ⟨C', C1', hC'⟩ := hg
  refine ⟨C + C', by linarith, fun t hL => (abs_add_le _ _).trans ((add_le_add (hC t hL) (hC' t hL)).trans ?_)⟩
  rw [cP, cP, cP, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by linarith))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by linarith))

theorem mul (hf : Pl Ccut f) (hg : Pl Ccut g) : Pl Ccut fun t => f t * g t := by
  obtain ⟨C, C1, hC⟩ := hf
  obtain ⟨C', C1', hC'⟩ := hg
  refine ⟨C * C' + C + C', by nlinarith, fun t hL => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hC t hL) (hC' t hL) (abs_nonneg _) ((abs_nonneg _).trans (hC t hL))).trans ?_
  have p : 0 < 1 + EndText.cutL Ccut t := by linarith
  calc _ = C * C' * (1 + EndText.cutL Ccut t) ^ (C + C') := by rw [cP, cP, Real.rpow_add p]; ring
    _ ≤ (C * C' + C + C') * (1 + EndText.cutL Ccut t) ^ (C * C' + C + C') :=
      mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)) (Real.rpow_nonneg p.le _) (by nlinarith)

theorem pow (hf : Pl Ccut f) (n : ℕ) : Pl Ccut fun t => f t ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {A : Type*} (I : Finset A) {f : A → ℝ → ℝ} (h : ∀ α, Pl Ccut (f α)) : Pl Ccut fun t => ∑ α ∈ I, f α t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const 0
  | insert α I hα ih => simpa only [Finset.sum_insert hα] using (h α).add ih

theorem mono (hf : Pl Ccut f) (h : ∀ t, 0 ≤ EndText.cutL Ccut t → |g t| ≤ |f t|) : Pl Ccut g := by
  obtain ⟨C, C1, hC⟩ := hf
  exact ⟨C, C1, fun t hL => (h t hL).trans (hC t hL)⟩

theorem rpow_one_add (s : ℝ) : Pl Ccut fun t => (1 + EndText.cutL Ccut t) ^ s := by
  refine ⟨max 1 s, le_max_left _ _, fun t hL => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _), cP]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)).trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))

end Pl

/-- closes goals `Pl Ccut (fun t => …)` for polynomial expressions in factors `𝒫`, constants and `L` -/
macro "pl" : tactic => `(tactic| repeat' first | exact Pl.const _ | exact Pl.self _ | exact Pl.cut | exact Pl.rpow_one_add _ | apply Pl.sum | apply Pl.mul | apply Pl.add | apply Pl.pow | intro _)

/-- `𝒫 t^s` is small -/
theorem cP_small (Ccut C : ℝ) {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : 0 < K) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, 0 ≤ EndText.cutL Ccut t → cP Ccut t C * t ^ s ≤ K := by
  set c := |C| + 1 with hc
  have c0 : 0 < c := by positivity
  have r0 : 0 < s / c := div_pos hs c0
  -- `(1+L) t^r → 0`
  have h1 : Tendsto (fun t : ℝ => (1 + EndText.cutL Ccut t) * t ^ (s / c)) (𝓝[>] 0) (𝓝 0) := by
    have l1 : Tendsto (fun t : ℝ => t ^ (s / c)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) (s / c) (.inr r0.le)).tendsto
      rw [Real.zero_rpow r0.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t : ℝ => √(-(Real.log t * t ^ (2 * (s / c))))) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_log_mul_rpow_nhdsGT_zero (show 0 < 2 * (s / c) by positivity)).neg.sqrt
      simpa using this
    have l3 := l1.add (l2.const_mul Ccut)
    rw [mul_zero, add_zero] at l3
    refine l3.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have e : √(-(Real.log t * t ^ (2 * (s / c)))) = √(Real.log (1 / t)) * t ^ (s / c) := by
      rw [one_div, Real.log_inv, ← neg_mul, Real.sqrt_mul (neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2.le)), mul_comm 2, Real.rpow_mul ht.1.le, Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg ht.1.le _)]
    rw [e, EndText.cutL]
    ring
  have h2 : Tendsto (fun t : ℝ => c * ((1 + EndText.cutL Ccut t) * t ^ (s / c)) ^ c) (𝓝[>] 0) (𝓝 0) := by
    have := (h1.rpow_const (.inr c0.le)).const_mul c
    rwa [Real.zero_rpow c0.ne', mul_zero] at this
  obtain ⟨t₀, t₀0, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2.eventually_le_const hK)
  refine ⟨t₀, t₀0, fun t ht hL => le_trans ?_ (h3 ht)⟩
  have p : 0 ≤ 1 + EndText.cutL Ccut t := by linarith
  rw [Real.mul_rpow p (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le, div_mul_cancel₀ _ c0.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cP_mono hL ((le_abs_self C).trans (by linarith)) c0.le) (Real.rpow_nonneg ht.1.le _)

theorem cP_small_nat (Ccut C : ℝ) {n : ℕ} (hn : n ≠ 0) {K : ℝ} (hK : 0 < K) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, 0 ≤ EndText.cutL Ccut t → cP Ccut t C * t ^ n ≤ K := by
  obtain ⟨t₀, h0, h⟩ := cP_small Ccut C (s := n) (by exact_mod_cast Nat.pos_of_ne_zero hn) hK
  exact ⟨t₀, h0, fun t ht hL => by have := h t ht hL; rwa [Real.rpow_natCast] at this⟩

theorem Pl.small {Ccut : ℝ} {f : ℝ → ℝ} (hf : Pl Ccut f) {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : 0 < K) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, 0 ≤ EndText.cutL Ccut t → |f t| * t ^ s ≤ K := by
  obtain ⟨C, C1, hC⟩ := hf
  obtain ⟨t₀, h0, h⟩ := cP_small Ccut C hs hK
  exact ⟨t₀, h0, fun t ht hL => (mul_le_mul_of_nonneg_right (hC t hL) (Real.rpow_nonneg ht.1.le _)).trans (h t ht hL)⟩

theorem Pl.small_nat {Ccut : ℝ} {f : ℝ → ℝ} (hf : Pl Ccut f) {n : ℕ} (hn : n ≠ 0) {K : ℝ} (hK : 0 < K) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, 0 ≤ EndText.cutL Ccut t → |f t| * t ^ n ≤ K := by
  obtain ⟨t₀, h0, h⟩ := hf.small (s := n) (by exact_mod_cast Nat.pos_of_ne_zero hn) hK
  exact ⟨t₀, h0, fun t ht hL => by have := h t ht hL; rwa [Real.rpow_natCast] at this⟩

end SGF.SlowText.Data
