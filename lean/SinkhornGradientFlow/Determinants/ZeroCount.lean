/-
One lemma of this file, `exists_zeros_deriv`, is adapted from Tau Ceti and carries its own notice below. The rest of the
file was written for this project, and that notice does not apply to it.
-/
module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Finset.Defs
import TauCeti.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-!
# Zeros of exponential polynomials, counted with multiplicity

The count at l. 11640–11660 of the manuscript: a sum `∑ p i (t) exp (b i t)` with distinct real
exponents and total `∑ (1 + deg p i)`, over the nonzero `p i`, at most `d` vanishes identically if
it has zeros of total multiplicity at least `d`.
-/

open Finset Polynomial

namespace SGF

/-
The following lemma only:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file lean/third_party/TauCeti/LICENSE.
Authors: The Tau Ceti contributors

Adapted from the private lemma `exists_zeros_iteratedDerivWithin_succ` of
`TauCeti/Analysis/Calculus/LocalExtr/Rolle.lean` at commit
8da081f38942c3b2b4930ac863f772106d6ef9d8 (the pin). Changed: stated on
the whole line, for one derivative of a continuous function, with `iteratedDeriv`.
-/
theorem exists_zeros_deriv {g : ℝ → ℝ} (hc : Continuous g) {T : ℕ} {Z : Finset ℝ} {μ : ℝ → ℕ}
    (hsum : ∑ x ∈ Z, μ x = T + 1) (hzero : ∀ x ∈ Z, ∀ j < μ x, iteratedDeriv j g x = 0) :
    ∃ (Z' : Finset ℝ) (μ' : ℝ → ℕ), ∑ x ∈ Z', μ' x = T ∧
      ∀ x ∈ Z', ∀ j < μ' x, iteratedDeriv j (deriv g) x = 0 := by
  classical
  wlog hμ : ∀ x ∈ Z, 0 < μ x generalizing Z
  · refine this (Z := {x ∈ Z | 0 < μ x}) ?_
      (fun x hx ↦ hzero x (mem_filter.mp hx).1) fun x hx ↦ (mem_filter.mp hx).2
    rwa [sum_filter_of_ne fun _ _ h ↦ Nat.pos_of_ne_zero h]
  have hne : Z.Nonempty := nonempty_of_sum_ne_zero (by rw [hsum]; exact T.succ_ne_zero)
  obtain ⟨Z₁, hcard, hderiv, -, hsep⟩ := TauCeti.exists_finset_deriv_eq_zero hne
    hc.continuousOn fun x hx ↦ by simpa using hzero x hx 0 (hμ x hx)
  have hdisj : Disjoint Z₁ Z := Finset.sdiff_eq_self_iff_disjoint.mp <|
    eq_of_subset_of_card_le sdiff_subset <| by
      have := card_le_sdiff_of_interleaved (s := Z) fun x hx y hy hxy _ ↦ hsep x hx y hy hxy
      omega
  have hnotZ₁ (x) (hx : x ∈ Z) : x ∉ Z₁ := fun h ↦ disjoint_left.mp hdisj h hx
  refine ⟨Z₁ ∪ {x ∈ Z | 1 < μ x}, fun x ↦ if x ∈ Z₁ then 1 else μ x - 1, ?_, ?_⟩
  · dsimp only
    rw [sum_union (hdisj.mono_right (filter_subset _ _))]
    have h₁ : ∑ x ∈ Z₁, (if x ∈ Z₁ then 1 else μ x - 1) = #Z₁ := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun x hx ↦ by simp [hx]
    have h₂ : ∑ x ∈ {x ∈ Z | 1 < μ x}, (if x ∈ Z₁ then 1 else μ x - 1) =
        ∑ x ∈ Z, (μ x - 1) := by
      rw [← sum_filter_of_ne (s := Z) (p := fun x ↦ 1 < μ x) fun x _ h ↦ by omega]
      exact sum_congr rfl fun x hx ↦ by simp [hnotZ₁ x (mem_filter.mp hx).1]
    have h₃ : ∑ x ∈ Z, (μ x - 1) + #Z = T + 1 := by
      rw [← hsum, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hμ x hx)
    omega
  · intro x hx j hj
    dsimp only at hj
    split_ifs at hj with h
    · obtain rfl : j = 0 := by omega
      simpa using hderiv x h
    · rw [← iteratedDeriv_succ']
      exact hzero x (mem_filter.mp ((mem_union.mp hx).resolve_left h)).1 _ (by omega)

/-- `1 + deg p`, or `0` for the zero polynomial. -/
noncomputable def polyWeight (p : ℝ[X]) : ℕ := if p = 0 then 0 else p.natDegree + 1

theorem polyWeight_le_iff {p : ℝ[X]} {d : ℕ} : polyWeight p ≤ d ↔ p = 0 ∨ p.natDegree < d := by
  unfold polyWeight
  split_ifs with h <;> simp [h]

theorem polyWeight_derivative_lt {p : ℝ[X]} (hp : p ≠ 0) :
    polyWeight (derivative p) < polyWeight p := by
  have h1 : polyWeight p = p.natDegree + 1 := by simp [polyWeight, hp]
  rw [h1, Nat.lt_succ_iff, polyWeight_le_iff]
  rcases eq_or_ne p.natDegree 0 with h | h
  · left; rw [eq_C_of_natDegree_eq_zero h, derivative_C]
  · exact .inr (natDegree_derivative_lt h)

theorem polyWeight_add_le (p : ℝ[X]) (b : ℝ) :
    polyWeight (derivative p + C b * p) ≤ polyWeight p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have h1 : polyWeight p = p.natDegree + 1 := by simp [polyWeight, hp]
  rw [h1, polyWeight_le_iff]
  refine .inr (Nat.lt_succ_iff.2 ((natDegree_add_le _ _).trans (max_le ?_ ?_)))
  · exact (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  · exact natDegree_C_mul_le b p

theorem eq_zero_of_derivative_add {p : ℝ[X]} {b : ℝ} (hb : b ≠ 0)
    (h : derivative p + C b * p = 0) : p = 0 := by
  by_contra hp
  have h1 := congrArg (fun q => q.coeff p.natDegree) h
  simp only [coeff_add, coeff_C_mul, coeff_zero, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree), zero_mul, zero_add] at h1
  exact (mul_ne_zero hb (leadingCoeff_ne_zero.2 hp)) h1

theorem contDiff_expPoly {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (b : ι → ℝ) (N : ℕ) :
    ContDiff ℝ N fun t => ∑ i ∈ s, (p i).eval t * Real.exp (b i * t) := by
  refine ContDiff.sum fun i _ => ?_
  have : ContDiff ℝ N fun t => (p i).eval t := by
    simpa using (p i).contDiff_aeval (𝕜 := ℝ) N
  fun_prop

public section

/-- **Zeros of exponential polynomials.** If the exponents are distinct, the total of `1 + deg p i`
over the nonzero coefficients is at most `d`, and the sum has zeros of total multiplicity `T ≥ d`,
then every coefficient is zero. The hypothesis on the degrees is stated through bounds `d i`. -/
theorem expPoly_eq_zero {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} {b : ι → ℝ}
    (hb : Set.InjOn b s) {d : ι → ℕ} (hp : ∀ i ∈ s, p i = 0 ∨ (p i).natDegree < d i)
    {Z : Finset ℝ} {μ : ℝ → ℕ} (hd : ∑ i ∈ s, d i ≤ ∑ x ∈ Z, μ x)
    (hzero : ∀ x ∈ Z, ∀ j < μ x,
      iteratedDeriv j (fun t => ∑ i ∈ s, (p i).eval t * Real.exp (b i * t)) x = 0) :
    ∀ i ∈ s, p i = 0 := by
  classical
  have key : ∀ (T : ℕ) (p : ι → ℝ[X]) (b : ι → ℝ), Set.InjOn b s →
      ∑ i ∈ s, polyWeight (p i) ≤ T → ∀ (Z : Finset ℝ) (μ : ℝ → ℕ), ∑ x ∈ Z, μ x = T →
      (∀ x ∈ Z, ∀ j < μ x,
        iteratedDeriv j (fun t => ∑ i ∈ s, (p i).eval t * Real.exp (b i * t)) x = 0) →
      ∀ i ∈ s, p i = 0 := by
    intro T
    induction T with
    | zero =>
      intro p b _ hw _ _ _ _ i hi
      have := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hw)) i hi
      simpa using polyWeight_le_iff.1 this.le
    | succ T ih =>
      intro p b hb hw Z μ hsum hzero
      by_contra! hne
      obtain ⟨i₀, hi₀, hp₀⟩ := hne
      set f : ℝ → ℝ := fun t => ∑ i ∈ s, (p i).eval t * Real.exp (b i * t) with hf
      set g : ℝ → ℝ := fun t => Real.exp (-b i₀ * t) * f t with hg
      set q : ι → ℝ[X] := fun i => derivative (p i) + C (b i - b i₀) * p i with hq
      have hfs (N : ℕ) : ContDiff ℝ N f := contDiff_expPoly s p b N
      have hes (N : ℕ) : ContDiff ℝ N fun t => Real.exp (-b i₀ * t) := by fun_prop
      have hgz : ∀ x ∈ Z, ∀ j < μ x, iteratedDeriv j g x = 0 := by
        intro x hx j hj
        rw [hg, iteratedDeriv_fun_mul (hes j).contDiffAt (hfs j).contDiffAt]
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [hzero x hx (j - l) (by omega), mul_zero]
      have hgd : deriv g = fun t => ∑ i ∈ s, (q i).eval t * Real.exp ((b i - b i₀) * t) := by
        funext t
        have h1 : g = fun t => ∑ i ∈ s, (p i).eval t * Real.exp ((b i - b i₀) * t) := by
          funext t
          rw [hg, hf]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
        rw [h1]
        refine (HasDerivAt.fun_sum fun i _ => ?_).deriv
        have h2 := ((p i).hasDerivAt t).mul
          (((hasDerivAt_id t).const_mul (b i - b i₀)).exp)
        refine h2.congr_deriv ?_
        simp only [hq, eval_add, eval_mul, eval_C, id]
        ring
      have hgc : Continuous g := (hes 0).continuous.mul (hfs 0).continuous
      obtain ⟨Z', μ', hsum', hz'⟩ := exists_zeros_deriv hgc hsum hgz
      rw [hgd] at hz'
      have hq₀ : q i₀ = derivative (p i₀) := by simp [hq]
      have hw' : ∑ i ∈ s, polyWeight (q i) ≤ T := by
        have : ∑ i ∈ s, polyWeight (q i) < ∑ i ∈ s, polyWeight (p i) :=
          Finset.sum_lt_sum (fun i _ => polyWeight_add_le _ _)
            ⟨i₀, hi₀, by rw [hq₀]; exact polyWeight_derivative_lt hp₀⟩
        omega
      have hq0 := ih q (fun i => b i - b i₀)
        (fun i hi j hj hij => hb hi hj (sub_left_injective hij)) hw' Z' μ' hsum' hz'
      have hpi : ∀ i ∈ s, i ≠ i₀ → p i = 0 := fun i hi hne =>
        eq_zero_of_derivative_add (sub_ne_zero.2 fun h => hne (hb hi hi₀ h)) (hq0 i hi)
      have hc : p i₀ = C ((p i₀).coeff 0) :=
        eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 (hq₀ ▸ hq0 i₀ hi₀))
      obtain ⟨x, hx, hμx⟩ : ∃ x ∈ Z, 0 < μ x := by
        by_contra! h
        rw [Finset.sum_eq_zero fun x hx => Nat.le_zero.1 (h x hx)] at hsum
        omega
      have h0 := hzero x hx 0 hμx
      rw [iteratedDeriv_zero, hf] at h0
      simp only at h0
      rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne => by simp [hpi i hi hne], hc,
        eval_C] at h0
      have h0 := (mul_eq_zero.1 h0).resolve_right (Real.exp_ne_zero _)
      rw [h0, C_0] at hc
      exact hp₀ hc
  exact key _ p b hb ((Finset.sum_le_sum fun i hi => polyWeight_le_iff.2 (hp i hi)).trans hd) Z μ
    rfl hzero

end

end SGF
