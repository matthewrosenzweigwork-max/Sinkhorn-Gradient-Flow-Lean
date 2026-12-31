module
public import SinkhornGradientFlow.Functional.Lojasiewicz.Monomial
public import Mathlib.Analysis.Analytic.Order
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.Analysis.Polynomial.Order

/-!
# The blow-up step

Let `P = t ^ d + ∑ (x ^ γ) ^ (d - i) c i (x) t ^ i` without a term of degree `d - 1`, where some
`c i` does not vanish at `0`. After finitely many blow-ups of `{x i = 0, t = 0}` the function `P`
is a monomial times a function of order less than `d` in the last variable. Preparation for the
Lojasiewicz gradient inequality used at l. 8270 of the manuscript.
-/

public section

open Filter Topology Set TauCeti

namespace SGF.Lojasiewicz

/-- The lower coefficients of `P (t + a)`. -/
theorem translateCoeff_formula {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (i : Fin n) :
    Polynomial.translateCoeff a c i = a ^ (n - (i : ℕ)) * (n.choose i : ℝ) +
      ∑ k : Fin n, c k * (a ^ ((k : ℕ) - (i : ℕ)) * ((k : ℕ).choose i : ℝ)) := by
  have h : Polynomial.monicOfCoeff c =
      Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) := by
    refine Polynomial.funext fun z => ?_
    simp [Polynomial.eval_monicOfCoeff, Polynomial.eval_finsetSum]
  rw [Polynomial.translateCoeff_apply, h, map_add, map_sum, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  simp [Polynomial.taylor_mul, Polynomial.coeff_X_add_C_pow, Polynomial.taylor_pow]

theorem translateCoeff_last {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) + 1 = n) :
    Polynomial.translateCoeff a c i = n * a + c i := by
  rw [translateCoeff_formula, Finset.sum_eq_single i]
  · have h1 : n - (i : ℕ) = 1 := by omega
    have h2 : n.choose i = n := by
      obtain ⟨i, hi'⟩ := i
      simp only at hi; subst hi; simp
    rw [h1, h2]; simp; ring
  · intro k _ hk
    have : (k : ℕ) < i := by
      have := k.2; have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
      omega
    simp [Nat.choose_eq_zero_of_lt this]
  · simp

/-- A polynomial `X ^ d + ∑ k i X ^ i` without a term of degree `d - 1` has at `a` a root of
multiplicity less than `d`, unless it is `X ^ d` and `a = 0`. -/
theorem exists_order_lt {d : ℕ} (hd : 0 < d) (k : Fin d → ℝ)
    (hk : ∀ i : Fin d, (i : ℕ) + 1 = d → k i = 0) {a : ℝ} (h : a ≠ 0 ∨ ∃ i, k i ≠ 0)
    {C : ℝ} (hC : C ≠ 0) :
    ∃ d' < d, analyticOrderAt
      (fun s : ℝ => C * ((a + s) ^ d + ∑ i : Fin d, k i * (a + s) ^ (i : ℕ))) 0 = (d' : ℕ∞) := by
  set P := Polynomial.C C * Polynomial.monicOfCoeff (Polynomial.translateCoeff a k) with hP
  have hP0 : P ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 hC) (Polynomial.monic_monicOfCoeff _).ne_zero
  have h1 : (fun s : ℝ => C * ((a + s) ^ d + ∑ i : Fin d, k i * (a + s) ^ (i : ℕ))) =
      fun s => P.eval s := by
    funext s
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_monicOfCoeff_translateCoeff,
      Polynomial.eval_monicOfCoeff, add_comm s a]
  obtain ⟨j, hj⟩ : ∃ j, Polynomial.translateCoeff a k j ≠ 0 := by
    by_contra hc
    push Not at hc
    have h2 := translateCoeff_last a k ⟨d - 1, by omega⟩ (by simp; omega)
    rw [hc, hk _ (by simp; omega), add_zero] at h2
    have ha : a = 0 := by
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact absurd (Nat.cast_eq_zero.1 h) (by omega)
      · exact h
    subst ha
    rw [Polynomial.translateCoeff_zero] at hc
    exact h.elim (fun h => h rfl) fun ⟨i, hi⟩ => hi (hc i)
  refine ⟨P.rootMultiplicity 0, ?_, ?_⟩
  · rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
    refine (Polynomial.natTrailingDegree_le_of_ne_zero (n := (j : ℕ)) ?_).trans_lt j.2
    rw [hP, Polynomial.coeff_C_mul, Polynomial.coeff_monicOfCoeff]
    exact mul_ne_zero hC hj
  · rw [h1]
    exact Polynomial.analyticOrderAt_eval hP0 0

variable {ι : Type*} [Fintype ι]

theorem mon_update_mul [DecidableEq ι] (α : ι → ℕ) (x : ι → ℝ) (i : ι) (s : ℝ) :
    mon α (Function.update x i (x i * s)) = mon α x * s ^ α i := by
  simp only [mon]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => x j ^ α j) (Finset.mem_univ i)]
  rw [Function.update_self, mul_pow, Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- The hypothesis of the induction on the order in the last variable. -/
@[expose] def UnifBelow (ι : Type*) [Fintype ι] (d : ℕ) : Prop :=
  ∀ d' < d, ∀ (α : ι → ℕ) (g : (ι → ℝ) × ℝ → ℝ), AnalyticAt ℝ g 0 →
    analyticOrderAt (fun t : ℝ => g (0, t)) 0 = (d' : ℕ∞) → Unif (Mono₂ (ι := ι)) fun p => mon α p.1 * g p

theorem unif_blow {d : ℕ} (hd : 0 < d) (hV : UnifBelow ι d) {c : Fin d → (ι → ℝ) → ℝ}
    (hc : ∀ i, AnalyticAt ℝ (c i) 0) (hlast : ∀ i : Fin d, (i : ℕ) + 1 = d → c i 0 = 0)
    (hne : ∃ i, c i 0 ≠ 0) (γ : ι → ℕ) (hγ : γ ≠ 0) (α : ι → ℕ) {u : (ι → ℝ) × ℝ → ℝ}
    (hu : AnalyticAt ℝ u 0) (hu0 : u 0 ≠ 0) :
    Unif (Mono₂ (ι := ι)) fun p => mon α p.1 *
      (u p * (p.2 ^ d + ∑ i : Fin d, mon γ p.1 ^ (d - (i : ℕ)) * c i p.1 * p.2 ^ (i : ℕ))) := by
  classical
  induction hn : ∑ i, γ i using Nat.strong_induction_on generalizing γ α u with
  | _ n ih =>
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
  obtain ⟨γ', rfl⟩ := exists_eq_single_add hi
  have hγs (x : ι → ℝ) : mon (Pi.single i 1 + γ') x = x i * mon γ' x := by
    rw [mon_add, mon_single, pow_one]
  have hfst (p : (ι → ℝ) × ℝ) : AnalyticAt ℝ (Prod.fst : (ι → ℝ) × ℝ → ι → ℝ) p := analyticAt_fst
  refine (covers_blow i).trans_unif ?_
  rintro _ (rfl | ⟨a, rfl⟩)
  · -- the chart `x i = t s`
    refine ⟨{id}, covers_id, ?_⟩
    rintro _ rfl
    set b : ℕ := (Pi.single i 1 + γ' : ι → ℕ) i with hb
    have hb0 : b ≠ 0 := by simp [hb]
    have hB0 : blowB i (0 : (ι → ℝ) × ℝ) = 0 := Prod.ext (by simp [blowB]) (by simp [blowB])
    set R : (ι → ℝ) × ℝ → ℝ := fun p => 1 + ∑ j : Fin d,
      (mon γ' p.1 * p.2 ^ b) ^ (d - (j : ℕ)) * c j (blowB i p).1 with hR
    have hRa : AnalyticAt ℝ R 0 := by
      refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
      refine AnalyticAt.mul (AnalyticAt.pow (AnalyticAt.mul ?_ (analyticAt_snd.pow b)) _) ?_
      · exact (analyticAt_mon γ' _).comp (hfst 0)
      · exact AnalyticAt.comp_of_eq (hc j) ((hfst _).comp (analyticAt_blowB i 0))
          (by simp [hB0])
    have hR0 : R 0 = 1 := by
      simp only [hR, Prod.snd_zero, zero_pow hb0, mul_zero]
      rw [Finset.sum_eq_zero fun j _ => ?_, add_zero]
      rw [zero_pow (by have := j.2; omega), zero_mul]
    refine ⟨α + Pi.single i d, α i, fun p => u (blowB i p) * R p,
      (hu.comp_of_eq (analyticAt_blowB i 0) hB0).mul hRa, ?_, .of_forall fun p => ?_⟩
    · simp only [hB0, hR0, mul_one]; exact hu0
    · obtain ⟨x, s⟩ := p
      simp only [Function.comp_apply, id_eq, hR]
      have e1 : (blowB i (x, s)).2 = x i := rfl
      have e2 (β : ι → ℕ) : mon β (blowB i (x, s)).1 = mon β x * s ^ β i := mon_update_mul β x i s
      rw [e1, e2, e2, ← hb, hγs, mon_add, mon_single]
      have e3 : x i ^ d + ∑ j : Fin d, (x i * mon γ' x * s ^ b) ^ (d - (j : ℕ)) *
          c j (blowB i (x, s)).1 * x i ^ (j : ℕ) = x i ^ d * (1 + ∑ j : Fin d,
            (mon γ' x * s ^ b) ^ (d - (j : ℕ)) * c j (blowB i (x, s)).1) := by
        rw [mul_add, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have : x i ^ d = x i ^ (d - (j : ℕ)) * x i ^ (j : ℕ) := by
          rw [← pow_add]; congr 1; have := j.2; omega
        rw [this, mul_assoc (x i), mul_pow (x i)]
        ring
      rw [e3]
      ring
  · -- the charts `t = x i (a + s)`
    have hA0 : blowA i a (0 : (ι → ℝ) × ℝ) = 0 := by simp [blowA]
    have huA : AnalyticAt ℝ (fun p => u (blowA i a p)) 0 :=
      hu.comp_of_eq (analyticAt_blowA i a 0) hA0
    have hform : (fun p => mon α p.1 * (u p * (p.2 ^ d + ∑ j : Fin d,
        mon (Pi.single i 1 + γ') p.1 ^ (d - (j : ℕ)) * c j p.1 * p.2 ^ (j : ℕ)))) ∘ blowA i a =
        fun p => mon (α + Pi.single i d) p.1 * (u (blowA i a p) * ((a + p.2) ^ d +
          ∑ j : Fin d, mon γ' p.1 ^ (d - (j : ℕ)) * c j p.1 * (a + p.2) ^ (j : ℕ))) := by
      funext p
      obtain ⟨x, s⟩ := p
      simp only [Function.comp_apply]
      have e1 : (blowA i a (x, s)).1 = x := rfl
      have e2 : (blowA i a (x, s)).2 = x i * (a + s) := rfl
      rw [e1, e2, hγs, mon_add, mon_single]
      have e3 : (x i * (a + s)) ^ d + ∑ j : Fin d, (x i * mon γ' x) ^ (d - (j : ℕ)) *
          c j x * (x i * (a + s)) ^ (j : ℕ) = x i ^ d * ((a + s) ^ d + ∑ j : Fin d,
            mon γ' x ^ (d - (j : ℕ)) * c j x * (a + s) ^ (j : ℕ)) := by
        rw [mul_add (x i ^ d), mul_pow (x i) (a + s), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have : x i ^ d = x i ^ (d - (j : ℕ)) * x i ^ (j : ℕ) := by
          rw [← pow_add]; congr 1; have := j.2; omega
        rw [this, mul_pow (x i), mul_pow (x i)]
        ring
      rw [e3]
      ring
    rw [hform]
    by_cases hcase : a = 0 ∧ γ' ≠ 0
    · obtain ⟨rfl, hγ'⟩ := hcase
      simp only [zero_add]
      refine ih (∑ j, γ' j) ?_ γ' hγ' _ huA (by rw [hA0]; exact hu0) rfl
      rw [← hn]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_pi_single' i 1 Finset.univ]
      simp
    · set k : Fin d → ℝ := fun j => mon γ' (0 : ι → ℝ) ^ (d - (j : ℕ)) * c j 0 with hk
      obtain ⟨d', hd', hord⟩ := exists_order_lt hd k
        (fun j hj => by simp [hk, hlast j hj]) (a := a) (by
          by_cases ha : a = 0
          · right
            have hγ' : γ' = 0 := by by_contra h; exact hcase ⟨ha, h⟩
            obtain ⟨j, hj⟩ := hne
            exact ⟨j, by simpa [hk, hγ'] using hj⟩
          · exact Or.inl ha) hu0
      refine hV d' hd' _ _ ?_ ?_
      · refine huA.mul (((analyticAt_const.add analyticAt_snd).pow d).add
          (Finset.analyticAt_fun_sum _ fun j _ => ?_))
        exact ((((analyticAt_mon γ' _).comp (hfst 0)).pow _).mul ((hc j).comp_of_eq (hfst 0) rfl)).mul
          ((analyticAt_const.add analyticAt_snd).pow _)
      · rw [← hord]
        congr 1
        funext s
        have : blowA i a ((0 : ι → ℝ), s) = 0 := by simp [blowA]
        simp only [this, hk]

end SGF.Lojasiewicz
