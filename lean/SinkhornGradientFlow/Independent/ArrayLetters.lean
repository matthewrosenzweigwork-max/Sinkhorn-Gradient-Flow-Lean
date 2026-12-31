module

public import SinkhornGradientFlow.Independent.ArrayQuad

/-! # Lemma `ng:lem:code-array` (line 15969): finitely many letters with Gaussian moments

A positive relation among the cumulant vectors gives independent uniform letters whose sum has the
moments of the standard Gaussian up to order `32`. -/

@[expose] public section

open Finset PowerSeries
open scoped Nat

noncomputable section

namespace SGF.CodeArr

/-- exponential generating series of the moments of `b X_i` -/
def Mser (i : Fin 3) (b : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => b ^ n * (mz i n : ℝ) / n !

/-- exponential generating series of its cumulants -/
def Kser (i : Fin 3) (b : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => b ^ n * (cum i n : ℝ) / n !

lemma coeff_deriv_Kser (i : Fin 3) (b : ℝ) (n : ℕ) :
    coeff n (d⁄dX (Kser i b)) = b ^ (n + 1) * (cum i (n + 1) : ℝ) / n ! := by
  rw [coeff_derivative, Kser, coeff_mk, Nat.factorial_succ]
  have : (n ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma deriv_Mser (i : Fin 3) (b : ℝ) : d⁄dX (Mser i b) = d⁄dX (Kser i b) * Mser i b := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have l : coeff n (d⁄dX (Mser i b)) = b ^ (n + 1) * (mz i (n + 1) : ℝ) / n ! := by
    rw [coeff_derivative, Mser, coeff_mk, Nat.factorial_succ]
    have : (n ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [l, mz_rec]
  push_cast
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by have := mem_range.1 hj; omega
  rw [coeff_deriv_Kser, Mser, coeff_mk, Nat.cast_choose ℝ hj',
    show b ^ (n + 1) = b ^ (j + 1) * b ^ (n - j) by rw [← pow_add]; congr 1; omega]
  have h1 : (n ! : ℝ) ≠ 0 := by positivity
  have h2 : (j ! : ℝ) ≠ 0 := by positivity
  have h3 : ((n - j)! : ℝ) ≠ 0 := by positivity
  field_simp

lemma deriv_prod_Mser {Λ : Type*} (i : Λ → Fin 3) (b : Λ → ℝ) (s : Finset Λ) :
    d⁄dX (∏ r ∈ s, Mser (i r) (b r))
      = (∑ r ∈ s, d⁄dX (Kser (i r) (b r))) * ∏ r ∈ s, Mser (i r) (b r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz, ih, deriv_Mser]
    simp only [smul_eq_mul]
    ring

lemma prod_rescale_exp {Λ : Type*} (c : Λ → ℝ) (s : Finset Λ) :
    ∏ r ∈ s, rescale (c r) (PowerSeries.exp ℝ) = rescale (∑ r ∈ s, c r) (PowerSeries.exp ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rescale_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, exp_mul_exp_eq_exp_add]

lemma Mser_eq (i : Fin 3) (b : ℝ) :
    Mser i b = C (5 : ℝ)⁻¹ * ∑ x, rescale (b * fv i x) (PowerSeries.exp ℝ) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_C_mul, map_sum, Mser, coeff_mk]
  have h : ∑ x, (fv i x : ℝ) ^ n = 5 * (mz i n : ℝ) := by exact_mod_cast sum_fv i n
  simp only [coeff_rescale, coeff_exp, mul_pow, map_div₀, map_one, map_natCast]
  rw [← sum_mul, ← mul_sum, h]
  ring

/-- the coefficients of the product are the averaged powers of the sum -/
lemma coeff_prod_Mser {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (i : Λ → Fin 3) (b : Λ → ℝ) (n : ℕ) :
    (n ! : ℝ) * coeff n (∏ r, Mser (i r) (b r))
      = ((5 : ℝ) ^ Fintype.card Λ)⁻¹ * ∑ U : Λ → Fin 5, (∑ r, b r * fv (i r) (U r)) ^ n := by
  have e : ∏ r, Mser (i r) (b r)
      = C (((5 : ℝ) ^ Fintype.card Λ)⁻¹) * ∑ U : Λ → Fin 5,
          rescale (∑ r, b r * fv (i r) (U r)) (PowerSeries.exp ℝ) := by
    simp_rw [Mser_eq]
    rw [prod_mul_distrib, prod_const, card_univ, ← map_pow, inv_pow, prod_univ_sum, Fintype.piFinset_univ]
    exact congrArg _ (sum_congr rfl fun U _ => prod_rescale_exp _ _)
  rw [e, coeff_C_mul, map_sum]
  have : ∀ U : Λ → Fin 5, coeff n (rescale (∑ r, b r * fv (i r) (U r)) (PowerSeries.exp ℝ))
      = (∑ r, b r * fv (i r) (U r)) ^ n / n ! := fun U => by
    rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]
  simp_rw [this]
  rw [← sum_div]
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **the scalar quadrature** -/
theorem exists_letters : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Nonempty Λ)
    (g : Λ → Fin 5 → ℝ), ∀ n ≤ 32,
      ((5 : ℝ) ^ Fintype.card Λ)⁻¹ * ∑ U : Λ → Fin 5, (∑ r, g r (U r)) ^ n = gmom n := by
  obtain ⟨N, p, m, N0, a0, m0, rel⟩ := exists_relation
  set Λ := Σ l : Fin N, Fin (m l) × Bool with hΛ
  set i : Λ → Fin 3 := fun r => (p r.1).2 with hi
  set b : Λ → ℝ := fun r => (if r.2.2 then 1 else -1) * ((p r.1).1 : ℝ) with hb
  have ne : Nonempty Λ := ⟨⟨⟨0, N0⟩, ⟨0, m0 _⟩, true⟩⟩
  have pairs : ∀ k : ℕ, ∑ r : Λ, b r ^ k * (cum (i r) k : ℝ)
      = (1 + (-1) ^ k) * ∑ l, (m l : ℝ) * (((p l).1 : ℝ) ^ k * (cum (p l).2 k : ℝ)) := by
    intro k
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    change ∑ y : Fin (m l) × Bool, (((if y.2 then (1 : ℝ) else -1) * ((p l).1 : ℝ)) ^ k
      * (cum (p l).2 k : ℝ)) = _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, one_mul, neg_one_mul]
    rw [neg_pow ((p l).1 : ℝ)]
    ring
  set σ2 : ℝ := 2 * ∑ l, (m l : ℝ) * (((p l).1 : ℝ) ^ 2 * (cum (p l).2 2 : ℝ)) with hσ2
  have σ0 : 0 < σ2 := by
    refine mul_pos two_pos (sum_pos (fun l _ => ?_) ⟨⟨0, N0⟩, mem_univ _⟩)
    have h1 : (0 : ℝ) < m l := by exact_mod_cast m0 l
    have h2 : (0 : ℝ) < ((p l).1 : ℝ) := by exact_mod_cast a0 l
    have h3 : (0 : ℝ) < (cum (p l).2 2 : ℝ) := by exact_mod_cast var_pos _
    exact mul_pos h1 (mul_pos (pow_pos h2 2) h3)
  set P := ∏ r, Mser (i r) (b r) with hP
  set H := ∑ r, d⁄dX (Kser (i r) (b r)) with hH
  have dP : d⁄dX P = H * P := deriv_prod_Mser i b univ
  have cH : ∀ n ≤ 31, coeff n H = if n = 1 then σ2 else 0 := by
    intro n hn
    have e : coeff n H = (∑ r, b r ^ (n + 1) * (cum (i r) (n + 1) : ℝ)) / n ! := by
      rw [hH, map_sum, sum_div]
      exact sum_congr rfl fun r _ => coeff_deriv_Kser _ _ _
    rw [e, pairs]
    split_ifs with h1
    · subst h1
      rw [Nat.factorial_one, Nat.cast_one, div_one, hσ2]
      norm_num
    rcases Nat.even_or_odd n with ev | od
    · rw [(ev.add_one).neg_one_pow]; simp
    · obtain ⟨k, hk⟩ := od
      have k1 : 1 ≤ k := by omega
      have kt : k - 1 < 15 := by omega
      have e2 : n + 1 = 2 * (((⟨k - 1, kt⟩ : Fin 15) : ℕ) + 2) := by
        change n + 1 = 2 * (k - 1 + 2); omega
      have := rel ⟨k - 1, kt⟩
      simp only [cvec] at this
      rw [e2, this, mul_zero, zero_div]
  have rc : ∀ n ≤ 31, coeff (n + 1) P * (n + 1) = if n = 0 then 0 else σ2 * coeff (n - 1) P := by
    intro n hn
    rw [← coeff_derivative, dP, coeff_mul]
    have e : ∀ q ∈ antidiagonal n, coeff q.1 H * coeff q.2 P = if q.1 = 1 then σ2 * coeff q.2 P else 0 := by
      intro q hq
      have := mem_antidiagonal.1 hq
      rw [cH q.1 (by omega)]
      split_ifs <;> simp
    rw [sum_congr rfl e, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_ite_eq']
    rcases n with _ | n
    · simp
    · rw [if_pos (mem_range.2 (by omega)), if_neg (Nat.add_one_ne_zero n)]
  have c0 : coeff 0 P = 1 := by
    rw [hP, coeff_zero_eq_constantCoeff, map_prod]
    refine prod_eq_one fun r _ => ?_
    rw [← coeff_zero_eq_constantCoeff_apply, Mser, coeff_mk]
    simp [mz]
  set σ := Real.sqrt σ2 with hσ
  have s0 : 0 < σ := Real.sqrt_pos.2 σ0
  have s2 : σ ^ 2 = σ2 := Real.sq_sqrt σ0.le
  have mom : ∀ n ≤ 32, (n ! : ℝ) * coeff n P = gmom n * σ ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      match n with
      | 0 => simp [c0, gmom_zero]
      | 1 =>
        have := rc 0 (by omega)
        simp only [Nat.cast_zero, zero_add, mul_one, if_true] at this
        rw [this, show gmom 1 = 0 from gmom_odd 0]
        ring
      | k + 2 =>
        have h := rc (k + 1) (by omega)
        rw [if_neg (Nat.add_one_ne_zero k), Nat.add_sub_cancel] at h
        have ih' := ih k (by omega) (by omega)
        have g : gmom (k + 2) = (k + 1 : ℕ) * gmom k := by
          rw [gmom_succ (k + 1), Nat.add_sub_cancel]
        rw [g, pow_add, s2, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        push_cast at h
        linear_combination ((k ! : ℝ) * (k + 1)) * h + ((k : ℝ) + 1) * σ2 * ih'
  refine ⟨Λ, inferInstance, inferInstance, ne, fun r x => b r * fv (i r) x / σ, fun n hn => ?_⟩
  have e : ∀ U : Λ → Fin 5, (∑ r, b r * fv (i r) (U r) / σ) ^ n
      = (∑ r, b r * fv (i r) (U r)) ^ n / σ ^ n := fun U => by rw [← sum_div, div_pow]
  simp_rw [e]
  rw [← sum_div, ← mul_div_assoc, ← coeff_prod_Mser, ← hP, mom n hn,
    mul_div_cancel_right₀ _ (pow_ne_zero n s0.ne')]

end SGF.CodeArr
