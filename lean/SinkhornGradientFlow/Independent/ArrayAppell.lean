module

public import SinkhornGradientFlow.Independent.ArrayMoments
public import Mathlib.Algebra.MvPolynomial.Coeff

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the limit coefficients `c_α(0,·)`

At `t = 0` the `c_α` have zero mean for `α ≠ 0` under the array, and together they span the even polynomials of
degree at most `32`. -/

@[expose] public section

open MvPolynomial Finset
open scoped RealInnerProductSpace Nat

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ}
variable {s : ℝ → Fin n → ℝ} {x : Fin n → EuclideanSpace ℝ ι} {a : Fin n → ℝ}

lemma h0_zero (s0 : s 0 = a) (hs : ∑ i, a i = 1) : h0 s 0 = 1 := by rw [h0, s0, hs]

/-- the array mean of `d_k` vanishes for `k ≥ 1` -/
lemma sum_dk_eq_zero (s0 : s 0 = a) (hs : ∑ i, a i = 1) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i, C (a i) * dk s x (0, x i) k = 0 := by
  have h1 : h0 s 0 = 1 := h0_zero s0 hs
  have d0 : ∀ z, dk s x (0, z) 0 = 1 := fun z => by
    rw [dk_eq]; simp [h1]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have e : ∀ i, C (a i) * dk s x (0, x i) k = C (a i / k !) * lin (x i) ^ k
        - ∑ m ∈ range k, hm s x 0 (m + 1) * (C (a i) * dk s x (0, x i) (k - (m + 1))) := by
      intro i
      rw [dk_eq]
      simp only [h1, inv_one, C_1, one_mul]
      rw [mul_sub, ← mul_assoc, ← C_mul, ← div_eq_mul_inv, mul_sum]
      congr 1
      exact sum_congr rfl fun m _ => by ring
    have hk' : ∑ i, C (a i / k !) * lin (x i) ^ k = hm s x 0 k := by
      rw [hm, s0]
    rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, hk', sum_comm]
    simp only [← mul_sum]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self]
    · simp only [d0, mul_one, ← map_sum, hs, C_1, sub_self]
    · intro m hm'
      have : m < j := Finset.mem_range.1 hm'
      rw [ih _ (by omega) (by omega), mul_zero]

lemma cof_zero (s0 : s 0 = a) (hs : ∑ i, a i = 1) (z : EuclideanSpace ℝ ι) : cof s x 0 (0, z) = 1 := by
  rw [cof, show Finsupp.degree (0 : ι →₀ ℕ) = 0 from (Finsupp.degree_eq_zero_iff _).2 rfl, dk_eq]
  simp [h0_zero s0 hs]

lemma sum_cof_eq_zero (s0 : s 0 = a) (hs : ∑ i, a i = 1) {α : ι →₀ ℕ} (hα : α ≠ 0) :
    ∑ i, a i * cof s x α (0, x i) = 0 := by
  have : 1 ≤ α.degree := Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff α).1 hα)
  have := congrArg (fun P : MvPolynomial ι ℝ => P.coeff α) (sum_dk_eq_zero (x := x) s0 hs _ this)
  simpa [cof, AddMonoidAlgebra.coeff_sum, sum_apply, coeff_C_mul] using this

/-- the odd parts of `G_0` vanish on a symmetric array -/
lemma hm_odd (s0 : s 0 = a) (σ : Equiv.Perm (Fin n)) (hx : ∀ i, x (σ i) = -x i) (ha : ∀ i, a (σ i) = a i)
    {m : ℕ} (hm' : Odd m) : hm s x 0 m = 0 := by
  have ln : ∀ u : EuclideanSpace ℝ ι, lin (-u) = -lin u := fun u => by
    simp [lin, sum_neg_distrib]
  have e : hm s x 0 m = -hm s x 0 m := by
    conv_lhs => rw [hm, ← Equiv.sum_comp σ]
    rw [hm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [s0, ha, hx, ln, hm'.neg_pow, mul_neg]
  have : (2 : ℝ) • hm s x 0 m = 0 := by
    rw [two_smul]
    nth_rewrite 2 [e]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- the span of the limit coefficients -/
def spanC (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) : Submodule ℝ (EuclideanSpace ℝ ι → ℝ) :=
  Submodule.span ℝ (Set.range fun (β : Idx ι) z => cof s x β.1 (0, z))

lemma coeff_lin_pow (u : EuclideanSpace ℝ ι) (α : ι →₀ ℕ) :
    (lin u ^ α.degree).coeff α = α.multinomial * monomialAt α u := by
  have e : lin u = ∑ i, u i • X i := by
    exact sum_congr rfl fun i _ => by rw [smul_eq_C_mul]
  rw [e, coeff_linearCombination_X_pow_of_fintype, if_pos]
  · congr 1
    rw [monomialAt, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  · exact (Finsupp.degree_apply α).symm ▸ rfl

lemma monomial_mem_spanC (s0 : s 0 = a) (hs : ∑ i, a i = 1) (σ : Equiv.Perm (Fin n))
    (hx : ∀ i, x (σ i) = -x i) (ha : ∀ i, a (σ i) = a i) {α : ι →₀ ℕ} (hα : α ∈ evenSet ι) :
    (fun z => monomialAt α z) ∈ spanC s x := by
  classical
  obtain ⟨h32, hev⟩ := mem_evenSet.1 hα
  set k := α.degree with hk
  have h1 : h0 s 0 = 1 := h0_zero s0 hs
  have key : (fun z => monomialAt α z) = ((k ! : ℝ) / α.multinomial) •
      ∑ m ∈ range (k + 1), ∑ bg ∈ antidiagonal α,
        fun z => (hm s x 0 m).coeff bg.1 * (dk s x (0, z) (k - m)).coeff bg.2 := by
    funext z
    have := congrArg (fun P : MvPolynomial ι ℝ => P.coeff α) (conv_identity s x (0, z) (by rw [h1]; exact one_ne_zero) k)
    rw [coeff_C_mul, hk, coeff_lin_pow, ← hk] at this
    simp only [AddMonoidAlgebra.coeff_sum, sum_apply, coeff_mul] at this
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [this]
    have m0 : (α.multinomial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
    have f0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  rw [key]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm0 => Submodule.sum_mem _ fun bg hbg => ?_)
  rcases Nat.even_or_odd m with me | mo
  swap
  · have : (fun z => (hm s x 0 m).coeff bg.1 * (dk s x (0, z) (k - m)).coeff bg.2) = 0 := by
      funext z
      rw [hm_odd s0 σ hx ha mo]; simp
    rw [this]; exact Submodule.zero_mem _
  by_cases d : bg.2.degree = k - m
  swap
  · have : (fun z => (hm s x 0 m).coeff bg.1 * (dk s x (0, z) (k - m)).coeff bg.2) = 0 := by
      funext z
      have : (dk s x (0, z) (k - m)).coeff bg.2 = 0 := by
        refine (dk_homogeneous s x (0, z) (k - m)).coeff_eq_zero ?_
        exact d
      rw [this, mul_zero]; rfl
    rw [this]; exact Submodule.zero_mem _
  have mem : bg.2 ∈ evenSet ι := by
    refine mem_evenSet.2 ⟨by rw [d]; omega, ?_⟩
    rw [d]
    have mk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hm0)
    exact (Nat.even_sub mk).2 (iff_of_true hev me)
  have : (fun z => (hm s x 0 m).coeff bg.1 * (dk s x (0, z) (k - m)).coeff bg.2)
      = (hm s x 0 m).coeff bg.1 • fun z => cof s x bg.2 (0, z) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, cof, d]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨bg.2, mem⟩, rfl⟩)

/-- **even polynomials of degree `≤ 32` with zero array mean** are combinations of the `c_β(0,·)`, `β ≠ 0` -/
theorem exists_cof_expansion (s0 : s 0 = a) (hs : ∑ i, a i = 1) (σ : Equiv.Perm (Fin n))
    (hx : ∀ i, x (σ i) = -x i) (ha : ∀ i, a (σ i) = a i) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ 32)
    (ev_even : ∀ z : EuclideanSpace ℝ ι, ev P (-z) = ev P z) (mean : ∑ i, a i * ev P (x i) = 0) :
    ∃ w : Idx ι → ℝ, w idx0 = 0 ∧ ∀ z, ev P z = ∑ β, w β * cof s x β.1 (0, z) := by
  classical
  have mem : (fun z => ev P z) ∈ spanC s x := by
    have e : ∀ z : EuclideanSpace ℝ ι, ev P z = ∑ α ∈ P.support, P.coeff α * monomialAt α z := by
      intro z; rw [ev, eval_eq']; rfl
    have e2 : (fun z => ev P z) = ∑ α ∈ P.support,
        fun z : EuclideanSpace ℝ ι => P.coeff α * ((1 + (-1) ^ α.degree) / 2 * monomialAt α z) := by
      funext z
      rw [Finset.sum_apply]
      have h2 : ev P z = (ev P z + ev P (-z)) / 2 := by rw [ev_even]; ring
      rw [h2, e, e, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun α _ => by rw [monomialAt_neg]; ring
    rw [e2]
    refine Submodule.sum_mem _ fun α hα => ?_
    rcases Nat.even_or_odd α.degree with h | h
    · have m : α ∈ evenSet ι := mem_evenSet.2 ⟨(le_totalDegree hα).trans hP, h⟩
      have : (fun z : EuclideanSpace ℝ ι => P.coeff α * ((1 + (-1) ^ α.degree) / 2 * monomialAt α z))
          = P.coeff α • fun z => monomialAt α z := by
        funext z; rw [h.neg_one_pow, Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (monomial_mem_spanC s0 hs σ hx ha m)
    · have : (fun z : EuclideanSpace ℝ ι => P.coeff α * ((1 + (-1) ^ α.degree) / 2 * monomialAt α z)) = 0 := by
        funext z; rw [h.neg_one_pow]; simp
      rw [this]; exact Submodule.zero_mem _
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 mem
  have rep : ∀ z, ev P z = ∑ β, w β * cof s x β.1 (0, z) := fun z => by
    have := congrFun hw z
    rw [Finset.sum_apply] at this
    exact this.symm
  refine ⟨w, ?_, rep⟩
  have : ∑ i, a i * ev P (x i) = w idx0 := by
    simp_rw [rep, mul_sum]
    rw [sum_comm, sum_eq_single idx0]
    · have : ∀ i, a i * (w idx0 * cof s x (idx0 : Idx ι).1 (0, x i)) = w idx0 * a i := fun i => by
        change a i * (w idx0 * cof s x 0 (0, x i)) = _
        rw [cof_zero s0 hs, mul_one, mul_comm]
      simp_rw [this]
      rw [← mul_sum, hs, mul_one]
    · intro β _ hβ
      have b0 : β.1 ≠ 0 := fun h => hβ (Subtype.ext h)
      have : ∑ i, a i * (w β * cof s x β.1 (0, x i)) = w β * ∑ i, a i * cof s x β.1 (0, x i) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [this, sum_cof_eq_zero s0 hs b0, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← this, mean]

end SGF.CodeArr
