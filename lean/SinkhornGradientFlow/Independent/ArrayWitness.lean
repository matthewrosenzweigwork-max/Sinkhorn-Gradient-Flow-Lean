module

public import SinkhornGradientFlow.Independent.ArrayGeneric
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.ZMod.Basic

/-! # Lemma `ng:lem:code-array` (line 15969): a configuration at which even polynomials of degree
`32` interpolate all second jets

Each site gets its own set of `28` transverse coordinates equal to `1`, two such sets meeting in at
most `25` points. -/

@[expose] public section

open Finset MvPolynomial Matrix

noncomputable section

namespace SGF.CodeArr

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ## second jets -/

/-- value, first and second derivatives -/
abbrev Jet (σ : Type*) := Unit ⊕ σ ⊕ Sym2 σ

/-- the differential operator of a jet coordinate -/
def jetL : Jet σ → MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ
  | .inl _ => LinearMap.id
  | .inr (.inl i) => (pderiv i).toLinearMap
  | .inr (.inr s) => (pderiv s.out.2).toLinearMap ∘ₗ (pderiv s.out.1).toLinearMap

lemma jetL_hess (h k : σ) (P : MvPolynomial σ ℝ) :
    jetL (.inr (.inr s(h, k))) P = pderiv k (pderiv h P) := by
  change pderiv (s(h, k)).out.2 (pderiv (s(h, k)).out.1 P) = _
  have e : s((s(h, k)).out.1, (s(h, k)).out.2) = s(h, k) := by
    conv_rhs => rw [← Quot.out_eq s(h, k)]
  rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, pderiv_comm]

/-! ## even monomials of degree at most `32` -/

/-- the exponents -/
abbrev EIdx (σ : Type*) [Fintype σ] := {α : σ → Fin 33 // ∑ i, (α i : ℕ) ≤ 32 ∧ Even (∑ i, (α i : ℕ))}

def mono (α : σ → Fin 33) : MvPolynomial σ ℝ := ∏ i, X i ^ (α i : ℕ)

/-- the jet matrix at the points `y r` -/
def jetMat {R : Type*} (y : R → σ → ℝ) : Matrix (R × Jet σ) (EIdx σ) ℝ :=
  Matrix.of fun p α => eval (y p.1) (jetL p.2 (mono α.1))

/-- every monomial of `P` has even degree at most `32` -/
def Ev32 (P : MvPolynomial σ ℝ) : Prop := ∀ d ∈ P.support, d.degree ≤ 32 ∧ Even d.degree

lemma exists_coeffs {P : MvPolynomial σ ℝ} (h : Ev32 P) :
    ∃ c : EIdx σ → ℝ, P = ∑ α, c α • mono α.1 := by
  have key : ∀ d ∈ P.support, monomial d (P.coeff d) ∈
      Submodule.span ℝ (Set.range fun α : EIdx σ => mono α.1) := by
    intro d hd
    have le : ∀ i, d i ≤ 32 := fun i => (Finsupp.le_degree i d).trans (h d hd).1
    have s : ∑ i, d i = d.degree := (Finsupp.degree_eq_sum d).symm
    set α : EIdx σ := ⟨fun i => ⟨d i, Nat.lt_succ_of_le (le i)⟩, by
      simp only; rw [s]; exact h d hd⟩ with hα
    have e : monomial d (P.coeff d) = P.coeff d • mono α.1 := by
      rw [monomial_eq, smul_eq_C_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have mem : P ∈ Submodule.span ℝ (Set.range fun α : EIdx σ => mono α.1) := by
    have := Submodule.sum_mem _ key
    rwa [← P.as_sum] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 mem
  exact ⟨c, hc.symm⟩

lemma jetMat_mulVec {R : Type*} (y : R → σ → ℝ) (c : EIdx σ → ℝ) (r : R) (κ : Jet σ) :
    (jetMat y *ᵥ c) (r, κ) = eval (y r) (jetL κ (∑ α, c α • mono α.1)) := by
  rw [map_sum, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eval, mul_comm]
  rfl

/-! ## the witness -/

lemma pderiv_prodX (s : Finset σ) (i : σ) :
    pderiv i (∏ l ∈ s, (X l : MvPolynomial σ ℝ)) = if i ∈ s then ∏ l ∈ s.erase i, X l else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, pderiv_mul, ih, pderiv_X]
    by_cases h : i = a
    · subst h
      rw [if_neg ha, mul_zero, add_zero, Pi.single_eq_same, one_mul, if_pos (mem_insert_self _ _),
        erase_insert ha]
    · rw [Pi.single_eq_of_ne' h, zero_mul, zero_add]
      by_cases hi : i ∈ s
      · rw [if_pos hi, if_pos (mem_insert_of_mem hi), erase_insert_of_ne (Ne.symm h),
          prod_insert (fun h' => ha (mem_of_mem_erase h'))]
      · rw [if_neg hi, mul_zero, if_neg (fun h' => (mem_insert.1 h').elim h hi)]

lemma degree_le_totalDegree {P : MvPolynomial σ ℝ} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := by
  rw [Finsupp.degree_apply]
  exact le_totalDegree hd

/-- all monomials have even degree -/
def EvenP (P : MvPolynomial σ ℝ) : Prop := ∀ d ∈ P.support, Even d.degree

lemma EvenP.add {P Q : MvPolynomial σ ℝ} (p : EvenP P) (q : EvenP Q) : EvenP (P + Q) := fun d hd =>
  (mem_union.1 (support_add hd)).elim (p d) (q d)

lemma EvenP.mul {P Q : MvPolynomial σ ℝ} (p : EvenP P) (q : EvenP Q) : EvenP (P * Q) := fun d hd => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q hd)
  rw [map_add]
  exact (p a ha).add (q b hb)

lemma evenP_C (c : ℝ) : EvenP (C c : MvPolynomial σ ℝ) := fun d hd => by
  classical
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h; simp
  · exact absurd rfl hd

lemma evenP_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (h : ∀ i ∈ s, EvenP (f i)) :
    EvenP (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; intro d hd; simp at hd
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma evenP_prodX (s : Finset σ) (h : Even s.card) : EvenP (∏ l ∈ s, (X l : MvPolynomial σ ℝ)) := by
  classical
  intro d hd
  have e : (∏ l ∈ s, (X l : MvPolynomial σ ℝ)) = monomial (∑ l ∈ s, Finsupp.single l 1) 1 := by
    rw [monomial_sum_one]
    rfl
  rw [e] at hd
  rw [mem_singleton.1 (support_monomial_subset hd), map_sum]
  simpa [Finsupp.degree_single] using h

lemma evenP_XX (i j : σ) : EvenP (X i * X j : MvPolynomial σ ℝ) := by
  classical
  have e : ({i, j} : Finset σ) = {i, j} := rfl
  intro d hd
  rw [X, X, monomial_mul_monomial] at hd
  rw [mem_singleton.1 (support_monomial_subset hd), map_add, Finsupp.degree_single, Finsupp.degree_single]
  decide

/-- **the jets of one site** -/
lemma exists_local (A : Finset σ) (card : A.card = 28) (j : σ) (jA : j ∈ A) (y : σ → ℝ)
    (y1 : ∀ l ∈ A, y l = 1) (b : ℝ) (w : σ → ℝ) (M : σ → σ → ℝ) (Ms : ∀ h k, M h k = M k h) :
    ∃ R : MvPolynomial σ ℝ, R.totalDegree ≤ 4 ∧ EvenP R ∧
      eval y ((∏ l ∈ A, X l) * R) = b ∧
      (∀ h, eval y (pderiv h ((∏ l ∈ A, X l) * R)) = w h) ∧
      ∀ h k, eval y (pderiv k (pderiv h ((∏ l ∈ A, X l) * R))) = M h k := by
  set p : MvPolynomial σ ℝ := ∏ l ∈ A, X l with hp
  have yj : y j = 1 := y1 j jA
  set χ : σ → ℝ := fun h => if h ∈ A then 1 else 0 with hχ
  set g1 : σ → ℝ := fun h => w h - b * χ h with hg1
  set G : Matrix σ σ ℝ := Matrix.of fun h k =>
    M h k - (if h ∈ A ∧ k ∈ A.erase h then b else 0) - χ h * g1 k - χ k * g1 h
    - ((if h = j then g1 k - (if k = j then (∑ i, g1 i * y i) / 2 else 0) else 0)
      + (if k = j then g1 h - (if h = j then (∑ i, g1 i * y i) / 2 else 0) else 0)) with hG
  have Gs : ∀ h k, G h k = G k h := by
    intro h k
    have e : (h ∈ A ∧ k ∈ A.erase h) ↔ (k ∈ A ∧ h ∈ A.erase k) := by
      simp only [mem_erase]
      exact ⟨fun ⟨a, b, c⟩ => ⟨c, b.symm, a⟩, fun ⟨a, b, c⟩ => ⟨c, b.symm, a⟩⟩
    simp only [hG, Matrix.of_apply]
    rw [Ms, if_congr e rfl rfl]
    ring
  set ℓ : σ → ℝ := fun h => g1 h - (if h = j then (∑ i, g1 i * y i) / 2 else 0) with hℓ
  -- the derivative of `φ` and its inverse
  set col : Matrix σ σ ℝ := Matrix.of fun i h => if h = j then y i else 0 with hcol
  set D : Matrix σ σ ℝ := 1 + col with hD
  set Ψ : Matrix σ σ ℝ := 1 - (1 / 2 : ℝ) • col with hΨ
  have col2 : col * col = col := by
    ext i h
    rw [Matrix.mul_apply]
    simp only [hcol, Matrix.of_apply]
    rw [sum_eq_single j (fun l _ hl => by rw [if_neg hl, zero_mul]) (fun h => absurd (mem_univ _) h), if_pos rfl]
    split_ifs <;> simp [yj]
  have DΨ : D * Ψ = 1 := by
    rw [hD, hΨ, add_mul, one_mul, mul_sub, mul_one, Matrix.mul_smul, col2]
    module
  have ΨD : Ψ * D = 1 := mul_eq_one_comm.1 DΨ
  set B : Matrix σ σ ℝ := Ψᵀ * G * Ψ with hB
  have DBD : Dᵀ * B * D = G := by
    have : Dᵀ * B * D = (Ψ * D)ᵀ * G * (Ψ * D) := by
      rw [hB, transpose_mul]; simp only [Matrix.mul_assoc]
    rw [this, ΨD, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have Bs : ∀ h k, B h k = B k h := by
    have Gt : Gᵀ = G := by ext h k; exact Gs k h
    have Bt : Bᵀ = B := by
      rw [hB, transpose_mul, transpose_mul, transpose_transpose, Gt, Matrix.mul_assoc]
    exact fun h k => congrFun (congrFun Bt k) h
  set φ : σ → MvPolynomial σ ℝ := fun i => X j * X i - C (y i) with hφ
  set R : MvPolynomial σ ℝ :=
    C b + (∑ i, C (ℓ i) * φ i) + ∑ i, ∑ m, C (B i m / 2) * (φ i * φ m) with hR
  have φ0 : ∀ i, eval y (φ i) = 0 := fun i => by simp [hφ, yj]
  have dφ : ∀ h i, pderiv h (φ i) = (if h = j then X i else 0) + (if h = i then X j else 0) := by
    intro h i
    simp only [hφ, map_sub, pderiv_C, sub_zero, pderiv_mul, pderiv_X]
    congr 1
    · by_cases e : h = j
      · subst e; simp
      · rw [if_neg e, Pi.single_eq_of_ne' e, zero_mul]
    · by_cases e : h = i
      · subst e; simp
      · rw [if_neg e, Pi.single_eq_of_ne' e, mul_zero]
  have d1 : ∀ h i, eval y (pderiv h (φ i)) = D i h := by
    intro h i
    have a : eval y (if h = j then (X i : MvPolynomial σ ℝ) else 0) = if h = j then y i else 0 := by
      split_ifs <;> simp
    have c : eval y (if h = i then (X j : MvPolynomial σ ℝ) else 0) = if i = h then 1 else 0 := by
      by_cases e : h = i
      · subst e; simp [yj]
      · rw [if_neg e, if_neg (Ne.symm e), map_zero]
    rw [dφ, map_add, a, c, hD, Matrix.add_apply, Matrix.one_apply, hcol, Matrix.of_apply, add_comm]
  have d2 : ∀ h k i, eval y (pderiv k (pderiv h (φ i)))
      = (if h = j ∧ k = i then 1 else 0) + (if h = i ∧ k = j then 1 else 0) := by
    intro h k i
    have q : ∀ a m : σ, eval y (pderiv k (X m : MvPolynomial σ ℝ)) = if k = m then 1 else 0 := by
      intro _ m
      rw [pderiv_X]
      by_cases e : k = m
      · subst e; simp
      · rw [if_neg e, Pi.single_eq_of_ne' e, map_zero]
    rw [dφ, map_add, map_add]
    congr 1
    · split_ifs with a c c
      · rw [q i i, if_pos c.2]
      · rw [q i i, if_neg (fun e => c ⟨a, e⟩)]
      · exact absurd c.1 a
      · rw [map_zero, map_zero]
    · split_ifs with a c c
      · rw [q i j, if_pos c.2]
      · rw [q i j, if_neg (fun e => c ⟨a, e⟩)]
      · exact absurd c.1 a
      · rw [map_zero, map_zero]
  have R0 : eval y R = b := by
    simp [hR, φ0]
  have R1 : ∀ h, eval y (pderiv h R) = g1 h := by
    intro h
    have e : eval y (pderiv h R) = ∑ i, ℓ i * D i h := by
      simp only [hR, map_add, map_sum, pderiv_C, pderiv_C_mul, pderiv_mul, map_mul, eval_C, smul_eval, φ0,
        d1, mul_zero, zero_mul, add_zero, zero_add, map_zero, sum_const_zero]
    have ly : ∑ i, ℓ i * y i = (∑ i, g1 i * y i) / 2 := by
      simp only [hℓ, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      rw [yj]; ring
    rw [e]
    simp only [hD, Matrix.add_apply, Matrix.one_apply, hcol, Matrix.of_apply, mul_add, mul_ite, mul_one, mul_zero,
      sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    have : (∑ i, if h = j then ℓ i * y i else 0) = if h = j then (∑ i, g1 i * y i) / 2 else 0 := by
      split_ifs
      · exact ly
      · exact sum_const_zero
    rw [this]
    simp only [hℓ]
    ring
  have R2 : ∀ h k, eval y (pderiv k (pderiv h R))
      = (if h = j then ℓ k else 0) + (if k = j then ℓ h else 0) + G h k := by
    intro h k
    have e : eval y (pderiv k (pderiv h R))
        = (∑ i, ℓ i * eval y (pderiv k (pderiv h (φ i))))
          + ∑ i, ∑ m, B i m / 2 * (D i h * D m k + D i k * D m h) := by
      simp only [hR, map_add, map_sum, pderiv_C, pderiv_C_mul, pderiv_mul, map_mul, eval_C, smul_eval, φ0,
        d1, mul_zero, zero_mul, add_zero, zero_add, map_zero]
    rw [e]
    congr 1
    · simp only [d2, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, ite_and]
      congr 1
      · rw [sum_ite_irrel, sum_const_zero, sum_ite_eq, if_pos (mem_univ _)]
      · rw [sum_ite_eq, if_pos (mem_univ _)]
    · have q : ∀ h k, (Dᵀ * B * D) h k = ∑ i, ∑ m, B i m * (D i h * D m k) := by
        intro h k
        simp only [Matrix.mul_apply, transpose_apply, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring
      have a := q h k
      have b' := q k h
      rw [DBD] at a b'
      rw [Gs k h] at b'
      have : ∀ i m, B i m / 2 * (D i h * D m k + D i k * D m h)
          = B i m * (D i h * D m k) / 2 + B i m * (D i k * D m h) / 2 := fun i m => by ring
      simp only [this, sum_add_distrib, ← sum_div]
      rw [← a, ← b']; ring
  have p0 : eval y p = 1 := by
    rw [hp, map_prod]
    exact prod_eq_one fun l hl => by rw [eval_X, y1 l hl]
  have p1 : ∀ h, eval y (pderiv h p) = χ h := by
    intro h
    rw [hp, pderiv_prodX]
    simp only [hχ]
    split_ifs
    · rw [map_prod]
      exact prod_eq_one fun l hl => by rw [eval_X, y1 l (mem_of_mem_erase hl)]
    · rw [map_zero]
  have p2 : ∀ h k, eval y (pderiv k (pderiv h p)) = if h ∈ A ∧ k ∈ A.erase h then 1 else 0 := by
    intro h k
    rw [hp, pderiv_prodX]
    by_cases hh : h ∈ A
    · rw [if_pos hh, pderiv_prodX]
      by_cases hk : k ∈ A.erase h
      · rw [if_pos hk, if_pos ⟨hh, hk⟩, map_prod]
        exact prod_eq_one fun l hl => by rw [eval_X, y1 l (mem_of_mem_erase (mem_of_mem_erase hl))]
      · rw [if_neg hk, if_neg (fun c => hk c.2), map_zero]
    · rw [if_neg hh, if_neg (fun c => hh c.1), map_zero, map_zero]
  have φd : ∀ i, (φ i).totalDegree ≤ 2 := fun i => by
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X, totalDegree_X]
  have Rd : R.totalDegree ≤ 4 := by
    have a : (C b + ∑ i, C (ℓ i) * φ i).totalDegree ≤ 4 := by
      refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
      refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      have := φd i
      omega
    refine (totalDegree_add _ _).trans (max_le a ?_)
    refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans (add_le_add (φd i) (φd m))
  have φe : ∀ i, EvenP (φ i) := fun i => by
    have : φ i = X j * X i + C (-y i) := by rw [hφ, map_neg, ← sub_eq_add_neg]
    rw [this]
    exact (evenP_XX _ _).add (evenP_C _)
  have Re : EvenP R :=
    ((evenP_C _).add (evenP_sum _ _ fun i _ => (evenP_C _).mul (φe i))).add
      (evenP_sum _ _ fun i _ => evenP_sum _ _ fun m _ => (evenP_C _).mul ((φe i).mul (φe m)))
  refine ⟨R, Rd, Re, by rw [map_mul, p0, R0, one_mul], fun h => ?_, fun h k => ?_⟩
  · rw [pderiv_mul, map_add, map_mul, map_mul, p1, R0, p0, R1]
    simp only [hg1]; ring
  · rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]
    simp only [map_add, map_mul, p2, p1, p0, R0, R1, R2, one_mul]
    simp only [hG, Matrix.of_apply, hℓ]
    split_ifs <;> ring

/-- **surjectivity of the jet matrix** -/
theorem jetMat_surjective {R : Type*} [Fintype R] (y : R → σ → ℝ) (A : R → Finset σ)
    (card : ∀ r, (A r).card = 28) (meet : ∀ r r', r ≠ r' → (A r ∩ A r').card ≤ 25)
    (Z : Finset σ) (sub : ∀ r, A r ⊆ Z) (ind : ∀ r, ∀ l ∈ Z, y r l = if l ∈ A r then 1 else 0) :
    Function.Surjective (jetMat y).mulVec := by
  classical
  intro d
  have loc : ∀ r, ∃ P : MvPolynomial σ ℝ, Ev32 P ∧ (∀ κ, eval (y r) (jetL κ P) = d (r, κ)) ∧
      ∀ r' ≠ r, ∀ κ, eval (y r') (jetL κ P) = 0 := by
    intro r
    obtain ⟨j, jA⟩ : (A r).Nonempty := card_pos.1 (by rw [card]; omega)
    have y1 : ∀ l ∈ A r, y r l = 1 := fun l hl => by rw [ind r l (sub r hl), if_pos hl]
    obtain ⟨Q, Qd, Qe, v0, v1, v2⟩ := exists_local (A r) (card r) j jA (y r) y1 (d (r, .inl ()))
      (fun h => d (r, .inr (.inl h))) (fun h k => d (r, .inr (.inr s(h, k))))
      (fun h k => by rw [Sym2.eq_swap])
    set p : MvPolynomial σ ℝ := ∏ l ∈ A r, X l with hp
    have pd : p.totalDegree ≤ 28 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [card]
    have Pd : (p * Q).totalDegree ≤ 32 := (totalDegree_mul _ _).trans (by omega)
    have Pe : EvenP (p * Q) := (evenP_prodX _ (by rw [card]; decide)).mul Qe
    refine ⟨p * Q, fun m hm => ⟨(degree_le_totalDegree hm).trans Pd, Pe m hm⟩, fun κ => ?_,
      fun r' ne κ => ?_⟩
    · rcases κ with _ | h | s
      · exact v0
      · exact v1 h
      · obtain ⟨⟨h, k⟩, rfl⟩ := Quot.exists_rep s
        change eval (y r) (jetL (.inr (.inr s(h, k))) (p * Q)) = d (r, .inr (.inr s(h, k)))
        rw [jetL_hess]
        exact v2 h k
    · have van : ∀ s ⊆ A r, 26 ≤ s.card → eval (y r') (∏ l ∈ s, X l) = 0 := by
        intro s hs h26
        have : ¬ s ⊆ A r' := fun h => by
          have h' : s ⊆ A r ∩ A r' := subset_inter hs h
          have := card_le_card h'
          have := meet r r' ne.symm
          omega
        obtain ⟨l, hl, nl⟩ := not_subset.1 this
        rw [map_prod]
        refine prod_eq_zero hl ?_
        rw [eval_X, ind r' l (sub r (hs hl)), if_neg nl]
      have q0 : eval (y r') p = 0 := van _ Subset.rfl (by rw [card]; omega)
      have q1 : ∀ h, eval (y r') (pderiv h p) = 0 := fun h => by
        rw [hp, pderiv_prodX]
        split_ifs with hh
        · exact van _ (erase_subset _ _) (by rw [card_erase_of_mem hh, card]; omega)
        · rw [map_zero]
      have q2 : ∀ h k, eval (y r') (pderiv k (pderiv h p)) = 0 := fun h k => by
        rw [hp, pderiv_prodX]
        split_ifs with hh
        · rw [pderiv_prodX]
          split_ifs with hk
          · refine van _ ((erase_subset _ _).trans (erase_subset _ _)) ?_
            rw [card_erase_of_mem hk, card_erase_of_mem hh, card]
          · rw [map_zero]
        · rw [map_zero, map_zero]
      rcases κ with _ | h | s
      · change eval (y r') (p * Q) = 0
        rw [map_mul, q0, zero_mul]
      · change eval (y r') (pderiv h (p * Q)) = 0
        rw [pderiv_mul, map_add, map_mul, map_mul, q0, q1, zero_mul, zero_mul, add_zero]
      · obtain ⟨⟨h, k⟩, rfl⟩ := Quot.exists_rep s
        change eval (y r') (jetL (.inr (.inr s(h, k))) (p * Q)) = 0
        rw [jetL_hess, pderiv_mul, map_add, pderiv_mul, pderiv_mul]
        simp only [map_add, map_mul, q0, q1, q2, zero_mul, add_zero]
  choose P ev own other using loc
  have tot : Ev32 (∑ r, P r) := fun m hm => by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact ev r m hr
  obtain ⟨c, hc⟩ := exists_coeffs tot
  refine ⟨c, funext fun ⟨r, κ⟩ => ?_⟩
  rw [jetMat_mulVec, ← hc, map_sum, map_sum, sum_eq_single r (fun r' _ h => other r' r h.symm κ)
    (fun h => absurd (mem_univ _) h), own]

/-! ## enough sets with small intersections -/

/-- graphs of polynomials of degree at most `25` -/
lemma exists_sets {D p : ℕ} [Fact p.Prime] (p28 : 28 ≤ p) (le : 28 * p ≤ D) (R : Type*) [Fintype R]
    (cR : Fintype.card R ≤ p ^ 26) :
    ∃ A : R → Finset (Fin D), (∀ r, (A r).card = 28) ∧ ∀ r r', r ≠ r' → (A r ∩ A r').card ≤ 25 := by
  classical
  obtain ⟨emb⟩ : Nonempty (Fin 28 × ZMod p ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using le)
  obtain ⟨f⟩ : Nonempty (R ↪ (Fin 26 → ZMod p)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using cR)
  set pt : Fin 28 → ZMod p := fun x => (x.val : ZMod p) with hpt
  have ptinj : Function.Injective pt := fun a b h => by
    have := congrArg ZMod.val h
    rw [hpt] at this
    simp only at this
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    exact Fin.ext this
  set val : (Fin 26 → ZMod p) → Fin 28 → ZMod p := fun c x => ∑ m, c m * pt x ^ (m : ℕ) with hval
  set G : (Fin 26 → ZMod p) → Finset (Fin D) := fun c => univ.image fun x => emb (x, val c x) with hG
  refine ⟨fun r => G (f r), fun r => ?_, fun r r' ne => ?_⟩
  · rw [hG]
    simp only
    rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 (emb.injective h)).1, card_univ, Fintype.card_fin]
  set c := f r with hc
  set c' := f r' with hc'
  have cc : c ≠ c' := fun h => ne (f.injective h)
  set agree := univ.filter fun x => val c x = val c' x with hag
  have sub : G c ∩ G c' ⊆ agree.image fun x => emb (x, val c x) := by
    intro d hd
    obtain ⟨h1, h2⟩ := mem_inter.1 hd
    obtain ⟨x, _, rfl⟩ := mem_image.1 h1
    obtain ⟨x', _, e⟩ := mem_image.1 h2
    obtain ⟨ex, ev⟩ := Prod.ext_iff.1 (emb.injective e)
    simp only at ex ev
    refine mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    rw [← ev, ex]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  by_contra h
  obtain ⟨s, ss, sc⟩ := exists_subset_card_eq (show 26 ≤ agree.card by omega)
  set es := s.equivFinOfCardEq sc with hes
  have z : (fun m => c m - c' m) = 0 := by
    refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (f := fun i => pt (es.symm i)) (ptinj.comp (Subtype.val_injective.comp es.symm.injective)) fun i => ?_
    have := (mem_filter.1 (ss (es.symm i).2)).2
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 this
  exact cc (funext fun m => sub_eq_zero.1 (congrFun z m))

/-- for large dimension there is a prime giving enough sets -/
lemma exists_prime_window (K : ℕ) : ∃ D0 : ℕ, ∀ D ≥ D0, ∃ p, p.Prime ∧ 28 ≤ p ∧ 28 * p ≤ D ∧ K * D ^ 25 ≤ p ^ 26 := by
  refine ⟨56 * 28 + K * 56 ^ 26, fun D hD => ?_⟩
  set n := D / 56 with hn
  have n28 : 28 ≤ n := by omega
  obtain ⟨p, pp, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, pp, by omega, by omega, ?_⟩
  have Dp : D ≤ 56 * p := by omega
  have KD : K * 56 ^ 26 ≤ D := by omega
  have h1 : K * D ^ 25 * 56 ^ 26 ≤ p ^ 26 * 56 ^ 26 := by
    have : K * D ^ 25 * 56 ^ 26 = (K * 56 ^ 26) * D ^ 25 := by ring
    rw [this, ← mul_pow, mul_comm p 56]
    refine (Nat.mul_le_mul_right _ KD).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_left Dp 26
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

end SGF.CodeArr
