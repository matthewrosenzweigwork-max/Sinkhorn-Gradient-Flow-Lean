module

public import SinkhornGradientFlow.Independent.FastSites
public import SinkhornGradientFlow.Independent.FastMoment
public import SinkhornGradientFlow.Independent.ArrayDensity
public import SinkhornGradientFlow.Independent.ArrayDual

/-! # Lemma `ng:lem:fast` (lines 16784-16795): the polynomial part is Lipschitz, uniformly in `t` -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.Fast

section ul

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- bounded and Lipschitz on the ball of radius `R0`, uniformly for `t ∈ T` -/
def UL (T : Set ℝ) (R0 : ℝ) (f : ℝ → H → ℝ) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ t ∈ T, ∀ U U' : H, ‖U‖ ≤ R0 → ‖U'‖ ≤ R0 → |f t U| ≤ K ∧ |f t U - f t U'| ≤ K * ‖U - U'‖

variable {T : Set ℝ} {R0 : ℝ} {f g : ℝ → H → ℝ}

lemma UL.param (c : ℝ → ℝ) (h : ∃ K, ∀ t ∈ T, |c t| ≤ K) : UL (H := H) T R0 fun t _ => c t := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 0, le_max_right _ _, fun t ht U U' _ _ => ⟨(hK t ht).trans (le_max_left _ _), ?_⟩⟩
  rw [sub_self, abs_zero]
  exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

lemma UL.const (c : ℝ) : UL (H := H) T R0 fun _ _ => c := UL.param (fun _ => c) ⟨|c|, fun _ _ => le_rfl⟩

lemma UL.clm (L : H →L[ℝ] ℝ) : UL T R0 fun _ U => L U := by
  refine ⟨‖L‖ * max R0 1, mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _)),
    fun _ _ U U' hU _ => ⟨?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (L.le_opNorm U).trans (mul_le_mul_of_nonneg_left (hU.trans (le_max_left _ _)) (norm_nonneg _))
  · rw [← map_sub, ← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_right (norm_nonneg _) (le_max_right _ _)

lemma UL.add (hf : UL T R0 f) (hg : UL T R0 g) : UL T R0 fun t U => f t U + g t U := by
  obtain ⟨K, K0, hK⟩ := hf
  obtain ⟨L, L0, hL⟩ := hg
  refine ⟨K + L, add_nonneg K0 L0, fun t ht U U' hU hU' => ⟨?_, ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add (hK t ht U U' hU hU').1 (hL t ht U U' hU hU').1)
  · rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hK t ht U U' hU hU').2 (hL t ht U U' hU hU').2)

lemma UL.mul (hf : UL T R0 f) (hg : UL T R0 g) : UL T R0 fun t U => f t U * g t U := by
  obtain ⟨K, K0, hK⟩ := hf
  obtain ⟨L, L0, hL⟩ := hg
  refine ⟨K * L + K * L, add_nonneg (mul_nonneg K0 L0) (mul_nonneg K0 L0), fun t ht U U' hU hU' => ?_⟩
  obtain ⟨f1, f2⟩ := hK t ht U U' hU hU'
  obtain ⟨g1, g2⟩ := hL t ht U U' hU hU'
  have g1' := (hL t ht U' U hU' hU).1
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul f1 g1 (abs_nonneg _) K0).trans (le_add_of_nonneg_right (mul_nonneg K0 L0))
  · have e : f t U * g t U - f t U' * g t U' = f t U * (g t U - g t U') + (f t U - f t U') * g t U' := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul f1 g2 (abs_nonneg _) K0).trans_eq ?_
      ring
    · refine (mul_le_mul f2 g1' (abs_nonneg _) (mul_nonneg K0 (norm_nonneg _))).trans_eq ?_
      ring

lemma UL.congr (hf : UL T R0 f) (h : ∀ t ∈ T, ∀ U, g t U = f t U) : UL T R0 g := by
  obtain ⟨K, K0, hK⟩ := hf
  refine ⟨K, K0, fun t ht U U' hU hU' => ?_⟩
  rw [h t ht, h t ht]
  exact hK t ht U U' hU hU'

lemma UL.sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → H → ℝ} (h : ∀ i ∈ s, UL T R0 (f i)) :
    UL T R0 fun t U => ∑ i ∈ s, f i t U := by
  classical
  induction s using Finset.induction with
  | empty => simpa using UL.const (H := H) (T := T) (R0 := R0) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma UL.prod {κ : Type*} (s : Finset κ) {f : κ → ℝ → H → ℝ} (h : ∀ i ∈ s, UL T R0 (f i)) :
    UL T R0 fun t U => ∏ i ∈ s, f i t U := by
  classical
  induction s using Finset.induction with
  | empty => simpa using UL.const (H := H) (T := T) (R0 := R0) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma UL.pow (hf : UL T R0 f) (n : ℕ) : UL T R0 fun t U => f t U ^ n := by
  induction n with
  | zero => simpa using UL.const (H := H) (T := T) (R0 := R0) 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma UL.eval {κ : Type*} {f : κ → ℝ → H → ℝ} (h : ∀ v, UL T R0 (f v)) (P : MvPolynomial κ ℝ) :
    UL T R0 fun t U => MvPolynomial.eval (fun v => f v t U) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact UL.const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p v hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (h v)

end ul

/-! ### the derivative of a monomial -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma fderiv_monomialAt (α : ι →₀ ℕ) (x b : EuclideanSpace ℝ ι) :
    fderiv ℝ (monomialAt α) x b
      = ∑ i, (∏ j ∈ univ.erase i, x j ^ α j) * ((α i : ℝ) * x i ^ (α i - 1) * b i) := by
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ ι => ∏ i, x i ^ α i)
      (∑ i, (∏ j ∈ univ.erase i, x j ^ α j) • ((α i * x i ^ (α i - 1)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i))
      x := by
    refine HasFDerivAt.finsetProd fun i _ => ?_
    have := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).hasFDerivAt (x := x)
    refine (this.pow (α i)).congr_fderiv ?_
    rw [nsmul_eq_mul]
    rfl
  have e : monomialAt α = fun x : EuclideanSpace ℝ ι => ∏ i, x i ^ α i := rfl
  rw [e, h.fderiv, sum_apply]
  rfl

lemma differentiable_monomialAt (α : ι →₀ ℕ) : Differentiable ℝ (monomialAt α : EuclideanSpace ℝ ι → ℝ) := by
  have e : monomialAt α = fun x : EuclideanSpace ℝ ι => ∏ i, x i ^ α i := rfl
  rw [e]
  fun_prop

end SGF.Fast
