module

public import SinkhornGradientFlow.Independent.FastPoly

/-! # Lemma `ng:lem:fast` (line 16783): the terms `J_n` with two derivatives, uniformly in `t` -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

section sb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- smooth, with derivatives up to order two bounded on the ball of radius `R`, uniformly for `t ∈ T` -/
def SB (T : Set ℝ) (R : ℝ) (f : ℝ → F → ℝ) : Prop :=
  (∀ t ∈ T, ContDiff ℝ ∞ (f t)) ∧
    ∃ K, 0 ≤ K ∧ ∀ t ∈ T, ∀ z : F, ‖z‖ ≤ R → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (f t) z‖ ≤ K

variable {T : Set ℝ} {R : ℝ} {f g : ℝ → F → ℝ}

lemma SB.param (c : ℝ → ℝ) (h : ∃ K, ∀ t ∈ T, |c t| ≤ K) : SB (F := F) T R fun t _ => c t := by
  obtain ⟨K, hK⟩ := h
  refine ⟨fun _ _ => contDiff_const, max K 0, le_max_right _ _, fun t ht z _ k _ => ?_⟩
  rcases k with - | k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (hK t ht).trans (le_max_left _ _)
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
    exact le_max_right _ _

lemma SB.const (c : ℝ) : SB (F := F) T R fun _ _ => c := SB.param (fun _ => c) ⟨|c|, fun _ _ => le_rfl⟩

lemma SB.clm (L : F →L[ℝ] ℝ) : SB T R fun _ z => L z := by
  refine ⟨fun _ _ => L.contDiff, ‖L‖ * max R 1, mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _)),
    fun _ _ z hz k _ => ?_⟩
  rcases k with - | - | k
  · rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left (hz.trans (le_max_left _ _)) (norm_nonneg _))
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    exact le_mul_of_one_le_right (norm_nonneg _) (le_max_right _ _)
  · have e : fderiv ℝ (fun z => L z) = fun _ => L := funext fun _ => L.fderiv
    rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))

lemma SB.add (hf : SB T R f) (hg : SB T R g) : SB T R fun t z => f t z + g t z := by
  obtain ⟨cf, K, K0, hK⟩ := hf
  obtain ⟨cg, L, L0, hL⟩ := hg
  refine ⟨fun t ht => (cf t ht).add (cg t ht), K + L, add_nonneg K0 L0, fun t ht z hz k hk => ?_⟩
  have k2 : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [fun_iteratedFDeriv_add ((cf t ht).of_le k2) ((cg t ht).of_le k2)]
  change ‖iteratedFDeriv ℝ k (f t) z + iteratedFDeriv ℝ k (g t) z‖ ≤ K + L
  exact (norm_add_le _ _).trans (add_le_add (hK t ht z hz k hk) (hL t ht z hz k hk))

lemma SB.mul (hf : SB T R f) (hg : SB T R g) : SB T R fun t z => f t z * g t z := by
  obtain ⟨cf, K, K0, hK⟩ := hf
  obtain ⟨cg, L, L0, hL⟩ := hg
  refine ⟨fun t ht => (cf t ht).mul (cg t ht), 4 * (K * L), mul_nonneg (by norm_num) (mul_nonneg K0 L0),
    fun t ht z hz k hk => ?_⟩
  have k2 : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  refine (norm_iteratedFDeriv_mul_le (cf t ht) (cg t ht) z k2).trans ?_
  have h : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f t) z‖
      * ‖iteratedFDeriv ℝ (k - i) (g t) z‖ ≤ (k.choose i : ℝ) * (K * L) := fun i hi => by
    have ik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hK t ht z hz i (ik.trans hk))
      (hL t ht z hz (k - i) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _) K0) (Nat.cast_nonneg _)
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg K0 L0)
  have s : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  rw [s]
  exact (pow_le_pow_right₀ one_le_two hk).trans_eq (by norm_num)

lemma SB.congr (hf : SB T R f) (h : ∀ t ∈ T, ∀ z, g t z = f t z) : SB T R g := by
  have e : ∀ t ∈ T, g t = f t := fun t ht => funext (h t ht)
  obtain ⟨cf, K, K0, hK⟩ := hf
  refine ⟨fun t ht => by rw [e t ht]; exact cf t ht, K, K0, fun t ht z hz k hk => ?_⟩
  rw [e t ht]
  exact hK t ht z hz k hk

lemma SB.sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → F → ℝ} (h : ∀ i ∈ s, SB T R (f i)) :
    SB T R fun t z => ∑ i ∈ s, f i t z := by
  classical
  induction s using Finset.induction with
  | empty => simpa using SB.const (F := F) (T := T) (R := R) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma SB.prod {κ : Type*} (s : Finset κ) {f : κ → ℝ → F → ℝ} (h : ∀ i ∈ s, SB T R (f i)) :
    SB T R fun t z => ∏ i ∈ s, f i t z := by
  classical
  induction s using Finset.induction with
  | empty => simpa using SB.const (F := F) (T := T) (R := R) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma SB.pow (hf : SB T R f) (n : ℕ) : SB T R fun t z => f t z ^ n := by
  induction n with
  | zero => simpa using SB.const (F := F) (T := T) (R := R) 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma SB.eval {κ : Type*} {f : κ → ℝ → F → ℝ} (h : ∀ v, SB T R (f v)) (P : MvPolynomial κ ℝ) :
    SB T R fun t z => MvPolynomial.eval (fun v => f v t z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact SB.const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p v hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (h v)

end sb

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-- the variable `U` of a tuple of positions -/
def Uz (Z : Fin S.n → Blk J e) : Tup S := WithLp.toLp 2 fun i => √(S.a i) • Z i

lemma Zp_Uz (hS : S.IsCode v η) (Z : Fin S.n → Blk J e) (i : Fin S.n) : Zp i (Uz Z) = Z i := by
  rw [Zp_apply]
  exact inv_smul_smul₀ (sqrt_pos hS i).ne' _

lemma qU_Uz_meas (hS : S.IsCode v η) (Z : Fin S.n → Blk J e) :
    (qU (Uz Z)).meas = ∑ i, ENNReal.ofReal (S.a i) • Measure.dirac (Z i) := by
  rw [qU_meas hS, CodeArr.atomic]
  exact sum_congr rfl fun i _ => by rw [Zp_Uz hS]

/-- `∂_k J_n(Z_i)` as a polynomial in the positions -/
def gJ (p : PTwo (Blk J e)) (n : ℕ) (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) (Z : Fin S.n → Blk J e) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder (Fin (J - 1) ⊕ Fin e) m,
    MvPolynomial.eval (fun w : MomentVar (Fin (J - 1) ⊕ Fin e) =>
        Sum.elim (fun β => ∑ j, S.a j * monomialAt β (Z j)) (fun β => rawMoment p.meas β) w)
        (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU (Fin (J - 1) ⊕ Fin e) n))
      * ∑ s, (∏ s' ∈ Finset.univ.erase s, Z i s' ^ α s') * ((α s : ℝ) * Z i s ^ (α s - 1) * bv k s)

lemma fderiv_momentJ (hS : S.IsCode v η) (p : PTwo (Blk J e)) (n : ℕ) (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e)
    (Z : Fin S.n → Blk J e) :
    fderiv ℝ (momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU (Uz Z)).meas p.meas) (Z i) (bv k) = gJ p n i k Z := by
  classical
  have d : ∀ (c : ℝ) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ),
      DifferentiableAt ℝ (fun x : Blk J e => c * monomialAt α x) (Z i) := fun c α =>
    ((differentiable_monomialAt α) _).const_mul c
  have mp : momentPoint (qU (Uz Z)).meas p.meas = fun w : MomentVar (Fin (J - 1) ⊕ Fin e) =>
      Sum.elim (fun β => ∑ j, S.a j * monomialAt β (Z j)) (fun β => rawMoment p.meas β) w := by
    funext w
    rcases w with β | β
    · change rawMoment (qU (Uz Z)).meas β = _
      rw [rawMoment_qU hS]
      exact sum_congr rfl fun j _ => by rw [Zp_Uz hS]
    · rfl
  have e1 : momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU (Uz Z)).meas p.meas
      = fun x => ∑ m ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder (Fin (J - 1) ⊕ Fin e) m,
        MvPolynomial.eval (momentPoint (qU (Uz Z)).meas p.meas)
          (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU (Fin (J - 1) ⊕ Fin e) n)) * monomialAt α x := rfl
  rw [e1, fderiv_fun_sum fun m _ => DifferentiableAt.fun_sum fun α _ => d _ α, sum_apply]
  unfold gJ
  refine sum_congr rfl fun m _ => ?_
  rw [fderiv_fun_sum fun α _ => d _ α, sum_apply]
  refine sum_congr rfl fun α _ => ?_
  rw [fderiv_const_mul ((differentiable_monomialAt α) _), smul_apply, smul_eq_mul, fderiv_monomialAt, mp]

/-- `Z ↦ Z_j · e_s` -/
def coordCLM (j : Fin S.n) (s : Fin (J - 1) ⊕ Fin e) : (Fin S.n → Blk J e) →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (J - 1) ⊕ Fin e => ℝ) s).comp
    (ContinuousLinearMap.proj j : (Fin S.n → Blk J e) →L[ℝ] Blk J e)

lemma SB_gJ {T : Set ℝ} (p : ℝ → PTwo (Blk J e))
    (mom : ∀ β : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, ∃ K, ∀ t ∈ T, |rawMoment (p t).meas β| ≤ K) (R : ℝ) (n : ℕ)
    (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) : SB T R fun t (Z : Fin S.n → Blk J e) => gJ (p t) n i k Z := by
  have cZ : ∀ (j : Fin S.n) (s : Fin (J - 1) ⊕ Fin e), SB T R fun _ (Z : Fin S.n → Blk J e) => Z j s := fun j s =>
    SB.clm (coordCLM j s)
  have cmon : ∀ (j : Fin S.n) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ),
      SB T R fun _ (Z : Fin S.n → Blk J e) => monomialAt α (Z j) := fun j α =>
    SB.prod _ fun s _ => (cZ j s).pow _
  have cpoint : ∀ w : MomentVar (Fin (J - 1) ⊕ Fin e), SB T R fun t (Z : Fin S.n → Blk J e) =>
      Sum.elim (fun β => ∑ j, S.a j * monomialAt β (Z j)) (fun β => rawMoment (p t).meas β) w := by
    rintro (β | β)
    · exact SB.sum univ fun j _ => (SB.const (S.a j)).mul (cmon j β)
    · exact SB.param (fun t => rawMoment (p t).meas β) (mom β)
  unfold gJ
  refine SB.sum _ fun m _ => SB.sum _ fun α _ => (SB.eval cpoint _).mul (SB.sum _ fun s _ => ?_)
  exact (SB.prod _ fun s' _ => (cZ i s').pow _).mul (((SB.const _).mul ((cZ i s).pow _)).mul (SB.const _))

end SGF.Fast
