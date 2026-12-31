module

public import SinkhornGradientFlow.Independent.ArrayLetters
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Lemma `ng:lem:code-array` (line 15969): a `32`-wise independent code over five symbols

The transverse coordinates: `O(D^{25})` points of `ℝ^D` whose symmetrisation has the moments of the
standard Gaussian up to degree `32`. -/

@[expose] public section

open Finset
open scoped Nat

noncomputable section

namespace SGF.CodeArr

/-- the exponents `1 ≤ j ≤ 31` prime to `5` -/
def J31 : Finset ℕ := (range 32).filter fun j => ¬ 5 ∣ j

lemma card_J31 : J31.card = 25 := by decide

/-- an onto additive map between finite groups preserves averages -/
lemma average_of_surjective {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] [DecidableEq H]
    (T : G →+ H) (s : Function.Surjective T) (h : H → ℝ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x, h (T x) = (Fintype.card H : ℝ)⁻¹ * ∑ y, h y := by
  set c := (univ.filter fun x => T x = 0).card with hc
  have fib : ∀ y, (univ.filter fun x => T x = y).card = c := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range T (s y) (s 0)
  have total : Fintype.card G = Fintype.card H * c := by
    have := card_eq_sum_card_fiberwise (f := T) (s := univ) (t := univ) fun _ _ => mem_univ _
    rw [card_univ] at this
    rw [this, sum_congr rfl fun y _ => fib y, sum_const, card_univ, smul_eq_mul]
  have sum : ∑ x, h (T x) = c * ∑ y, h y := by
    rw [← sum_fiberwise_of_maps_to (g := T) (t := univ) (fun _ _ => mem_univ _), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, fib, nsmul_eq_mul]
  have c0 : (c : ℝ) ≠ 0 := by
    have : 0 < c := card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, map_zero T⟩⟩
    positivity
  rw [sum, total, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ c0]

section code

local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 5) F]

/-- the letter at the point `b` -/
def letter (ℓ : F →ₗ[ZMod 5] ZMod 5) (b : F) : ZMod 5 × (J31 → F) →ₗ[ZMod 5] ZMod 5 :=
  LinearMap.fst (ZMod 5) (ZMod 5) (J31 → F) + (ℓ ∘ₗ ∑ j : J31,
    (LinearMap.mulRight (ZMod 5) (b ^ (j : ℕ))) ∘ₗ LinearMap.proj j) ∘ₗ LinearMap.snd (ZMod 5) (ZMod 5) (J31 → F)

lemma letter_apply (ℓ : F →ₗ[ZMod 5] ZMod 5) (b : F) (ω : ZMod 5 × (J31 → F)) :
    letter ℓ b ω = ω.1 + ℓ (∑ j : J31, ω.2 j * b ^ (j : ℕ)) := by
  simp [letter, LinearMap.sum_apply]

/-- any `32` letters are jointly uniform -/
lemma letters_surjective [CharP F 5] (ℓ : F →ₗ[ZMod 5] ZMod 5) (ℓ0 : ℓ ≠ 0) (S : Finset F)
    (hS : S.card ≤ 32) : Function.Surjective (LinearMap.pi fun b : S => letter ℓ (b : F)) := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨ψ, ψ0, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h) inferInstance
  refine ψ0 ?_
  set r : S → ZMod 5 := fun b => ψ (Pi.single b 1) with hr
  have rep : ∀ v : S → ZMod 5, ψ v = ∑ b, v b * r b := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [hr, map_sum]
  have zero : ∀ ω, ∑ b : S, letter ℓ (b : F) ω * r b = 0 := fun ω => by
    have : ψ (LinearMap.pi (fun b : S => letter ℓ (b : F)) ω) ∈
        (LinearMap.range (LinearMap.pi fun b : S => letter ℓ (b : F))).map ψ :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ ω)
    rw [hψ, Submodule.mem_bot, rep] at this
    exact this
  have s0 : ∑ b : S, r b = 0 := by
    have := zero (1, 0)
    simpa [letter_apply] using this
  -- the power sums
  have pw : ∀ j ∈ J31, ∑ b : S, r b • (b : F) ^ j = 0 := by
    intro j hj
    by_contra ne
    obtain ⟨y, hy⟩ : ∃ y, ℓ y ≠ 0 := by
      by_contra hh
      push Not at hh
      exact ℓ0 (LinearMap.ext hh)
    set c : F := y * (∑ b : S, r b • (b : F) ^ j)⁻¹ with hc
    have := zero (0, Pi.single ⟨j, hj⟩ c)
    have e : ∀ b : S, letter ℓ (b : F) (0, Pi.single ⟨j, hj⟩ c) = ℓ (c * (b : F) ^ j) := fun b => by
      rw [letter_apply, zero_add]
      refine congrArg ℓ ?_
      rw [sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · exact fun h => absurd (mem_univ _) h
    have e2 : ∑ b : S, ℓ (c * (b : F) ^ j) * r b = ℓ (c * ∑ b : S, r b • (b : F) ^ j) := by
      rw [mul_sum, map_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    simp only [e] at this
    rw [e2, hc, mul_assoc, inv_mul_cancel₀ ne, mul_one] at this
    exact hy this
  have all : ∀ j < 32, ∑ b : S, r b • (b : F) ^ j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases eq_or_ne j 0 with rfl | j0
      · simp only [pow_zero]
        rw [← sum_smul, s0, zero_smul]
      by_cases h5 : 5 ∣ j
      · obtain ⟨k, rfl⟩ := h5
        have k0 : k ≠ 0 := fun h => j0 (by rw [h])
        have := ih k (by omega) (by omega)
        have fr := congrArg (fun z => frobenius F 5 z) this
        simp only [map_sum, map_zero] at fr
        rw [← fr]
        refine sum_congr rfl fun b _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, frobenius_def, frobenius_def, ← map_pow,
          ZMod.pow_card, ← pow_mul, mul_comm 5 k]
      · exact pw j (mem_filter.2 ⟨mem_range.2 hj, h5⟩)
  set es := S.equivFin with hes
  have v0 : (fun i => algebraMap (ZMod 5) F (r (es.symm i))) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i => ((es.symm i : S) : F)) (fun i j h => es.symm.injective (Subtype.ext h)) fun k => ?_
    have hk : (k : ℕ) < 32 := lt_of_lt_of_le k.2 hS
    have := all k hk
    rw [← this, ← es.symm.sum_comp fun b : S => r b • (b : F) ^ (k : ℕ)]
    exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  have r0 : ∀ b, r b = 0 := fun b => by
    have := congrFun v0 (es b)
    rw [es.symm_apply_apply, Pi.zero_apply] at this
    exact (map_eq_zero _).1 this
  refine LinearMap.ext fun v => ?_
  rw [rep, LinearMap.zero_apply]
  exact sum_eq_zero fun b _ => by rw [r0, mul_zero]

end code

attribute [local instance] fact_prime_five

/-- **the transverse points** -/
theorem exists_transverse {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (g : Λ → Fin 5 → ℝ)
    (mom : ∀ n ≤ 32, ((5 : ℝ) ^ Fintype.card Λ)⁻¹ * ∑ U : Λ → Fin 5, (∑ r, g r (U r)) ^ n = gmom n)
    (D : ℕ) (hD : 0 < D) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (z : Ω → Fin D → ℝ),
      Fintype.card Ω ≤ 5 * (5 * (D * Fintype.card Λ)) ^ 25 ∧
      ∀ β : Fin D → ℕ, ∑ b, β b ≤ 32 → (Fintype.card Ω : ℝ)⁻¹ *
        ∑ ω, (∏ b, z ω b ^ β b + ∏ b, (-z ω b) ^ β b) / 2 = ∏ b, gmom (β b) := by
  classical
  set N := D * Fintype.card Λ with hN
  have N0 : 0 < N := mul_pos hD Fintype.card_pos
  set m := Nat.log 5 N + 1 with hm
  have lo : N ≤ 5 ^ m := (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have hi : 5 ^ m ≤ 5 * N := by
    rw [hm, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 5 (Nat.pow_log_le_self 5 N0.ne')
  let F := GaloisField 5 m
  have : Fintype F := Fintype.ofFinite F
  have cF : Fintype.card F = 5 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 5 m (Nat.add_one_ne_zero _)
  obtain ⟨pts⟩ : Nonempty (Fin D × Λ ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin, cF]; exact lo)
  obtain ⟨ℓ, ℓ0⟩ : ∃ ℓ : F →ₗ[ZMod 5] ZMod 5, ℓ ≠ 0 := by
    have : Nontrivial F := inferInstance
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual (ZMod 5) F, ψ y ≠ 0 := by
      by_contra h
      push Not at h
      exact hy ((Module.forall_dual_apply_eq_zero_iff (ZMod 5) y).1 h)
    exact ⟨ψ, fun h => hψ (by rw [h]; rfl)⟩
  set Ω := ZMod 5 × (J31 → F) with hΩ
  set U : Ω → Fin D × Λ → ZMod 5 := fun ω x => letter ℓ (pts x) ω with hU
  set z : Ω → Fin D → ℝ := fun ω b => ∑ r, g r (U ω (b, r)) with hz
  have cΩ : Fintype.card Ω = 5 * (5 ^ m) ^ 25 := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, cF, Fintype.card_coe, card_J31]
  refine ⟨Ω, inferInstance, ⟨0⟩, z, by rw [cΩ]; exact Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hi 25), fun β hβ => ?_⟩
  -- moments of the code equal those of independent letters
  have code : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ∏ b, z ω b ^ β b = ∏ b, gmom (β b) := by
    set I := Σ b : Fin D, Fin (β b) with hI
    have cI : Fintype.card I ≤ 32 := by
      rw [Fintype.card_sigma]
      simpa only [Fintype.card_fin] using hβ
    have expand : ∀ V : Fin D × Λ → Fin 5, ∏ b, (∑ r, g r (V (b, r))) ^ β b
        = ∑ χ : I → Λ, ∏ x : I, g (χ x) (V (x.1, χ x)) := by
      intro V
      have : ∏ b, (∑ r, g r (V (b, r))) ^ β b = ∏ x : I, ∑ r, g r (V (x.1, r)) := by
        rw [Fintype.prod_sigma]
        exact prod_congr rfl fun b _ => by simp
      rw [this, prod_univ_sum, Fintype.piFinset_univ]
    have term : ∀ χ : I → Λ, (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ∏ x : I, g (χ x) (U ω (x.1, χ x))
        = (Fintype.card (Fin D × Λ → Fin 5) : ℝ)⁻¹ * ∑ V : Fin D × Λ → Fin 5, ∏ x : I, g (χ x) (V (x.1, χ x)) := by
      intro χ
      set S : Finset (Fin D × Λ) := univ.image fun x : I => (x.1, χ x) with hS
      have cS : S.card ≤ 32 := card_image_le.trans cI
      have mem : ∀ x : I, (x.1, χ x) ∈ S := fun x => mem_image.2 ⟨x, mem_univ _, rfl⟩
      set h : (S → Fin 5) → ℝ := fun y => ∏ x : I, g (χ x) (y ⟨_, mem x⟩) with hh
      -- the code
      set S' : Finset F := S.map pts with hS'
      have cS' : S'.card ≤ 32 := by rwa [hS', card_map]
      have memS : ∀ y : S, pts y.1 ∈ S' := fun y => mem_map_of_mem _ y.2
      set T : Ω →+ (S → ZMod 5) :=
        (LinearMap.pi fun y : S => letter ℓ (pts y.1)).toAddMonoidHom with hT
      have sT : Function.Surjective T := by
        intro y
        have inv : ∀ b : S', ∃ a : S, pts a.1 = b.1 := fun b => by
          obtain ⟨a, ha, e⟩ := mem_map.1 b.2
          exact ⟨⟨a, ha⟩, e⟩
        choose a ha using inv
        obtain ⟨ω, hω⟩ := letters_surjective ℓ ℓ0 S' cS' fun b => y (a b)
        refine ⟨ω, funext fun s => ?_⟩
        have := congrFun hω ⟨pts s.1, memS s⟩
        change letter ℓ (pts s.1) ω = y s
        refine this.trans (congrArg y (Subtype.ext (pts.injective ?_)))
        exact ha _
      set R : (Fin D × Λ → Fin 5) →+ (S → ZMod 5) :=
        { toFun := fun V y => V y.1
          map_zero' := rfl
          map_add' := fun _ _ => rfl } with hR
      have sR : Function.Surjective R := by
        intro y
        refine ⟨fun x => if hx : x ∈ S then y ⟨x, hx⟩ else 0, funext fun s => ?_⟩
        change (if hx : s.1 ∈ S then y ⟨s.1, hx⟩ else 0) = y s
        rw [dif_pos s.2]
      have a := average_of_surjective T sT h
      have b := average_of_surjective R sR h
      exact a.trans b.symm
    have indep : (Fintype.card (Fin D × Λ → Fin 5) : ℝ)⁻¹ * ∑ V : Fin D × Λ → Fin 5,
        ∏ b, (∑ r, g r (V (b, r))) ^ β b = ∏ b, gmom (β b) := by
      have split : ∑ V : Fin D × Λ → Fin 5, ∏ b, (∑ r, g r (V (b, r))) ^ β b
          = ∏ b, ∑ u : Λ → Fin 5, (∑ r, g r (u r)) ^ β b := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
        exact (Equiv.curry (Fin D) Λ (Fin 5)).sum_comp fun W => ∏ b, (∑ r, g r (W b r)) ^ β b
      have card : (Fintype.card (Fin D × Λ → Fin 5) : ℝ) = ∏ _b : Fin D, (5 : ℝ) ^ Fintype.card Λ := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, prod_const, card_univ,
          Fintype.card_fin, ← pow_mul, mul_comm D]
        push_cast; rfl
      rw [split, card, ← prod_inv_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun b _ => mom (β b) ?_
      exact (single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans hβ
    rw [← indep]
    change (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ∏ b, (∑ r, g r (U ω (b, r))) ^ β b = _
    rw [sum_congr rfl fun ω _ => expand (U ω), sum_congr rfl fun V _ => expand V]
    conv_lhs => rw [sum_comm, mul_sum]
    conv_rhs => rw [sum_comm, mul_sum]
    exact sum_congr rfl fun χ _ => term χ
  have neg : ∀ ω, ∏ b, (-z ω b) ^ β b = (-1) ^ (∑ b, β b) * ∏ b, z ω b ^ β b := by
    intro ω
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun b _ => neg_pow _ _
  have e : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, (∏ b, z ω b ^ β b + ∏ b, (-z ω b) ^ β b) / 2
      = (1 + (-1) ^ (∑ b, β b)) / 2 * ∏ b, gmom (β b) := by
    rw [← code, sum_congr rfl fun ω _ => by rw [neg, ← one_add_mul, mul_div_right_comm], ← mul_sum]
    ring
  rw [e]
  rcases Nat.even_or_odd (∑ b, β b) with h | h
  · rw [h.neg_one_pow]; norm_num
  · have : ∃ b, Odd (β b) := by
      by_contra hh
      push Not at hh
      exact (Nat.not_even_iff_odd.2 h) (even_sum _ fun b _ => hh b)
    obtain ⟨b, hb⟩ := this
    rw [h.neg_one_pow, prod_eq_zero (mem_univ b) (gmom_of_odd hb)]
    ring

end SGF.CodeArr
