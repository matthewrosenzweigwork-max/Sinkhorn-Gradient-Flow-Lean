module

public import SinkhornGradientFlow.Independent.CodeSeparate
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Lemma `ng:lem:code-rank` (line 16654): the rank statement at `ρ = 1` on the site pairs

`x ^ α`, `|α| ≤ 23`, is used through tables of coefficients. The groups separate these tables, by
part 1 of Lemma `ng:lem:code-array`. Projecting along them in each factor leaves a tensor in `L ⊗ L'`,
and the scalar statement of `CodeSeparate` applies to each coefficient. -/

@[expose] public section

open MeasureTheory Finset SGF

noncomputable section

namespace SGF.CodeRank

/-- exponents of degree at most `23` -/
abbrev Ex (σ : Type) [Fintype σ] := {α : σ → Fin 24 // ∑ s, (α s : ℕ) ≤ 23}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def mon (α : Ex σ) (x : σ → ℝ) : ℝ := ∏ s, x s ^ (α.1 s : ℕ)

/-- the value of the polynomial with coefficient table `t` -/
def ev (x : σ → ℝ) : (Ex σ → ℝ) →ₗ[ℝ] ℝ := ∑ α, mon α x • LinearMap.proj α

lemma ev_apply (x : σ → ℝ) (t : Ex σ → ℝ) : ev x t = ∑ α, t α * mon α x := by
  simp only [ev, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, smul_eq_mul, mul_comm]

/-- collecting the monomials with a given exponent -/
lemma pick (m : σ → ℕ) (y : σ → ℝ) (K : ℝ) :
    ∑ β : Ex σ, (if ∀ s, m s = β.1 s then K * mon β y else 0)
      = if ∑ s, m s ≤ 23 then K * ∏ s, y s ^ m s else 0 := by
  split_ifs with h
  · have lt : ∀ s, m s < 24 := fun s => by
      have := single_le_sum (fun s _ => Nat.zero_le (m s)) (mem_univ s)
      omega
    set β₀ : Ex σ := ⟨fun s => ⟨m s, lt s⟩, h⟩ with hβ
    rw [sum_eq_single β₀]
    · rw [if_pos fun s => rfl]; rfl
    · intro β _ ne
      refine if_neg fun e => ne ?_
      exact Subtype.ext (funext fun s => Fin.ext (e s).symm)
    · exact fun h => absurd (mem_univ _) h
  · refine sum_eq_zero fun β _ => if_neg fun e => h ?_
    rw [sum_congr rfl fun s _ => e s]
    exact β.2

section group

variable {J e : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {η : ℝ} {S : SiteArray J e} (H : S.IsCode v η)

include H

/-- the group `c` separates the tables -/
lemma table_zero (c : ZMod J) (t : Ex (Fin (J - 1) ⊕ Fin e) → ℝ) (h : ∀ i, S.c i = c → ev (S.x i) t = 0) :
    t = 0 := by
  classical
  set emb : Ex (Fin (J - 1) ⊕ Fin e) → ((Fin (J - 1) ⊕ Fin e) →₀ ℕ) :=
    fun α => Finsupp.equivFunOnFinite.symm fun s => (α.1 s : ℕ) with hemb
  have inj : Function.Injective emb := fun α β h => by
    have := Finsupp.equivFunOnFinite.symm.injective h
    exact Subtype.ext (funext fun s => Fin.ext (congrFun this s))
  set P : MvPolynomial (Fin (J - 1) ⊕ Fin e) ℝ := ∑ α, MvPolynomial.monomial (emb α) (t α) with hP
  have deg : P.totalDegree ≤ 23 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun α _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact α.2
  have evP : ∀ x : Blk J e, MvPolynomial.eval x P = ev x t := fun x => by
    rw [ev_apply, hP, map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  have P0 : P = 0 := by
    refine H.group_injective c P 0 deg (by simp) fun i hi => ?_
    rw [evP, h i hi, map_zero]
  funext α
  have : P.coeff (emb α) = t α := by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [sum_eq_single α (fun β _ ne => if_neg fun h => ne (inj h.symm)) (fun h => absurd (mem_univ _) h),
      if_pos rfl]
  rw [← this, P0]
  rfl

/-- a left inverse of the restriction to the group `c` -/
lemma exists_left (c : ZMod J) : ∃ T : ({i : Fin S.n // S.c i = c} → ℝ) →ₗ[ℝ] (Ex (Fin (J - 1) ⊕ Fin e) → ℝ),
    ∀ t, T (fun g => ev (S.x g.1) t) = t := by
  set R : (Ex (Fin (J - 1) ⊕ Fin e) → ℝ) →ₗ[ℝ] ({i : Fin S.n // S.c i = c} → ℝ) :=
    LinearMap.pi fun g => ev (S.x g.1) with hR
  have ker : LinearMap.ker R = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun t ht => table_zero H c t fun i hi => ?_
    exact congrFun ht ⟨i, hi⟩
  obtain ⟨T, hT⟩ := R.exists_leftInverse_of_injective ker
  exact ⟨T, fun t => congrArg (fun f => f t) hT⟩

end group

/-! ## the site pairs -/

section pair

variable {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e}
  {S' : SiteArray J e'} (H : IsCodePair v B η h S S')

/-- the projection argument for one factor: `F g y = Σ_l w_l(d) (Σ_β A_l(g,β) y^β + R B_l)` -/
lemma project {J e e' : ℕ} [NeZero J] (Jp : J.Prime) {B : ℝ} {h : ZMod J → ℝ} (N : IsNodes J B h)
    {v : ZMod J → E (J - 1)} {η : ℝ} {S : SiteArray J e} {S' : SiteArray J e'} (H : S.IsCode v η)
    (H' : S'.IsCode v η) (c : ZMod J)
    (A : Fin 48 → {i : Fin S.n // S.c i = c} → Ex (Fin (J - 1) ⊕ Fin e') → ℝ)
    (Bt : Fin 48 → Fin S'.n → Ex (Fin (J - 1) ⊕ Fin e) → ℝ)
    (id : ∀ (g : {i : Fin S.n // S.c i = c}) (j : Fin S'.n),
      ∑ l : Fin 48, ((l : ℝ) + 1) * h (c + S'.c j) ^ (l : ℕ) * (ev (S'.x j) (A l g) + ev (S.x g.1) (Bt l j)) = 0) :
    ∃ T : Fin 48 → Ex (Fin (J - 1) ⊕ Fin e) → Ex (Fin (J - 1) ⊕ Fin e') → ℝ,
      ∀ l g β, A l g β = ∑ α, T l α β * mon α (S.x g.1) := by
  obtain ⟨Tc, hT⟩ := exists_left H c
  set R : (Ex (Fin (J - 1) ⊕ Fin e) → ℝ) →ₗ[ℝ] ({i : Fin S.n // S.c i = c} → ℝ) :=
    LinearMap.pi fun g => ev (S.x g.1) with hR
  set Pr : ({i : Fin S.n // S.c i = c} → ℝ) →ₗ[ℝ] ({i : Fin S.n // S.c i = c} → ℝ) :=
    LinearMap.id - R ∘ₗ Tc with hPr
  have PrR : ∀ t, Pr (R t) = 0 := fun t => by
    have : Tc (R t) = t := hT t
    rw [hPr, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, this, sub_self]
  set f : Fin 48 → Ex (Fin (J - 1) ⊕ Fin e') → {i : Fin S.n // S.c i = c} → ℝ := fun l β g => A l g β with hf
  have zero : ∀ l β, Pr (f l β) = 0 := by
    have step : ∀ (d : ZMod J) (g : {i : Fin S.n // S.c i = c}) (β : Ex (Fin (J - 1) ⊕ Fin e')),
        ∑ l : Fin 48, ((l : ℝ) + 1) * h (c + d) ^ (l : ℕ) * Pr (f l β) g = 0 := by
      intro d g β
      have tab : (fun β => ∑ l : Fin 48, ((l : ℝ) + 1) * h (c + d) ^ (l : ℕ) * Pr (f l β) g) = 0 := by
        refine table_zero H' d _ fun j hj => ?_
        have fn : ∑ l : Fin 48, (((l : ℝ) + 1) * h (c + d) ^ (l : ℕ))
            • ((∑ β, mon β (S'.x j) • f l β) + R (Bt l j)) = 0 := by
          funext g'
          have := id g' j
          rw [hj] at this
          rw [Finset.sum_apply, Pi.zero_apply, ← this]
          refine sum_congr rfl fun l _ => ?_
          rw [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, ev_apply (S'.x j)]
          congr 2
          exact sum_congr rfl fun β _ => mul_comm _ _
        have := congrArg (fun F => Pr F g) fn
        simp only [map_sum, map_smul, map_add, PrR, add_zero, map_zero, Pi.zero_apply] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [ev_apply, ← this]
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun β _ => by ring
      exact congrFun tab β
    intro l β
    funext g
    have a0 := coeff_of_nodes Jp N (RingHom.id ℝ) Function.injective_id
      (fun l => ((l : ℝ) + 1) * Pr (f l β) g) (fun s => by
        have := step (s - c) g β
        rw [add_sub_cancel] at this
        rw [← this]
        exact sum_congr rfl fun l _ => by rw [RingHom.id_apply]; ring) l
    exact (mul_eq_zero.1 a0).resolve_left (Nat.cast_add_one_ne_zero _)
  refine ⟨fun l α β => Tc (f l β) α, fun l g β => ?_⟩
  have := congrFun (zero l β) g
  rw [Pi.zero_apply] at this
  rw [hPr, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, Pi.sub_apply, sub_eq_zero] at this
  change f l β g = _
  rw [this]
  exact ev_apply (S.x g.1) (Tc (f l β))

include H

/-- **the rank statement on the site pairs** at the nodes -/
theorem rank_nodes (p : Fin 48 → MvPolynomial ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ℝ)
    (deg : ∀ l : Fin 48, (p l).totalDegree ≤ 47 - (l : ℕ))
    (id : ∀ i j, ∑ l : Fin 48, ((l : ℝ) + 1) * h (S.c i + S'.c j) ^ (l : ℕ)
      * MvPolynomial.eval (Sum.elim (S.x i) (S'.x j)) (p l) = 0) :
    ∀ l i j, MvPolynomial.eval (Sum.elim (S.x i) (S'.x j)) (p l) = 0 := by
  classical
  -- the two halves of a representative
  set A : Fin 48 → Fin S.n → Ex (Fin (J - 1) ⊕ Fin e') → ℝ := fun l i β =>
    ∑ m ∈ (p l).support, if (∀ s, m (.inr s) = β.1 s) then
      (p l).coeff m * ∏ s, S.x i s ^ m (.inl s) else 0 with hA
  set Bt : Fin 48 → Fin S'.n → Ex (Fin (J - 1) ⊕ Fin e) → ℝ := fun l j α =>
    ∑ m ∈ (p l).support, if 23 < ∑ s, m (.inr s) then (if (∀ s, m (.inl s) = α.1 s) then
      (p l).coeff m * ∏ s, S'.x j s ^ m (.inr s) else 0) else 0 with hB
  have split : ∀ l i j, MvPolynomial.eval (Sum.elim (S.x i) (S'.x j)) (p l)
      = ev (S'.x j) (A l i) + ev (S.x i) (Bt l j) := by
    intro l i j
    have e1 : ev (S'.x j) (A l i) = ∑ m ∈ (p l).support, if ∑ s, m (.inr s) ≤ 23 then
        ((p l).coeff m * ∏ s, S.x i s ^ m (.inl s)) * ∏ s, S'.x j s ^ m (.inr s) else 0 := by
      rw [ev_apply]
      simp only [hA, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => pick (fun s => m (.inr s)) _ _
    have e2 : ev (S.x i) (Bt l j) = ∑ m ∈ (p l).support, if 23 < ∑ s, m (.inr s) then
        ((p l).coeff m * ∏ s, S.x i s ^ m (.inl s)) * ∏ s, S'.x j s ^ m (.inr s) else 0 := by
      rw [ev_apply]
      simp only [hB, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      split_ifs with big
      · have small : ∑ s, m (.inl s) ≤ 23 := by
          have d1 := MvPolynomial.le_totalDegree hm
          rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type] at d1
          have d2 := deg l
          omega
        rw [pick (fun s => m (.inl s)), if_pos small]; ring
      · exact sum_const_zero
    rw [e1, e2, ← sum_add_distrib, MvPolynomial.eval_eq']
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · omega
  -- project in each factor
  have first : ∀ c : ZMod J, ∃ T : Fin 48 → Ex (Fin (J - 1) ⊕ Fin e) → Ex (Fin (J - 1) ⊕ Fin e') → ℝ,
      ∀ l (g : {i : Fin S.n // S.c i = c}) β, A l g.1 β = ∑ α, T l α β * mon α (S.x g.1) := fun c =>
    project H.prime H.nodes H.code H.code' c (fun l g => A l g.1) Bt fun g j => by
      have := id g.1 j
      rw [g.2] at this
      rw [← this]
      exact sum_congr rfl fun l _ => by rw [split]
  have second : ∀ d : ZMod J, ∃ U : Fin 48 → Ex (Fin (J - 1) ⊕ Fin e') → Ex (Fin (J - 1) ⊕ Fin e) → ℝ,
      ∀ l (g : {j : Fin S'.n // S'.c j = d}) α, Bt l g.1 α = ∑ β, U l β α * mon β (S'.x g.1) := fun d =>
    project H.prime H.nodes H.code' H.code d (fun l g => Bt l g.1) A fun g i => by
      have := id i g.1
      rw [g.2, add_comm] at this
      rw [← this]
      exact sum_congr rfl fun l _ => by rw [split, add_comm (ev _ (Bt l g.1))]
  choose T hT using first
  choose U hU using second
  -- the value through the two coefficient tables
  have value : ∀ l i j, MvPolynomial.eval (Sum.elim (S.x i) (S'.x j)) (p l)
      = ev (S.x i) (fun α => ev (S'.x j) (fun β => T (S.c i) l α β + U (S'.c j) l β α)) := by
    intro l i j
    have a : ev (S'.x j) (A l i) = ∑ α, ∑ β, T (S.c i) l α β * mon α (S.x i) * mon β (S'.x j) := by
      rw [ev_apply, sum_comm]
      refine sum_congr rfl fun β _ => ?_
      rw [hT (S.c i) l ⟨i, rfl⟩ β, sum_mul]
    have b : ev (S.x i) (Bt l j) = ∑ α, ∑ β, U (S'.c j) l β α * mon α (S.x i) * mon β (S'.x j) := by
      rw [ev_apply]
      refine sum_congr rfl fun α _ => ?_
      rw [hU (S'.c j) l ⟨j, rfl⟩ α, sum_mul]
      exact sum_congr rfl fun β _ => by ring
    rw [split, a, b, ev_apply, ← sum_add_distrib]
    refine sum_congr rfl fun α _ => ?_
    rw [ev_apply, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun β _ => by ring
  -- each coefficient satisfies the scalar identity
  have scalar : ∀ α β c d, ∑ l : Fin 48, ((l : ℝ) + 1) * h (c + d) ^ (l : ℕ) * (T c l α β + U d l β α) = 0 := by
    intro α β c d
    set W : Ex (Fin (J - 1) ⊕ Fin e) → Ex (Fin (J - 1) ⊕ Fin e') → ℝ := fun α β =>
      ∑ l : Fin 48, ((l : ℝ) + 1) * h (c + d) ^ (l : ℕ) * (T c l α β + U d l β α) with hW
    have on : ∀ i, S.c i = c → ∀ j, S'.c j = d → ev (S.x i) (fun α => ev (S'.x j) (W α)) = 0 := by
      intro i hi j hj
      have := id i j
      rw [hi, hj] at this
      rw [← this]
      have val : ∀ l, MvPolynomial.eval (Sum.elim (S.x i) (S'.x j)) (p l)
          = ∑ α, ∑ β, (T c l α β + U d l β α) * mon α (S.x i) * mon β (S'.x j) := fun l => by
        rw [value, hi, hj, ev_apply]
        refine sum_congr rfl fun α _ => ?_
        rw [ev_apply, sum_mul]
        exact sum_congr rfl fun β _ => by ring
      simp only [val, ev_apply, hW, sum_mul, mul_sum]
      symm
      rw [sum_comm]
      refine sum_congr rfl fun α _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun β _ => sum_congr rfl fun l _ => by ring
    have W0 : W = 0 := by
      have two : ∀ j, S'.c j = d → (fun α => ev (S'.x j) (W α)) = 0 := fun j hj =>
        table_zero H.code c _ fun i hi => on i hi j hj
      funext α
      exact table_zero H.code' d _ fun j hj => congrFun (two j hj) α
    exact congrFun (congrFun W0 α) β
  intro l i j
  have z : ∀ α β, T (S.c i) l α β + U (S'.c j) l β α = 0 := fun α β =>
    separate H.prime H.nodes (fun l c => T c l α β) (fun l d => U d l β α) (scalar α β) l (S.c i) (S'.c j)
  rw [value]
  simp only [z]
  rw [show (fun α : Ex (Fin (J - 1) ⊕ Fin e) => ev (S'.x j) (fun _ : Ex (Fin (J - 1) ⊕ Fin e') => (0 : ℝ))) = 0 from
    funext fun _ => map_zero (ev (S'.x j)), map_zero]

end pair

end SGF.CodeRank
