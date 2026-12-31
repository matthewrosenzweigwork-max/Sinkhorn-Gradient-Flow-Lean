module

public import SinkhornGradientFlow.Independent.ArrayRef
public import SinkhornGradientFlow.Independent.ArrayWitness
public import SinkhornGradientFlow.Independent.ArrayMoments
public import Mathlib.Combinatorics.Nullstellensatz

/-! # Lemma `ng:lem:code-array` (line 15969): the sites, their moments and group defects

Special coordinates are roots of `He_24 - η v_{cb}`; the transverse positions of each group and
each grid point carry the same moments up to degree `24`. -/

@[expose] public section

open Finset Matrix MvPolynomial Polynomial
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.CodeArr

/-! ## two facts on polynomials -/

lemma totalDegree_aeval_le {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (R : MvPolynomial σ ℝ) : (aeval f R).totalDegree ≤ R.totalDegree := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left _ (hf i)).trans (le_of_eq (mul_one _))

/-- points with independent monomials of degree `24` are unisolvent -/
lemma eq_zero_of_vanish {T : Type*} [Fintype T] {d : ℕ} (z : T → Fin d → ℝ)
    (s : Function.Surjective (Phi ex24 z).mulVec) (R : MvPolynomial (Fin d) ℝ) (deg : R.totalDegree ≤ 24)
    (h : ∀ t, MvPolynomial.eval (z t) R = 0) : R = 0 := by
  classical
  set e : Idx24 d → Fin d →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm (ex24 β) with he
  have einj : Function.Injective e := fun a b h => ex24_inj (Finsupp.equivFunOnFinite.symm.injective h)
  set c : Idx24 d → ℝ := fun β => R.coeff (e β) with hc
  have sub : R.support ⊆ univ.image e := by
    intro m hm
    have tot : m.degree ≤ 24 := (degree_le_totalDegree hm).trans deg
    have le : ∀ b, m b < 25 := fun b => Nat.lt_succ_of_le ((Finsupp.le_degree b m).trans tot)
    refine mem_image.2 ⟨⟨fun b => ⟨m b, le b⟩, ?_⟩, mem_univ _, Finsupp.ext fun b => rfl⟩
    have : ∑ b, m b = m.degree := (Finsupp.degree_eq_sum m).symm
    exact this ▸ tot
  have rep : R = ∑ β, MvPolynomial.monomial (e β) (c β) := by
    conv_lhs => rw [R.as_sum]
    rw [sum_subset sub fun m _ hm => by rw [notMem_support_iff.1 hm, map_zero], sum_image einj.injOn]
  have zt : (Phi ex24 z)ᵀ *ᵥ c = 0 := by
    funext t
    have := h t
    rw [rep, map_sum] at this
    rw [Pi.zero_apply, ← this]
    refine sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm]
    rfl
  obtain ⟨a, ha⟩ := s c
  have cc : c ⬝ᵥ c = 0 := by
    conv_lhs => arg 2; rw [← ha]
    rw [dotProduct_mulVec, ← mulVec_transpose, zt, zero_dotProduct]
  have c0 := dotProduct_self_eq_zero.1 cc
  rw [rep]
  exact sum_eq_zero fun β _ => by rw [c0, Pi.zero_apply, map_zero]

/-! ## the grid of special coordinates -/

section grid

variable {J : ℕ} (i0 : Fin (J - 1))

/-- one of each pair of opposite grid points -/
abbrev Half := {k : Fin (J - 1) → Fin 24 // (k i0 : ℕ) < 12}

/-- the special coordinates of the grid point `k` for the values `w` -/
def upt (w : Fin (J - 1) → ℝ) (k : Fin (J - 1) → Fin 24) : Fin (J - 1) → ℝ := fun b => gr (w b) (k b)

/-- its weight -/
def wpt (w : Fin (J - 1) → ℝ) (k : Fin (J - 1) → Fin 24) : ℝ := ∏ b, gw' (w b) (k b)

def rv (k : Fin (J - 1) → Fin 24) : Fin (J - 1) → Fin 24 := fun b => (k b).rev

lemma upt_rv {w : Fin (J - 1) → ℝ} (hw : ∀ b, |w b| < 1) (k : Fin (J - 1) → Fin 24) :
    upt w (rv k) = -upt w k := funext fun b => gr_rev (hw b) (k b)

lemma wpt_rv {w : Fin (J - 1) → ℝ} (hw : ∀ b, |w b| < 1) (k : Fin (J - 1) → Fin 24) :
    wpt w (rv k) = wpt w k := prod_congr rfl fun b _ => gw_rev (hw b) (k b)

lemma sum_full (F : (Fin (J - 1) → Fin 24) → ℝ) :
    ∑ k, F k = ∑ k : Half i0, (F k.1 + F (rv k.1)) := by
  classical
  have half : ∀ F' : (Fin (J - 1) → Fin 24) → ℝ,
      ∑ k : Half i0, F' k.1 = ∑ k ∈ univ.filter (fun k : Fin (J - 1) → Fin 24 => (k i0 : ℕ) < 12), F' k :=
    fun F' => (sum_subtype _ (fun _ => by simp) F').symm
  have other : ∑ k ∈ univ.filter (fun k : Fin (J - 1) → Fin 24 => ¬ (k i0 : ℕ) < 12), F k
      = ∑ k ∈ univ.filter (fun k : Fin (J - 1) → Fin 24 => (k i0 : ℕ) < 12), F (rv k) := by
    have inv : ∀ k : Fin (J - 1) → Fin 24, rv (rv k) = k := fun k => funext fun b => Fin.rev_rev _
    have flip : ∀ k : Fin (J - 1) → Fin 24, ((rv k) i0 : ℕ) = 23 - (k i0 : ℕ) := fun k => by
      change ((k i0).rev : ℕ) = _
      rw [Fin.val_rev]; omega
    refine sum_nbij' rv rv (fun k hk => ?_) (fun k hk => ?_) (fun k _ => inv k) (fun k _ => inv k)
      (fun k _ => by rw [inv])
    · have := (mem_filter.1 hk).2
      have := (k i0).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [flip]; omega
    · have := (mem_filter.1 hk).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [flip]; omega
  rw [sum_add_distrib, half F, half fun k => F (rv k), ← other, sum_filter_add_sum_filter_not]

/-- the product of the one-dimensional quadratures as a sum over half the grid -/
lemma prod_gM {w : Fin (J - 1) → ℝ} (hw : ∀ b, |w b| < 1) (a : Fin (J - 1) → ℕ) :
    ∏ b, gM (w b) (a b)
      = (1 + (-1) ^ (∑ b, a b)) * ∑ k : Half i0, wpt w k.1 * ∏ b, upt w k.1 b ^ a b := by
  have full : ∏ b, gM (w b) (a b) = ∑ k : Fin (J - 1) → Fin 24, wpt w k * ∏ b, upt w k b ^ a b := by
    simp only [gM]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun k _ => by rw [wpt, ← prod_mul_distrib]; rfl
  rw [full, sum_full i0, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : ∏ b, upt w (rv k.1) b ^ a b = (-1) ^ (∑ b, a b) * ∏ b, upt w k.1 b ^ a b := by
    rw [upt_rv hw]
    exact neg_prod_pow _ _
  rw [wpt_rv hw, e]
  ring

lemma He_gr_sign {w z : ℝ} (hw : |w| < 1) (k : Fin 24) (h : z = gr w k ∨ z = -gr w k) :
    (He 24).eval z = w := by
  rcases h with rfl | rfl
  · exact (gr_spec hw k).2
  · rw [← gr_rev hw]; exact (gr_spec hw _).2

end grid

/-! ## the data of an array -/

/-- the choices made: the values `η v_c`, the transverse positions and their weights -/
structure Data (J e n : ℕ) [NeZero J] where
  i0 : Fin (J - 1)
  v : ZMod J → E (J - 1)
  η : ℝ
  Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ
  A : ZMod J × Half i0 → Fin n × Bool → ℝ

namespace Data

variable {J e n : ℕ} [NeZero J] (D : Data J e n)

abbrev Grp := ZMod J × Half D.i0

def w (c : ZMod J) : Fin (J - 1) → ℝ := fun b => D.η * D.v c b

def y (g : D.Grp) (q : Fin n × Bool) : Blk J e := WithLp.toLp 2 (Sum.elim (upt (D.w g.1) g.2.1) (D.Z g q))

abbrev Site := (D.Grp × (Fin n × Bool)) × Bool

def pos (s : D.Site) : Blk J e := if s.2 then D.y s.1.1 s.1.2 else -D.y s.1.1 s.1.2

def wt (s : D.Site) : ℝ := (J : ℝ)⁻¹ * wpt (D.w s.1.1.1) s.1.1.2.1 * D.A s.1.1 s.1.2

def num : ℕ := Fintype.card D.Site

def es : D.Site ≃ Fin D.num := Fintype.equivFin _

def flip : Equiv.Perm D.Site := (Equiv.refl _).prodCongr Equiv.boolNot

def arr : SiteArray J e where
  n := D.num
  x i := D.pos (D.es.symm i)
  a i := D.wt (D.es.symm i)
  c i := (D.es.symm i).1.1.1
  opp := (D.es.symm.trans D.flip).trans D.es

lemma opp_es (s : D.Site) : D.arr.opp (D.es s) = D.es (s.1, !s.2) := by
  change D.es (D.flip (D.es.symm (D.es s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma x_es (s : D.Site) : D.arr.x (D.es s) = D.pos s := by
  change D.pos (D.es.symm (D.es s)) = _
  rw [Equiv.symm_apply_apply]

lemma sum_sites (F : Fin D.num → ℝ) : ∑ i, F i = ∑ s, F (D.es s) := (D.es.sum_comp F).symm

/-- what is assumed of the data -/
structure Good (m : (Fin e → ℕ) → ℝ) : Prop where
  small : ∀ c b, |D.w c b| < 1
  wpos : ∀ c b k, 0 < gw' (D.w c b) k
  Apos : ∀ g q, 0 < D.A g q
  full : ∀ g, Function.Surjective (Phi ex24 (D.Z g)).mulVec
  mom : ∀ g (β : Fin e → ℕ), ∑ l, β l ≤ 24 → ∑ q, D.A g q * ∏ l, D.Z g q l ^ β l = m β
  odd : ∀ β : Fin e → ℕ, Odd (∑ l, β l) → m β = 0
  low : ∀ β : Fin e → ℕ, ∑ l, β l ≤ 2 → m β = ∏ l, gmom (β l)

variable (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ)

/-- the transverse moments of a group -/
def mu (g : D.Grp) : ℝ := ∑ q, D.A g q * ∏ l, D.Z g q l ^ α (.inr l)

/-- `J` times the sum over one group -/
def G (c : ZMod J) : ℝ := J * ∑ i, if D.arr.c i = c then D.arr.a i * monomialAt α (D.arr.x i) else 0

lemma mono_y (g : D.Grp) (q : Fin n × Bool) : monomialAt α (D.y g q)
    = (∏ b, upt (D.w g.1) g.2.1 b ^ α (.inl b)) * ∏ l, D.Z g q l ^ α (.inr l) := by
  rw [monomialAt, Fintype.prod_sum_type]
  rfl

lemma mono_neg (x : Blk J e) : monomialAt α (-x)
    = (-1) ^ (∑ b, α (.inl b) + ∑ l, α (.inr l)) * monomialAt α x := by
  have : (-1 : ℝ) ^ (∑ b, α (.inl b) + ∑ l, α (.inr l)) = ∏ s, (-1 : ℝ) ^ α s := by
    rw [prod_pow_eq_pow_sum, Fintype.sum_sum_type]
  rw [this, monomialAt, monomialAt, ← prod_mul_distrib]
  exact prod_congr rfl fun s _ => by rw [show (-x) s = -(x s) from rfl, neg_pow]

lemma G_eq (c : ZMod J) : D.G α c = (1 + (-1) ^ (∑ b, α (.inl b) + ∑ l, α (.inr l))) *
    ∑ k : Half D.i0, wpt (D.w c) k.1 * (∏ b, upt (D.w c) k.1 b ^ α (.inl b)) * D.mu α (c, k) := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have term : ∀ i, (if D.arr.c (D.es i) = c then D.arr.a (D.es i) * monomialAt α (D.arr.x (D.es i)) else 0)
      = if i.1.1.1 = c then D.wt i * monomialAt α (D.pos i) else 0 := fun i => by
    have a : D.arr.a (D.es i) = D.wt i := by
      change D.wt (D.es.symm (D.es i)) = _
      rw [Equiv.symm_apply_apply]
    have c' : D.arr.c (D.es i) = i.1.1.1 := by
      change (D.es.symm (D.es i)).1.1.1 = _
      rw [Equiv.symm_apply_apply]
    rw [a, c', x_es]
  rw [G]
  refine (congrArg _ (D.sum_sites fun i => if D.arr.c i = c then D.arr.a i * monomialAt α (D.arr.x i) else 0)).trans ?_
  simp_rw [term]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_eq_single c (fun c' _ h => sum_eq_zero fun k _ => sum_eq_zero fun q _ => sum_eq_zero fun σ _ => if_neg h)
    (fun h => absurd (mem_univ _) h)]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mu, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [Fintype.sum_bool, if_true, pos, wt, Bool.false_eq_true, if_false]
  rw [mono_neg, mono_y]
  field_simp

variable {D α} {m : (Fin e → ℕ) → ℝ}

lemma G_value (h : D.Good m) (deg : ∑ l, α (.inr l) ≤ 24) (c : ZMod J) :
    D.G α c = m (fun l => α (.inr l)) * ∏ b, gM (D.w c b) (α (.inl b)) := by
  have mu : ∀ k, D.mu α (c, k) = m (fun l => α (.inr l)) := fun k => h.mom (c, k) _ deg
  rw [G_eq, prod_gM D.i0 (h.small c)]
  simp_rw [mu]
  rw [← sum_mul]
  rcases Nat.even_or_odd (∑ l, α (.inr l)) with ev | od
  · rw [pow_add, ev.neg_one_pow, mul_one]; ring
  · rw [h.odd _ od]; ring

/-- the total moment -/
lemma total_eq : ∑ i, D.arr.a i * monomialAt α (D.arr.x i) = (J : ℝ)⁻¹ * ∑ c, D.G α c := by
  have J0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  simp only [G]
  rw [← mul_sum, inv_mul_cancel_left₀ J0, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _)]

lemma defect_eq (c : ZMod J) : D.arr.groupDefect c α = D.G α c - (J : ℝ)⁻¹ * ∑ c', D.G α c' := by
  rw [← total_eq]
  rfl

end Data

end SGF.CodeArr
