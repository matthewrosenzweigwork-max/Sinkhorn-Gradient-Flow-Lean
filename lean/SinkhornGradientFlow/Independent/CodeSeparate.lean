module

public import SinkhornGradientFlow.DefsB.Rest4
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Fourier.ZMod

/-! # Lemma `ng:lem:code-rank` (line 16654): separating the two groups at `ρ = 1`

The scalar part of the proof: polynomial uniqueness at the nodes, and the Fourier transform over
`ℤ / J` with Lemma `ng:lem:code-quadrature`. -/

@[expose] public section

open MeasureTheory Finset Polynomial SGF
open scoped Real

noncomputable section

namespace SGF.CodeRank

variable {J : ℕ} [NeZero J] {B : ℝ} {h : ZMod J → ℝ}

/-- the quadrature needs more than `52` nodes -/
lemma card_nodes (Jp : J.Prime) (N : IsNodes J B h) : 52 < J := by
  by_contra le
  have : Fact J.Prime := ⟨Jp⟩
  set P : ℂ[X] := ∏ s : ZMod J, (X - C (h s : ℂ)) with hP
  have deg : P.natDegree ≤ 52 := by
    rw [hP, natDegree_finsetProd_X_sub_C_eq_card, card_univ, ZMod.card]
    omega
  have vanish : ∀ s : ZMod J, P.eval (h s : ℂ)
      + Complex.exp (2 * Real.pi * Complex.I * ((1 : ZMod J) * s : ZMod J).val / J) * (0 : ℂ[X]).eval (h s : ℂ)
        = 0 := fun s => by
    rw [eval_zero, mul_zero, add_zero, hP, eval_prod]
    exact prod_eq_zero (mem_univ s) (by simp)
  have := (N.phases 1 one_ne_zero P 0 deg (by simp) vanish).1
  exact (monic_prod_X_sub_C (fun s : ZMod J => (h s : ℂ)) univ).ne_zero this

/-- a combination of the powers `y^0, …, y^47` vanishing at all nodes is zero -/
lemma coeff_of_nodes (Jp : J.Prime) (N : IsNodes J B h) {R : Type} [CommRing R] [IsDomain R] (f : ℝ →+* R)
    (finj : Function.Injective f) (a : Fin 48 → R) (ha : ∀ s, ∑ l : Fin 48, a l * f (h s) ^ (l : ℕ) = 0) :
    ∀ l, a l = 0 := by
  set p : R[X] := ∑ l : Fin 48, C (a l) * X ^ (l : ℕ) with hp
  have deg : p.natDegree ≤ 47 := by
    refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := l.isLt; omega)
  have p0 : p = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (finj.comp N.injective) (fun s => ?_) ?_
    · simp only [Function.comp_apply, hp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact ha s
    · rw [ZMod.card]
      have := card_nodes Jp N
      omega
  intro l
  have : p.coeff (l : ℕ) = a l := by
    rw [hp, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single l (fun m _ hm => if_neg fun e => hm (Fin.ext e.symm))
      (fun h => absurd (mem_univ _) h), if_pos rfl]
  rw [← this, p0, coeff_zero]

/-- the character `s ↦ e^{2πis/J}` -/
def ch (m : ZMod J) : ℂ := ZMod.stdAddChar m

lemma ch_eq (m : ZMod J) : ch m = Complex.exp (2 * Real.pi * Complex.I * m.val / J) := by
  rw [ch, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma sum_ch (b : ZMod J) : ∑ n : ZMod J, ch (n * b) = if b = 0 then (J : ℂ) else 0 := by
  have := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar J)
  rw [ZMod.card] at this
  unfold ch
  rw [this]
  split_ifs <;> simp

lemma ch_add (a b : ZMod J) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ a b

/-- the transform `Σ_c e^{-2πinc/J} t_c` -/
def hat (t : ZMod J → ℝ) (n : ZMod J) : ℂ := ∑ c, ch (-(n * c)) * (t c : ℂ)

lemma inversion (t : ZMod J → ℝ) (c : ZMod J) : ∑ n, ch (n * c) * hat t n = J * (t c : ℂ) := by
  simp only [hat, mul_sum]
  rw [sum_comm]
  have e : ∀ c' n : ZMod J, ch (n * c) * (ch (-(n * c')) * (t c' : ℂ)) = ch (n * (c - c')) * (t c' : ℂ) := by
    intro c' n
    rw [← mul_assoc, ← ch_add]
    congr 2; ring
  simp only [e, ← sum_mul, sum_ch, ite_mul, zero_mul, sub_eq_zero]
  rw [sum_ite_eq, if_pos (mem_univ _)]

/-- **separation of the two groups**: `Σ_l (l+1) h_{c+d}^l (t_{l,c} + u_{l,d}) = 0` for all `c, d` forces
`t_{l,c} + u_{l,d} = 0` -/
theorem separate (Jp : J.Prime) (N : IsNodes J B h) (t u : Fin 48 → ZMod J → ℝ)
    (hyp : ∀ c d, ∑ l : Fin 48, ((l : ℝ) + 1) * h (c + d) ^ (l : ℕ) * (t l c + u l d) = 0) :
    ∀ l c d, t l c + u l d = 0 := by
  have : Fact J.Prime := ⟨Jp⟩
  have J0 : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  -- the transform in `c`
  have trans : ∀ n s : ZMod J, ∑ l : Fin 48, ((l : ℂ) + 1) * (h s : ℂ) ^ (l : ℕ)
      * (hat (t l) n + ch (-(n * s)) * hat (u l) (-n)) = 0 := by
    intro n s
    have refl : ∀ l, ch (-(n * s)) * hat (u l) (-n) = ∑ c, ch (-(n * c)) * (u l (s - c) : ℂ) := by
      intro l
      rw [hat, mul_sum, ← Equiv.sum_comp (Equiv.subLeft s) (fun d => ch (-(n * s)) * (ch (-(-n * d)) * (u l d : ℂ)))]
      refine sum_congr rfl fun c _ => ?_
      rw [Equiv.subLeft_apply, ← mul_assoc, ← ch_add]
      congr 2; ring
    have e0 : ∀ c, ∑ l : Fin 48, ((l : ℂ) + 1) * (h s : ℂ) ^ (l : ℕ) * ((t l c : ℂ) + (u l (s - c) : ℂ)) = 0 := by
      intro c
      have := hyp c (s - c)
      rw [add_sub_cancel] at this
      exact_mod_cast this
    have : ∑ c, ch (-(n * c)) * ∑ l : Fin 48, ((l : ℂ) + 1) * (h s : ℂ) ^ (l : ℕ)
        * ((t l c : ℂ) + (u l (s - c) : ℂ)) = 0 := sum_eq_zero fun c _ => by rw [e0, mul_zero]
    rw [← this]
    simp only [refl]
    simp only [hat, ← sum_add_distrib, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun c _ => by ring
  -- nonzero frequencies, by the quadrature
  have nz : ∀ n : ZMod J, n ≠ 0 → ∀ l, hat (t l) n = 0 ∧ hat (u l) (-n) = 0 := by
    intro n n0 l
    set P : ℂ[X] := ∑ l : Fin 48, C (((l : ℂ) + 1) * hat (t l) n) * X ^ (l : ℕ) with hP
    set Q : ℂ[X] := ∑ l : Fin 48, C (((l : ℂ) + 1) * hat (u l) (-n)) * X ^ (l : ℕ) with hQ
    have deg : ∀ a : Fin 48 → ℂ, (∑ l : Fin 48, C (a l) * X ^ (l : ℕ)).natDegree ≤ 52 := fun a => by
      refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := l.isLt; omega)
    have coeff : ∀ (a : Fin 48 → ℂ) (l : Fin 48), (∑ m : Fin 48, C (a m) * X ^ (m : ℕ)).coeff (l : ℕ) = a l := by
      intro a l
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [sum_eq_single l (fun m _ hm => if_neg fun e => hm (Fin.ext e.symm))
        (fun h => absurd (mem_univ _) h), if_pos rfl]
    have vanish : ∀ s : ZMod J, P.eval (h s : ℂ)
        + Complex.exp (2 * Real.pi * Complex.I * ((-n) * s : ZMod J).val / J) * Q.eval (h s : ℂ) = 0 := by
      intro s
      rw [← ch_eq, neg_mul, ← trans n s]
      simp only [hP, hQ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    have := N.phases (-n) (neg_ne_zero.2 n0) P Q (deg _) (deg _) vanish
    have l1 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l : ℕ)
    constructor
    · have c := coeff (fun l => ((l : ℂ) + 1) * hat (t l) n) l
      rw [← hP, this.1, coeff_zero] at c
      exact (mul_eq_zero.1 c.symm).resolve_left l1
    · have c := coeff (fun l => ((l : ℂ) + 1) * hat (u l) (-n)) l
      rw [← hQ, this.2, coeff_zero] at c
      exact (mul_eq_zero.1 c.symm).resolve_left l1
  -- frequency zero, by polynomial uniqueness
  have z : ∀ l, hat (t l) 0 + hat (u l) 0 = 0 := by
    have key := coeff_of_nodes Jp N Complex.ofRealHom Complex.ofReal_injective
      (fun l => ((l : ℂ) + 1) * (hat (t l) 0 + hat (u l) 0)) (fun s => by
        rw [← trans 0 s]
        refine sum_congr rfl fun l _ => ?_
        have c0 : ch (0 : ZMod J) = 1 := by simp [ch]
        simp only [zero_mul, neg_zero, c0, one_mul, Complex.ofRealHom_eq_coe]
        ring)
    intro l
    have l1 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l : ℕ)
    exact (mul_eq_zero.1 (key l)).resolve_left l1
  -- inversion
  have flat : ∀ (t : ZMod J → ℝ), (∀ n : ZMod J, n ≠ 0 → hat t n = 0) → ∀ c, (J : ℂ) * (t c : ℂ) = hat t 0 := by
    intro t ht c
    rw [← inversion t c, sum_eq_single 0 (fun n _ hn => by rw [ht n hn, mul_zero])
      (fun h => absurd (mem_univ _) h)]
    simp [ch]
  intro l c d
  have a := flat (t l) (fun n hn => (nz n hn l).1) c
  have b := flat (u l) (fun n hn => by
    have := (nz (-n) (neg_ne_zero.2 hn) l).2
    rwa [neg_neg] at this) d
  have : (J : ℂ) * ((t l c : ℂ) + (u l d : ℂ)) = 0 := by rw [mul_add, a, b, z]
  exact_mod_cast (mul_eq_zero.1 this).resolve_left J0

end SGF.CodeRank
