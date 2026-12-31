module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.Gram
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Independent.CodeMoments
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-! # Proposition C.11: the signal of order 49 and the columns with `l = 1` (l. 18087–18102 and 18109–18110) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-! ### The special indices -/

section special
omit [NeZero J]

theorem zPart_special (a b : Fin (J - 1)) : zPart (specialIndex e e' a b) = Finsupp.single (.inl (.inl a)) 24 + Finsupp.single (.inr (.inl b)) 24 := by
  classical
  ext i
  rw [zPart_apply]
  simp only [specialIndex, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add, Sum.inl.injEq]

theorem hPart_special (a b : Fin (J - 1)) : hPart (specialIndex e e' a b) = 1 := by
  classical
  simp only [hPart, specialIndex, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, add_zero, ite_true]

theorem degree_special (a b : Fin (J - 1)) : Finsupp.degree (specialIndex e e' a b) = 49 := by
  rw [degree_eq, hPart_special, zPart_special, map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem special_injective : Function.Injective fun p : Fin (J - 1) × Fin (J - 1) => (specialIndex e e' p.1 p.2 : Ix J e e') := by
  classical
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg (fun α : Ix J e e' => zPart α (.inl (.inl a))) h
  have h2 := congrArg (fun α : Ix J e e' => zPart α (.inr (.inl b))) h
  simp only [zPart_special, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, add_zero, zero_add, ite_true, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
  have e1 : a' = a := by by_contra hne; simp [Ne.symm hne] at h1
  have e2 : b' = b := by by_contra hne; simp [Ne.symm hne] at h2
  rw [e1, e2]

theorem fact_special (a b : Fin (J - 1)) : fact (specialIndex e e' a b : Ix J e e') = (24 ! : ℝ) ^ 2 := by
  classical
  have h2 : ∏ u : Unit, (((specialIndex e e' a b : Ix J e e') (.inr u))! : ℝ) = 1 := by
    rw [Fintype.prod_unique, show (specialIndex e e' a b : Ix J e e') (.inr default) = 1 from hPart_special a b, Nat.factorial_one, Nat.cast_one]
  rw [fact, Finsupp.prod_fintype _ _ fun _ => by simp, Fintype.prod_sum_type, h2, mul_one]
  have h1 : ∀ i : Bx J e e', (specialIndex e e' a b : Ix J e e') (.inl i) = (Finsupp.single (.inl (.inl a)) 24 + Finsupp.single (.inr (.inl b)) 24 : Bx J e e' →₀ ℕ) i := fun i => by
    rw [← zPart_special]; rfl
  simp only [h1, Nat.cast_one, mul_one, Fintype.prod_sum_type, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq,
    Nat.factorial_zero, Finset.prod_const_one]
  rw [Fintype.prod_eq_single a fun i hi => by simp [hi], Fintype.prod_eq_single b fun i hi => by simp [hi]]
  simp [sq]

/-- monomials in one coordinate of each frame -/
theorem monomialAt_two (a b : Fin (J - 1)) (k l : ℕ) (z : EuclideanSpace ℝ (Bx J e e')) :
    monomialAt (Finsupp.single (.inl (.inl a)) k + Finsupp.single (.inr (.inl b)) l) z = z (.inl (.inl a)) ^ k * z (.inr (.inl b)) ^ l := by
  classical
  rw [monomialAt]
  simp only [Fintype.prod_sum_type, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq, pow_zero, Finset.prod_const_one, mul_one]
  rw [Fintype.prod_eq_single a fun i hi => by simp [hi], Fintype.prod_eq_single b fun i hi => by simp [hi]]
  simp

end special

/-- the constraint differences of order at most 49 vanish except at the special indices -/
theorem dF_special (D : Data J e e') (a b : Fin (J - 1)) : D.dF (specialIndex e e' a b) = codeD D.v D.η D.h D.S D.S' a b := by
  have h := ((code_moments D.pair).2.1 1 ⟨zero_le_one, le_rfl⟩).1 a b
  rw [one_mul] at h
  exact h

theorem dF_zero (D : Data J e e') {α : Ix J e e'} (hα : Finsupp.degree α ≤ 49) (h : ∀ a b, α ≠ specialIndex e e' a b) : D.dF α = 0 :=
  ((code_moments D.pair).2.1 1 ⟨zero_le_one, le_rfl⟩).2 α hα h

/-- a sum over the indices of order 49 with the factor `d_α^F` -/
theorem sum_dF (D : Data J e e') (f : Ix J e e' → ℝ) : ∑ α ∈ orders J e e' 49 49, D.dF α * f α = ∑ a, ∑ b, codeD D.v D.η D.h D.S D.S' a b * f (specialIndex e e' a b) := by
  classical
  rw [← Fintype.sum_prod_type' fun a b => codeD D.v D.η D.h D.S D.S' a b * f (specialIndex e e' a b)]
  have h1 : (Finset.univ.image fun p : Fin (J - 1) × Fin (J - 1) => (specialIndex e e' p.1 p.2 : Ix J e e')) ⊆ orders J e e' 49 49 := fun α hα => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hα
    exact mem_orders.2 ⟨(degree_special _ _).ge, (degree_special _ _).le⟩
  rw [← Finset.sum_subset h1 fun α hα hn => by
    rw [D.dF_zero (mem_orders.1 hα).2 fun a b h => hn (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, h.symm⟩), zero_mul], Finset.sum_image fun p _ q _ h => special_injective h]
  exact Finset.sum_congr rfl fun p _ => by rw [D.dF_special]

/-! ### Functions of the site pair in the range of the columns with `l = 1` -/

variable (s : D.Selection)

/-- the functions of the site pair that are combinations of the columns with `l = 1` -/
def flatRange : Submodule ℝ ((Fin D.S.n × Fin D.S'.n) → ℝ) where
  carrier := {f | ∃ b : s.idxR → ℝ, (∀ γ : s.idxR, b γ ≠ 0 → hPart (γ : Ix J e e') = 1) ∧ ∀ ij H, ∑ γ : s.idxR, b γ * dLast (γ : Ix J e e') (D.at' ij H) = f ij}
  zero_mem' := ⟨0, fun γ h => absurd rfl h, fun ij H => by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hf⟩ ⟨b', hb', hg⟩
    refine ⟨b + b', fun γ h => ?_, fun ij H => ?_⟩
    · by_cases h1 : b γ = 0
      · exact hb' γ fun h2 => h (by rw [Pi.add_apply, h1, h2, add_zero])
      · exact hb γ h1
    · rw [Pi.add_apply, ← hf ij H, ← hg ij H, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun γ _ => by rw [Pi.add_apply, add_mul]
  smul_mem' := by
    rintro r f ⟨b, hb, hf⟩
    refine ⟨r • b, fun γ h => hb γ fun h2 => h (by rw [Pi.smul_apply, h2, smul_zero]), fun ij H => ?_⟩
    rw [Pi.smul_apply, ← hf ij H, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem single_column {γ : Ix J e e'} (hγ : γ ∈ s.idxR) (r : ℝ) (ij H) :
    ∑ γ' : s.idxR, (if (γ' : Ix J e e') = γ then r else 0) * dLast (γ' : Ix J e e') (D.at' ij H) = r * dLast γ (D.at' ij H) := by
  classical
  rw [Fintype.sum_eq_single ⟨γ, hγ⟩ fun γ' h => by rw [ite_eq_right fun h' => h (Subtype.ext h'), zero_mul]]
  simp

/-- the monomials of order at most 47 -/
theorem siteVal_mem {β : Bx J e e' →₀ ℕ} (hβ : Finsupp.degree β ≤ 47) : D.siteVal β ∈ flatRange s := by
  classical
  have key : ∀ β ∈ s.sel, Finsupp.degree β ≤ 47 → D.siteVal β ∈ flatRange s := fun β h h47 => by
    have hm : mkIx β 1 ∈ s.idxR := s.mem_idxR.2 ⟨mem_orders.2 (by rw [degree_eq, zPart_mkIx, hPart_mkIx]; omega), by rwa [zPart_mkIx], le_of_eq (hPart_mkIx β 1).symm⟩
    refine ⟨fun γ' => if (γ' : Ix J e e') = mkIx β 1 then 1 else 0, fun γ hγ => ?_, fun ij H => ?_⟩
    · by_cases h1 : (γ : Ix J e e') = mkIx β 1
      · rw [h1, hPart_mkIx]
      · exact absurd (ite_eq_right h1) hγ
    · rw [single_column s hm, D.dLast_at', zPart_mkIx, hPart_mkIx]
      simp
  by_cases h : β ∈ s.sel
  · exact key β h hβ
  · have e1 : D.siteVal β = ∑ β' ∈ s.sel with Finsupp.degree β' ≤ Finsupp.degree β, s.c β β' • D.siteVal β' := by
      funext ij
      rw [Finset.sum_apply]
      exact s.repl β h (hβ.trans (by norm_num)) ij
    rw [e1]
    refine Submodule.sum_mem _ fun β' h' => Submodule.smul_mem _ _ ?_
    rw [Finset.mem_filter] at h'
    exact key β' h'.1 (h'.2.trans hβ)

/-- products of polynomials in one coordinate of each frame -/
theorem poly_mem {p q : Polynomial ℤ} (h : p.natDegree + q.natDegree ≤ 47) (a b : Fin (J - 1)) :
    (fun ij : Fin D.S.n × Fin D.S'.n => Polynomial.aeval (D.S.x ij.1 (.inl a)) p * Polynomial.aeval (D.S'.x ij.2 (.inl b)) q) ∈ flatRange s := by
  have e1 : (fun ij : Fin D.S.n × Fin D.S'.n => Polynomial.aeval (D.S.x ij.1 (.inl a)) p * Polynomial.aeval (D.S'.x ij.2 (.inl b)) q) =
      ∑ k ∈ Finset.range (p.natDegree + 1), ∑ l ∈ Finset.range (q.natDegree + 1), ((p.coeff k : ℝ) * (q.coeff l : ℝ)) •
        D.siteVal (Finsupp.single (.inl (.inl a)) k + Finsupp.single (.inr (.inl b)) l) := by
    funext ij
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [siteVal, monomialAt_two, zsmul_eq_mul, zsmul_eq_mul]
    change _ = _ * (D.S.x ij.1 (.inl a) ^ k * D.S'.x ij.2 (.inl b) ^ l)
    ring
  rw [e1]
  refine Submodule.sum_mem _ fun k hk => Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (siteVal_mem s ?_)
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have := Finset.mem_range_succ_iff.1 hk
  have := Finset.mem_range_succ_iff.1 hl
  omega

/-- `T₀` has degree at most 47 -/
theorem T0_mem : D.T0 ∈ flatRange s := by
  set r : Polynomial ℤ := Polynomial.hermite 24 - Polynomial.X ^ 24 with hr
  have d : r.natDegree ≤ 23 := by
    by_cases h0 : r = 0
    · rw [h0, Polynomial.natDegree_zero]; norm_num
    refine Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h0).2 ?_)
    have h1 : (Polynomial.hermite 24).degree = ((24 : ℕ) : WithBot ℕ) := Polynomial.degree_hermite 24
    have h2 : (Polynomial.X ^ 24 : Polynomial ℤ).degree = ((24 : ℕ) : WithBot ℕ) := Polynomial.degree_X_pow 24
    exact (Polynomial.degree_sub_lt (h1.trans h2.symm) (Polynomial.hermite_monic 24).ne_zero (by rw [(Polynomial.hermite_monic 24).leadingCoeff, (Polynomial.monic_X_pow 24).leadingCoeff])).trans_eq h1
  have hX : (Polynomial.X ^ 24 : Polynomial ℤ).natDegree = 24 := Polynomial.natDegree_X_pow 24
  have he : ∀ x : ℝ, hermite24 x = x ^ 24 + Polynomial.aeval x r := fun x => by
    rw [hermite24, hr, map_sub, map_pow, Polynomial.aeval_X]; ring
  have e1 : D.T0 = ((24 ! : ℝ) ^ 2)⁻¹ • ∑ a, ∑ b, codeD D.v D.η D.h D.S D.S' a b •
      ((-1 : ℝ) • ((fun ij : Fin D.S.n × Fin D.S'.n => Polynomial.aeval (D.S.x ij.1 (.inl a)) (Polynomial.X ^ 24 : Polynomial ℤ) * Polynomial.aeval (D.S'.x ij.2 (.inl b)) r) +
        (fun ij : Fin D.S.n × Fin D.S'.n => Polynomial.aeval (D.S.x ij.1 (.inl a)) r * Polynomial.aeval (D.S'.x ij.2 (.inl b)) (Polynomial.X ^ 24 : Polynomial ℤ)) +
        fun ij : Fin D.S.n × Fin D.S'.n => Polynomial.aeval (D.S.x ij.1 (.inl a)) r * Polynomial.aeval (D.S'.x ij.2 (.inl b)) r)) := by
    funext ij
    rw [T0, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, he, map_pow, Polynomial.aeval_X]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e1]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
  exact Submodule.add_mem _ (Submodule.add_mem _ (poly_mem s (by omega) a b) (poly_mem s (by omega) a b)) (poly_mem s (by omega) a b)

/-- **l. 18087–18102 and 18109–18110**: the signal and the columns with `l = 1`; `H` is in the range of `C(H)` -/
theorem signal_split :
    (∀ α ∈ orders J e e' 49 49, D.dF α ≠ 0 → hPart α = 1) ∧
    (∀ ij H, ∑ α ∈ orders J e e' 49 49, D.dF α / fact α * dLast α (D.at' ij H) = D.kappa * nodeF D.h D.S D.S' ij + D.T0 ij) ∧
    ∃ b b' : s.idxR → ℝ, (∀ γ : s.idxR, b γ ≠ 0 → hPart (γ : Ix J e e') = 1) ∧ ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (w : Λ.Ω),
      Λ.colMap s H b w = D.T0 (Λ.lab w).1 ∧ Λ.colMap s H b' w = H w := by
  classical
  refine ⟨fun α hα h => ?_, fun ij H => ?_, ?_⟩
  · by_contra h1
    exact h (D.dF_zero (mem_orders.1 hα).2 fun a b h2 => h1 (h2 ▸ hPart_special a b))
  · have h1 : ∀ α : Ix J e e', D.dF α / fact α * dLast α (D.at' ij H) = D.dF α * ((fact α)⁻¹ * dLast α (D.at' ij H)) := fun α => by ring
    simp only [h1]
    rw [D.sum_dF, kappa, ← (code_moments D.pair).2.2 ij.1 ij.2, T0, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fact_special, D.dLast_at', hPart_special, zPart_special, siteVal, monomialAt_two]
    change _ * (_ * (((1 : ℕ) : ℝ) * (D.S.x ij.1 (.inl a) ^ 24 * D.S'.x ij.2 (.inl b) ^ 24) * H ^ (1 - 1))) = _
    simp only [Nat.cast_one, Nat.sub_self, pow_zero]
    ring
  · obtain ⟨b, hb, h⟩ := T0_mem s
    have h2 : mkIx (0 : Bx J e e' →₀ ℕ) 2 ∈ s.idxR := s.mem_idxR.2 ⟨mem_orders.2 (by rw [degree_eq, zPart_mkIx, hPart_mkIx, map_zero]; omega), by rw [zPart_mkIx]; exact s.zero_mem, by rw [hPart_mkIx]; norm_num⟩
    refine ⟨b, fun γ' => if (γ' : Ix J e e') = mkIx 0 2 then 1 / 2 else 0, hb, fun Λ H w => ⟨h _ _, (single_column s h2 _ _ _).trans ?_⟩⟩
    rw [D.dLast_at', zPart_mkIx, hPart_mkIx, siteVal, monomialAt_zero]
    norm_num
    ring

end SGF.SlowText.Data
