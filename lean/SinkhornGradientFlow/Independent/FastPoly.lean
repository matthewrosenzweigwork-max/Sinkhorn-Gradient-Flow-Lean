module

public import SinkhornGradientFlow.Independent.FastTarget
public import SinkhornGradientFlow.Independent.FastUL

/-! # Lemma `ng:lem:fast` (lines 16784-16795): the terms `J_3, ..., J_49` -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.Fast

open SGF.Ident

variable {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ}

/-- the coordinate vectors -/
abbrev bv (k : Fin (J - 1) ⊕ Fin e) : Blk J e := EuclideanSpace.single k (1 : ℝ)

/-- `∇J_n(q_Z, p)(Z_i) · e_k` -/
def dJm (p : PTwo (Blk J e)) (n : ℕ) (U : Tup S) (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) : ℝ :=
  fderiv ℝ (momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU U).meas p.meas) (Zp i U) (bv k)

/-- `Σ_{n=3}^{49} t^{n-3} ∇J_n(q_Z, p)(Z_i) · e_k` -/
def Pt (p : PTwo (Blk J e)) (t : ℝ) (U : Tup S) (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) : ℝ :=
  ∑ n ∈ Finset.Icc 3 49, t ^ (n - 3) * dJm p n U i k

lemma contDiff_momentJ (q p : Measure (Blk J e)) (E : MvPolynomial (MomentVar (Fin (J - 1) ⊕ Fin e)) ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (momentJ E n q p) := by
  unfold momentJ
  refine ContDiff.sum fun m _ => ContDiff.sum fun α _ => contDiff_const.mul ?_
  unfold monomialAt
  exact contDiff_prod fun i _ => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (J - 1) ⊕ Fin e => ℝ) i).contDiff.pow _

theorem poly_lip (hS : S.IsCode v η) {T : Set ℝ} (hT : ∀ t ∈ T, 0 < t ∧ t ≤ 1) (p : ℝ → PTwo (Blk J e))
    (mom : ∀ β : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, ∃ K, ∀ t ∈ T, |rawMoment (p t).meas β| ≤ K) (R0 : ℝ)
    (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) : UL T R0 fun t (U : Tup S) => Pt (p t) t U i k := by
  classical
  set b := fun k : Fin (J - 1) ⊕ Fin e => (bv k : Blk J e) with hb
  -- the polynomial part
  have cZ : ∀ (i : Fin S.n) (s : Fin (J - 1) ⊕ Fin e), UL T R0 fun _ (U : Tup S) => Zp i U s := fun i s =>
    UL.clm ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (J - 1) ⊕ Fin e => ℝ) s).comp (Zp i))
  have cmon : ∀ (i : Fin S.n) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ),
      UL T R0 fun _ (U : Tup S) => monomialAt α (Zp i U) := fun i α =>
    UL.prod _ fun s _ => (cZ i s).pow _
  have cpoint : ∀ w : MomentVar (Fin (J - 1) ⊕ Fin e),
      UL T R0 fun t (U : Tup S) => momentPoint (qU U).meas (p t).meas w := by
    rintro (β | β)
    · exact (UL.sum univ fun j _ => (UL.const (S.a j)).mul (cmon j β)).congr fun t _ U => rawMoment_qU hS U β
    · exact UL.param (fun t => rawMoment (p t).meas β) (mom β)
  have cJ : ∀ (i : Fin S.n) (k : Fin (J - 1) ⊕ Fin e) (n : ℕ), UL T R0 fun t (U : Tup S) =>
      fderiv ℝ (momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU U).meas (p t).meas) (Zp i U) (b k) := by
    intro i k n
    have h : UL T R0 fun t (U : Tup S) => ∑ m ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder (Fin (J - 1) ⊕ Fin e) m,
        MvPolynomial.eval (momentPoint (qU U).meas (p t).meas)
          (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU (Fin (J - 1) ⊕ Fin e) n))
        * ∑ s, (∏ s' ∈ univ.erase s, Zp i U s' ^ α s') * ((α s : ℝ) * Zp i U s ^ (α s - 1) * b k s) := by
      refine UL.sum _ fun m _ => UL.sum _ fun α _ => (UL.eval cpoint _).mul (UL.sum _ fun s _ => ?_)
      exact (UL.prod _ fun s' _ => (cZ i s').pow _).mul
        (((UL.const _).mul ((cZ i s).pow _)).mul (UL.const _))
    refine h.congr fun t _ U => ?_
    have d : ∀ (c : ℝ) (α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ),
        DifferentiableAt ℝ (fun x : Blk J e => c * monomialAt α x) (Zp i U) := fun c α =>
      ((differentiable_monomialAt α) _).const_mul c
    have e1 : momentJ (Mom.EnU (Fin (J - 1) ⊕ Fin e) n) n (qU U).meas (p t).meas
        = fun x => ∑ m ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder (Fin (J - 1) ⊕ Fin e) m,
          MvPolynomial.eval (momentPoint (qU U).meas (p t).meas)
            (MvPolynomial.pderiv (Sum.inl α) (Mom.EnU (Fin (J - 1) ⊕ Fin e) n)) * monomialAt α x := rfl
    rw [e1, fderiv_fun_sum fun m _ => DifferentiableAt.fun_sum fun α _ => d _ α, sum_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [fderiv_fun_sum fun α _ => d _ α, sum_apply]
    refine sum_congr rfl fun α _ => ?_
    rw [fderiv_const_mul ((differentiable_monomialAt α) _), smul_apply, smul_eq_mul, fderiv_monomialAt]
  refine UL.sum _ fun n _ => (UL.param (fun t => t ^ (n - 3)) ⟨1, fun t ht => ?_⟩).mul (cJ i k n)
  rw [abs_of_nonneg (pow_nonneg (hT t ht).1.le _)]
  exact pow_le_one₀ (hT t ht).1.le (hT t ht).2

end SGF.Fast
