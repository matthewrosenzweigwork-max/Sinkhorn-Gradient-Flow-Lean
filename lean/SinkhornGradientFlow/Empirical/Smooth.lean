module
public import SinkhornGradientFlow.Empirical.SelfSystem
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The self payoff of labelled points is smooth, for Proposition 3.5

The implicit function theorem for the finite system of `SelfSystem`; manuscript lines 3412–3425. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

theorem contDiff_selfRow (ε : Coeff) :
    ContDiff ℝ 2 fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2 := by
  refine contDiff_pi.2 fun i => ?_
  unfold selfRow selfTable
  have h1 : ∀ j : Fin N, ContDiff ℝ 2 fun z : (Fin N → V) × (Fin N → ℝ) => z.1 j := fun j =>
    contDiff_pi.1 contDiff_fst j
  have h2 : ∀ j : Fin N, ContDiff ℝ 2 fun z : (Fin N → V) × (Fin N → ℝ) => z.2 j := fun j =>
    contDiff_pi.1 contDiff_snd j
  refine contDiff_const.mul (ContDiff.sum fun j _ => ?_)
  exact ((((h1 i).inner ℝ (h1 j)).sub (h2 i)).sub (h2 j)).div_const _ |>.exp

/-- the derivative of the row sums in the potentials -/
theorem fderiv_selfRow_inr (ε : Coeff) (Z : Fin N → V) (u v : Fin N → ℝ) (i : Fin N) :
    (fderiv ℝ (fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2) (Z, u) ∘L .inr ℝ (Fin N → V) (Fin N → ℝ)) v i =
      -(ε.1)⁻¹ * ((N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * (v i + v j)) := by
  set L := fderiv ℝ (fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2) (Z, u) with hL
  have h1 : HasFDerivAt (fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2) L (Z, u + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_selfRow ε).differentiable two_ne_zero _).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (Z, u + t • v)) ((0 : Fin N → V), v) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h3 : HasDerivAt (fun t : ℝ => selfRow ε Z (u + t • v)) (L (0, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2)
      (f := fun t : ℝ => (Z, u + t • v)) (0 : ℝ) h1 h2
  have h4 := (hasDerivAt_pi.1 h3) i
  have h5 : HasDerivAt (fun t : ℝ => selfRow ε Z (u + t • v) i)
      ((N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * ((-v i - v j) / ε.1)) 0 := by
    unfold selfRow selfTable
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ => ?_)
    have h6 : HasDerivAt (fun t : ℝ => (⟪Z i, Z j⟫ - (u + t • v) i - (u + t • v) j) / ε.1) ((-v i - v j) / ε.1) 0 := by
      have h7 : ∀ k, HasDerivAt (fun t : ℝ => (u + t • v) k) (v k) 0 := fun k => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (u k)
      simpa using (((h7 i).const_sub ⟪Z i, Z j⟫).sub (h7 j)).div_const ε.1
    simpa using h6.exp
  have h8 := h4.unique h5
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [h8, mul_left_comm (-(ε.1)⁻¹), Finset.mul_sum (a := -(ε.1)⁻¹)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  ring

theorem isInvertible_fderiv_selfRow (ε : Coeff) (Z : Fin N → V) (u : Fin N → ℝ) :
    (fderiv ℝ (fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2) (Z, u) ∘L
      .inr ℝ (Fin N → V) (Fin N → ℝ)).IsInvertible := by
  have hε := ε.2
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set A := fderiv ℝ (fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2) (Z, u) ∘L
      .inr ℝ (Fin N → V) (Fin N → ℝ) with hA
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    have h1 : ∀ i, ∑ j, selfTable ε Z u i j * (v i + v j) = 0 := fun i => by
      have h2 := congrFun hv i
      rw [hA, fderiv_selfRow_inr, Pi.zero_apply] at h2
      have h3 : -(ε.1)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hε.ne')
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)).resolve_left (inv_ne_zero hN.ne')
    have h4 : ∑ i, ∑ j, selfTable ε Z u i j * (v i + v j) ^ 2 = 0 := by
      have a1 : ∑ i, ∑ j, selfTable ε Z u i j * (v i + v j) * v i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, h1, zero_mul]
      have a2 : ∑ i, ∑ j, selfTable ε Z u i j * (v i + v j) * v j = 0 := by
        rw [Finset.sum_comm, ← a1]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [selfTable_comm, add_comm (v i)]
      calc _ = ∑ i, ∑ j, selfTable ε Z u i j * (v i + v j) * v i + ∑ i, ∑ j, selfTable ε Z u i j * (v i + v j) * v j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [a1, a2, add_zero]
    have h5 : ∀ i j, 0 ≤ selfTable ε Z u i j * (v i + v j) ^ 2 := fun i j =>
      mul_nonneg (selfTable_pos Z u i j).le (sq_nonneg _)
    funext i
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => h5 i j).1 h4 i (Finset.mem_univ i)
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h5 i j).1 h6 i (Finset.mem_univ i)
    have h8 := (mul_eq_zero.1 h7).resolve_left (selfTable_pos Z u i i).ne'
    have h9 := pow_eq_zero_iff two_ne_zero |>.1 h8
    simp only [Pi.zero_apply]
    linarith
  refine ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  ext v i
  rfl

/-- the self payoff of labelled points is twice continuously differentiable -/
theorem contDiff_payoff_empirical_self (ε : Coeff) :
    ContDiff ℝ 2 fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2 := by
  refine contDiff_iff_contDiffAt.2 fun X => ?_
  obtain ⟨u, hu⟩ := exists_selfRow_eq_one ε X
  have h1 : ContDiffAt ℝ 2 (fun z : (Fin N → V) × (Fin N → ℝ) => selfRow ε z.1 z.2) (X, u) :=
    (contDiff_selfRow ε).contDiffAt
  have h2 := isInvertible_fderiv_selfRow ε X u
  have h3 := h1.contDiffAt_implicitFunction two_ne_zero h2
  have h4 := h1.eventually_apply_implicitFunction two_ne_zero h2
  have h5 : ContDiffAt ℝ 2 (fun Z => (N : ℝ)⁻¹ * ∑ i, h1.implicitFunction two_ne_zero h2 Z i) X :=
    contDiffAt_const.mul (ContDiffAt.sum fun i _ => contDiffAt_pi.1 h3 i)
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [h4] with Z hZ
  exact payoff_empirical_self (hZ.trans hu)

end SGF
