module
public import SinkhornGradientFlow.Empirical.FiniteSystem
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Analytic dependence of the potentials of a finite table

The analytic implicit function theorem for the system of `FiniteSystem`; manuscript lines 3412–3424 and 8186–8197. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {I J : Type} [Fintype I] [Fintype J] {ε : Coeff} {a : I → ℝ} {b : J → ℝ}

/-- the derivative of the system in the potentials -/
theorem fderiv_gibbsSystem_inr (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ) (w d : (I → ℝ) × (J → ℝ)) :
    (∀ i, ((fderiv ℝ (gibbsSystem ε a b) (c, w) ∘L .inr ℝ (I → J → ℝ) ((I → ℝ) × (J → ℝ))) d).1 i =
      -(ε.1)⁻¹ * ∑ j, b j * gibbsTable ε c w i j * (d.1 i + d.2 j) - (∑ i, a i * d.1 i - ∑ j, b j * d.2 j)) ∧
    ∀ j, ((fderiv ℝ (gibbsSystem ε a b) (c, w) ∘L .inr ℝ (I → J → ℝ) ((I → ℝ) × (J → ℝ))) d).2 j =
      -(ε.1)⁻¹ * ∑ i, a i * gibbsTable ε c w i j * (d.1 i + d.2 j) + (∑ i, a i * d.1 i - ∑ j, b j * d.2 j) := by
  set L := fderiv ℝ (gibbsSystem ε a b) (c, w) with hL
  have h1 : HasFDerivAt (gibbsSystem ε a b) L (c, w + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_gibbsSystem ε a b).differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (c, w + t • d)) ((0 : I → J → ℝ), d) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have h3 : HasDerivAt (fun t : ℝ => gibbsSystem ε a b (c, w + t • d)) (L (0, d)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := gibbsSystem ε a b) (f := fun t : ℝ => (c, w + t • d)) (0 : ℝ) h1 h2
  have h4 : ∀ i, HasDerivAt (fun t : ℝ => (gibbsSystem ε a b (c, w + t • d)).1 i) ((L (0, d)).1 i) 0 :=
    hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := .fst ℝ (I → ℝ) (J → ℝ)) (0 : ℝ) hasFDerivAt_fst h3)
  have h5 : ∀ j, HasDerivAt (fun t : ℝ => (gibbsSystem ε a b (c, w + t • d)).2 j) ((L (0, d)).2 j) 0 :=
    hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt (l := Prod.snd) (l' := .snd ℝ (I → ℝ) (J → ℝ)) (0 : ℝ) hasFDerivAt_snd h3)
  have u1 : ∀ i, HasDerivAt (fun t : ℝ => (w + t • d).1 i) (d.1 i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d.1 i)).const_add (w.1 i)
  have u2 : ∀ j, HasDerivAt (fun t : ℝ => (w + t • d).2 j) (d.2 j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d.2 j)).const_add (w.2 j)
  have g1 : HasDerivAt (fun t : ℝ => ∑ i, a i * (w + t • d).1 i - ∑ j, b j * (w + t • d).2 j)
      (∑ i, a i * d.1 i - ∑ j, b j * d.2 j) 0 :=
    (HasDerivAt.fun_sum fun i _ => (u1 i).const_mul (a i)).fun_sub (HasDerivAt.fun_sum fun j _ => (u2 j).const_mul (b j))
  have T1 : ∀ i j, HasDerivAt (fun t : ℝ => gibbsTable ε c (w + t • d) i j)
      (gibbsTable ε c w i j * ((-d.1 i - d.2 j) / ε.1)) 0 := fun i j => by
    have h6 := ((((u1 i).const_sub (c i j)).fun_sub (u2 j)).div_const ε.1).exp
    simpa [gibbsTable] using h6
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine (h4 i).unique ?_
    refine ((HasDerivAt.fun_sum fun j _ => (T1 i j).const_mul (b j)).fun_sub g1).congr_deriv ?_
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine (h5 j).unique ?_
    refine ((HasDerivAt.fun_sum fun i _ => (T1 i j).const_mul (a i)).fun_add g1).congr_deriv ?_
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem isInvertible_fderiv_gibbsSystem (ε : Coeff) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha1 : ∑ i, a i = 1)
    (hb1 : ∑ j, b j = 1) (c : I → J → ℝ) (w : (I → ℝ) × (J → ℝ)) :
    (fderiv ℝ (gibbsSystem ε a b) (c, w) ∘L .inr ℝ (I → J → ℝ) ((I → ℝ) × (J → ℝ))).IsInvertible := by
  have hε := ε.2
  set A := fderiv ℝ (gibbsSystem ε a b) (c, w) ∘L .inr ℝ (I → J → ℝ) ((I → ℝ) × (J → ℝ)) with hA
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun d hd => ?_
    obtain ⟨h1, h2⟩ := fderiv_gibbsSystem_inr ε a b c w d
    rw [← hA, hd] at h1 h2
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1 h2
    set g := ∑ i, a i * d.1 i - ∑ j, b j * d.2 j with hg
    set Q := ∑ i, ∑ j, a i * b j * (gibbsTable ε c w i j * (d.1 i + d.2 j) ^ 2) with hQ
    -- test the equation with `d`
    have h3 : (ε.1)⁻¹ * Q + g ^ 2 = 0 := by
      have e1 : ∑ i, a i * d.1 i * (-(ε.1)⁻¹ * ∑ j, b j * gibbsTable ε c w i j * (d.1 i + d.2 j) - g) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← h1 i, mul_zero]
      have e2 : ∑ j, b j * d.2 j * (-(ε.1)⁻¹ * ∑ i, a i * gibbsTable ε c w i j * (d.1 i + d.2 j) + g) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [← h2 j, mul_zero]
      have e3 : Q = ∑ i, a i * d.1 i * ∑ j, b j * gibbsTable ε c w i j * (d.1 i + d.2 j) +
          ∑ j, b j * d.2 j * ∑ i, a i * gibbsTable ε c w i j * (d.1 i + d.2 j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (f := fun j i => b j * d.2 j * (a i * gibbsTable ε c w i j * (d.1 i + d.2 j))),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e4 : ∑ i, a i * d.1 i * (-(ε.1)⁻¹ * ∑ j, b j * gibbsTable ε c w i j * (d.1 i + d.2 j) - g) =
          -(ε.1)⁻¹ * ∑ i, a i * d.1 i * ∑ j, b j * gibbsTable ε c w i j * (d.1 i + d.2 j) - (∑ i, a i * d.1 i) * g := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have e5 : ∑ j, b j * d.2 j * (-(ε.1)⁻¹ * ∑ i, a i * gibbsTable ε c w i j * (d.1 i + d.2 j) + g) =
          -(ε.1)⁻¹ * ∑ j, b j * d.2 j * ∑ i, a i * gibbsTable ε c w i j * (d.1 i + d.2 j) + (∑ j, b j * d.2 j) * g := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e4] at e1
      rw [e5] at e2
      rw [e3]
      have : g ^ 2 = (∑ i, a i * d.1 i) * g - (∑ j, b j * d.2 j) * g := by rw [← sub_mul, ← hg, sq]
      rw [this]
      linear_combination -e1 - e2
    have h0 : ∀ i j, 0 ≤ a i * b j * (gibbsTable ε c w i j * (d.1 i + d.2 j) ^ 2) := fun i j =>
      mul_nonneg (mul_pos (ha i) (hb j)).le (mul_nonneg (gibbsTable_pos ..).le (sq_nonneg _))
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j
    have h4 : (ε.1)⁻¹ * Q = 0 := by nlinarith [sq_nonneg g, mul_nonneg (inv_pos.2 hε).le hQ0]
    have h5 : Q = 0 := (mul_eq_zero.1 h4).resolve_left (inv_pos.2 hε).ne'
    have h6 : g = 0 := by rw [h4, zero_add] at h3; exact pow_eq_zero_iff two_ne_zero |>.1 h3
    have h7 : ∀ i j, d.1 i + d.2 j = 0 := fun i j => by
      have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j).1 h5 i (Finset.mem_univ i)
      have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 i j).1 h8 j (Finset.mem_univ j)
      have h10 := (mul_eq_zero.1 h9).resolve_left (mul_pos (ha i) (hb j)).ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h10).resolve_left (gibbsTable_pos ..).ne')
    obtain ⟨h8, h9⟩ := eq_zero_of_add_eq_zero ha1 hb1 h7 (sub_eq_zero.1 h6)
    exact Prod.ext (funext h8) (funext h9)
  refine ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun d => rfl

/-- the normalized potentials as a function of the matrix; they exist when the weights are positive with mass one -/
def potential (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ) : (I → ℝ) × (J → ℝ) :=
  Classical.epsilon (IsPotential ε a b c)

theorem isPotential_potential (ε : Coeff) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha1 : ∑ i, a i = 1)
    (hb1 : ∑ j, b j = 1) (c : I → J → ℝ) : IsPotential ε a b c (potential ε a b c) :=
  Classical.epsilon_spec (exists_isPotential ε ha hb ha1 hb1 c)

/-- the potentials are real analytic functions of the matrix -/
theorem contDiff_potential (ε : Coeff) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha1 : ∑ i, a i = 1)
    (hb1 : ∑ j, b j = 1) : ContDiff ℝ ω (potential ε a b) := by
  refine contDiff_iff_contDiffAt.2 fun c => ?_
  have h1 : ContDiffAt ℝ ω (gibbsSystem ε a b) (c, potential ε a b c) := (contDiff_gibbsSystem ε a b).contDiffAt
  have h2 := isInvertible_fderiv_gibbsSystem ε ha hb ha1 hb1 c (potential ε a b c)
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  refine (h1.contDiffAt_implicitFunction hω h2).congr_of_eventuallyEq ?_
  filter_upwards [h1.eventually_apply_implicitFunction hω h2] with c' hc'
  rw [(gibbsSystem_eq_one_iff ha1 hb1 c _).2 (isPotential_potential ε ha hb ha1 hb1 c), gibbsSystem_eq_one_iff ha1 hb1] at hc'
  exact (isPotential_potential ε ha hb ha1 hb1 c').eq ha hb ha1 hb1 hc'

end SGF
