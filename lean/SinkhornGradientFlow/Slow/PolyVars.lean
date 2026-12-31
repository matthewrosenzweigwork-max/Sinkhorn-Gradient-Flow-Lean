module

public import SinkhornGradientFlow.Slow.Basis

/-! # Proposition C.11: polynomials in the moments: bounds, derivatives along lines, and the top order part of `∂E_n` -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

section general

variable {σ : Type*}

theorem mem_vars_pderiv {P : MvPolynomial σ ℝ} {i v : σ} (h : v ∈ (MvPolynomial.pderiv i P).vars) : v ∈ P.vars := by
  classical
  rw [P.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_sum_subset _ _ h)
  rw [MvPolynomial.pderiv_monomial] at h
  obtain ⟨d', hd', h⟩ := (MvPolynomial.mem_vars_iff_mem_support _).1 h
  have := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hd')
  subst this
  exact (MvPolynomial.mem_vars_iff_mem_support _).2 ⟨d, hd, Finsupp.support_mono tsub_le_self h⟩

theorem eval_congr_vars {P : MvPolynomial σ ℝ} {x y : σ → ℝ} (h : ∀ v ∈ P.vars, x v = y v) : MvPolynomial.eval x P = MvPolynomial.eval y P :=
  MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => h v hv) rfl

/-- a polynomial is bounded on bounded sets of its variables -/
theorem eval_bounded (P : MvPolynomial σ ℝ) (R : ℝ) : ∃ C, ∀ x : σ → ℝ, (∀ v ∈ P.vars, |x v| ≤ R) → |MvPolynomial.eval x P| ≤ C := by
  refine ⟨∑ d ∈ P.support, |P.coeff d| * ∏ i ∈ d.support, R ^ d i, fun x hx => ?_⟩
  rw [MvPolynomial.eval_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_) (abs_nonneg _)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨d, hd, hi⟩)) _

/-- the derivative of a polynomial along a line -/
theorem hasDerivAt_eval_line {I : Finset σ} {P : MvPolynomial σ ℝ} (hP : ∀ v ∈ P.vars, v ∈ I) (x u : σ → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => MvPolynomial.eval (fun v => x v + r * u v) P) (∑ v ∈ I, MvPolynomial.eval (fun v => x v + r * u v) (MvPolynomial.pderiv v P) * u v) r := by
  classical
  have mem : P ∈ MvPolynomial.supported ℝ (I : Set σ) := MvPolynomial.mem_supported.2 fun v hv => hP v hv
  clear hP
  rw [MvPolynomial.supported] at mem
  induction mem using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    simp only [MvPolynomial.eval_X]
    rw [Finset.sum_eq_single_of_mem w hw fun v _ ne => by rw [MvPolynomial.pderiv_X_of_ne ne.symm, map_zero, zero_mul], MvPolynomial.pderiv_X_self, map_one, one_mul]
    simpa using ((hasDerivAt_id r).mul_const (u w)).const_add (x w)
  | algebraMap a =>
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const r a
  | add p q _ _ hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.fun_add hq
  | mul p q _ _ hp hq =>
    simp only [map_mul]
    refine (hp.fun_mul hq).congr_deriv ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    ring

theorem pderiv_comm (i j : σ) (P : MvPolynomial σ ℝ) : MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  classical
  have h : ⁅(MvPolynomial.pderiv i : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ)), (MvPolynomial.pderiv j : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ))⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun k => ?_
    rw [Derivation.commutator_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun d : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ) => d P) h
  rw [Derivation.commutator_apply, zero_apply] at h2
  exact sub_eq_zero.1 h2

end general

section moments

variable {ι : Type} [Fintype ι]

theorem EnU_vars (n : ℕ) : ∀ v ∈ (Mom.EnU ι n).vars, 1 ≤ v.order ∧ v.order ≤ n := by
  classical exact Mom.En_vars n

/-- the derivatives of `E_n` in the source moments of order `n` -/
theorem pderiv_EnU_top {n : ℕ} (hn : 1 ≤ n) {β : ι →₀ ℕ} (hβ : Finsupp.degree β = n) : ∃ G : MvPolynomial (MomentVar ι) ℝ, (∀ v ∈ G.vars, 1 ≤ v.order ∧ v.order ≤ n - 1) ∧
    MvPolynomial.pderiv (Sum.inl β) (Mom.EnU ι n) = (MvPolynomial.X (.inl β) - MvPolynomial.X (.inr β)) * MvPolynomial.C (β.prod fun _ k => (k ! : ℝ))⁻¹ + G := by
  classical
  have ne0 : β ≠ 0 := fun c => by rw [c, map_zero] at hβ; omega
  refine ⟨(Mom.Dpoly ι n).coeff β, Mom.mem_Rg.1 (Mom.Dpoly_mem hn β), ?_⟩
  have e : Mom.Jpoly (Mom.mU ι) (Mom.mU' ι) n = (Fml.topPoly (Mom.mU ι) (Mom.mU ι) n - Fml.topPoly (Mom.mU ι) (Mom.mU' ι) n) + Mom.Dpoly ι n := by
    rw [Mom.Dpoly]; ring
  have r : algebraMap ℚ (MvPolynomial (MomentVar ι) ℝ) (Fml.ifact β) = MvPolynomial.C (β.prod fun _ k => (k ! : ℝ))⁻¹ := by
    have h : algebraMap ℚ ℝ (Fml.ifact β) = (β.prod fun _ k => (k ! : ℝ))⁻¹ := by
      rw [Fml.ifact, map_inv₀, map_natCast, Finsupp.prod, Finsupp.prod, Nat.cast_prod]
    rw [← h]
    exact IsScalarTower.algebraMap_apply ℚ ℝ (MvPolynomial (MomentVar ι) ℝ) (Fml.ifact β)
  refine (Mom.pderiv_En n ne0).trans ?_
  rw [e, AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_sub, sub_apply, Mom.top_coeff _ hβ ne0, Mom.top_coeff _ hβ ne0, ← r]
  unfold Mom.mU Mom.mU'
  rw [ite_eq_right ne0, ite_eq_right ne0, sub_mul]

/-- the second derivatives of `E_n` in the source moments: top order, and above it -/
theorem pderiv_EnU_second {n : ℕ} (hn : n ∈ Finset.Icc 1 49) {α β : ι →₀ ℕ} [Decidable (α = β)] (hα : Finsupp.degree α = n) (hβ : Finsupp.degree β = n) :
    MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (Mom.EnU ι n)) = if α = β then MvPolynomial.C (α.prod fun _ k => (k ! : ℝ))⁻¹ else 0 := by
  have h := (Mom.clause_one ι n hn).2.2.2 α (mem_ofOrder.2 hα)
  split_ifs with e
  · rw [← e]; exact h.1
  · exact h.2 β (mem_ofOrder.2 hβ) e

theorem pderiv_EnU_zero {n : ℕ} {α : ι →₀ ℕ} (hα : n < Finsupp.degree α) : MvPolynomial.pderiv (Sum.inl α) (Mom.EnU ι n) = 0 :=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => absurd (EnU_vars n _ h).2 (not_le.2 hα)

end moments

end SGF.SlowText
