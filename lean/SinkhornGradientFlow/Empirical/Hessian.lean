module
public import SinkhornGradientFlow.Empirical.Smooth
public import SinkhornGradientFlow.Empirical.SubGaussian
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # The upper bound of the second derivative of the self payoff, for Proposition 3.5

The dual function lies above the self payoff and touches it at the self potentials. Comparing second derivatives
along `t ↦ (X + tH, u + tv)` with `v_i = H_i·X_i` gives the bound of the manuscript (lines 3443–3485) without
the formula for the projection. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- the second derivative at a minimum is nonnegative -/
theorem nonneg_of_hasDerivAt_of_min {ψ ψ' : ℝ → ℝ} {c : ℝ} (h1 : ∀ t, HasDerivAt ψ (ψ' t) t) (h2 : HasDerivAt ψ' c 0)
    (h0 : ∀ t, ψ 0 ≤ ψ t) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  have e : deriv ψ = ψ' := funext fun t => (h1 t).deriv
  have h3 : ψ' 0 = 0 := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall h0) (h1 0)
  have h4 : IsLocalMax ψ 0 := isLocalMax_of_deriv_deriv_neg (by rw [e, h2.deriv]; exact hc) (by rw [e, h3])
    (h1 0).continuousAt
  have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t = ψ 0 := h4.mono fun t ht => le_antisymm ht (h0 t)
  have h6 : ∀ᶠ t in 𝓝 (0 : ℝ), ψ' t = 0 := by
    filter_upwards [h5.eventually_nhds] with t ht
    exact ((h1 t).congr_of_eventuallyEq (ht.mono fun s hs => hs.symm)).unique (hasDerivAt_const t (ψ 0))
  have h7 : c = 0 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h6)
  exact hc.ne h7

/-- derivatives of a `C²` function along a line -/
theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} (hf : ContDiff ℝ 2 f) (X H : F) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => f (X + t • H)) (fderiv ℝ f (X + t • H) H) t) ∧
      ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ f (X + t • H) H) (iteratedFDeriv ℝ 2 f (X + t • H) ![H, H]) t := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => X + t • H) H t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const H).const_add X
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  refine ⟨fun t => HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t : ℝ => X + t • H) t
    (hf.differentiable two_ne_zero _).hasFDerivAt (hl t), fun t => ?_⟩
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (X + t • H)) (fderiv ℝ (fderiv ℝ f) (X + t • H) H) t :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) (f := fun t : ℝ => X + t • H) t
      (h1.differentiable one_ne_zero _).hasFDerivAt (hl t)
  rw [iteratedFDeriv_two_apply]
  exact ((ContinuousLinearMap.apply ℝ ℝ H).hasFDerivAt (x := fderiv ℝ f (X + t • H))).comp_hasDerivAt t h3

/-- the exponential of a quadratic polynomial -/
theorem hasDerivAt_exp_quadratic (a b c e : ℝ) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp ((a + t * b + t ^ 2 * c) / e))
      (Real.exp ((a + t * b + t ^ 2 * c) / e) * ((b + 2 * t * c) / e)) t) ∧
    HasDerivAt (fun t : ℝ => Real.exp ((a + t * b + t ^ 2 * c) / e) * ((b + 2 * t * c) / e))
      (Real.exp (a / e) * ((b / e) ^ 2 + 2 * c / e)) 0 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (a + t * b + t ^ 2 * c) / e) ((b + 2 * t * c) / e) t := fun t => by
    have := ((((hasDerivAt_id t).mul_const b).const_add a).add (((hasDerivAt_id t).pow 2).mul_const c)).div_const e
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => (b + 2 * t * c) / e) (2 * c / e) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c).const_add b).div_const e
    simpa using this
  refine ⟨fun t => (h1 t).exp, ?_⟩
  have h3 := (h1 0).exp.mul h2
  convert h3 using 1
  simp
  ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

theorem iteratedFDeriv_self_le (ε : Coeff) (X H : Fin N → V) :
    iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] ≤
      descentConst N * ((N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2) := by
  have hε := ε.2
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨u, hu⟩ := exists_selfRow_eq_one ε X
  obtain ⟨f1, f2⟩ := hasDerivAt_line (contDiff_payoff_empirical_self (N := N) (V := V) ε) X H
  replace f2 := f2 0
  rw [zero_smul, add_zero] at f2
  set v : Fin N → ℝ := fun i => ⟪H i, X i⟫ with hv
  set a : Fin N → Fin N → ℝ := fun i j => ⟪X i, X j⟫ - u i - u j with ha
  set b : Fin N → Fin N → ℝ := fun i j => -(⟪H i, X i - X j⟫ + ⟪H j, X j - X i⟫) with hb
  set c : Fin N → Fin N → ℝ := fun i j => ⟪H i, H j⟫ with hc
  have hE : ∀ t i j, selfTable ε (X + t • H) (u + t • v) i j = Real.exp ((a i j + t * b i j + t ^ 2 * c i j) / ε.1) := by
    intro t i j
    unfold selfTable
    congr 2
    simp only [ha, hb, hc, hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_sub_right]
    rw [real_inner_comm (H j) (X i)]
    ring
  -- the dual function along the line
  set k : ℝ → ℝ := fun t => selfDual ε (X + t • H) (u + t • v) with hk
  set k' : ℝ → ℝ := fun t => (N : ℝ)⁻¹ * ∑ i, v i + ε.1 / 2 * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j,
    Real.exp ((a i j + t * b i j + t ^ 2 * c i j) / ε.1) * ((b i j + 2 * t * c i j) / ε.1)) with hk'
  set K : ℝ := ε.1 / 2 * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j,
    Real.exp (a i j / ε.1) * ((b i j / ε.1) ^ 2 + 2 * c i j / ε.1)) with hK
  have k1 : ∀ t, HasDerivAt k (k' t) t := by
    intro t
    have e : k = fun t : ℝ => (N : ℝ)⁻¹ * ∑ i, (u i + t * v i) + ε.1 / 2 * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j,
        Real.exp ((a i j + t * b i j + t ^ 2 * c i j) / ε.1)) - ε.1 / 2 := by
      funext t
      simp only [hk, selfDual, hE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    refine HasDerivAt.sub_const _ (HasDerivAt.add ?_ ?_)
    · refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (u i)
    · exact ((HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        (hasDerivAt_exp_quadratic (a i j) (b i j) (c i j) ε.1).1 t).const_mul _).const_mul _).const_mul _
  have k2 : HasDerivAt k' K 0 :=
    (((HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        (hasDerivAt_exp_quadratic (a i j) (b i j) (c i j) ε.1).2).const_mul _).const_mul _).const_mul _).const_add _
  have h1 : 0 ≤ K - iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] := by
    refine nonneg_of_hasDerivAt_of_min (fun t => (k1 t).sub (f1 t)) (k2.sub f2) fun t => ?_
    have h2 : k 0 = payoff ε (empirical (X + (0 : ℝ) • H)) (empirical (X + (0 : ℝ) • H)) / 2 := by
      simp only [hk, zero_smul, add_zero]
      exact selfDual_eq hu
    simp only [Pi.sub_apply]
    rw [h2, sub_self]
    exact sub_nonneg.2 (payoff_le_selfDual _ _)
  refine (sub_nonneg.1 h1).trans ?_
  -- the bound of the second derivative of the dual function
  set P := selfTable ε X u with hP
  set α : Fin N → Fin N → ℝ := fun i j => ⟪H i, X i - X j⟫ with hα
  have hP0 : ∀ i j, 0 < P i j := selfTable_pos X u
  have e1 : ∀ i j, ε.1 / 2 * (Real.exp (a i j / ε.1) * ((b i j / ε.1) ^ 2 + 2 * c i j / ε.1)) ≤
      (ε.1)⁻¹ * (P i j * α i j ^ 2) + (ε.1)⁻¹ * (P i j * α j i ^ 2) +
        (2⁻¹ * (P i j * ‖H i‖ ^ 2) + 2⁻¹ * (P i j * ‖H j‖ ^ 2)) := by
    intro i j
    have e2 : ε.1 / 2 * (Real.exp (a i j / ε.1) * ((b i j / ε.1) ^ 2 + 2 * c i j / ε.1)) =
        P i j * (b i j ^ 2 / 2 * (ε.1)⁻¹ + c i j) := by
      rw [show Real.exp (a i j / ε.1) = P i j from rfl]; field_simp
    have e3 : b i j ^ 2 / 2 ≤ α i j ^ 2 + α j i ^ 2 := by
      simp only [hb, hα]; nlinarith [sq_nonneg (⟪H i, X i - X j⟫ - ⟪H j, X j - X i⟫)]
    have e4 : c i j ≤ 2⁻¹ * ‖H i‖ ^ 2 + 2⁻¹ * ‖H j‖ ^ 2 := by
      have := real_inner_le_norm (H i) (H j)
      simp only [hc]; nlinarith [sq_nonneg (‖H i‖ - ‖H j‖)]
    rw [e2]
    calc _ ≤ P i j * ((α i j ^ 2 + α j i ^ 2) * (ε.1)⁻¹ + (2⁻¹ * ‖H i‖ ^ 2 + 2⁻¹ * ‖H j‖ ^ 2)) := by
          have := (hP0 i j).le
          have := inv_pos.2 hε
          gcongr
      _ = _ := by ring
  obtain ⟨n1, n2⟩ := average_selfTable hu fun i => ‖H i‖ ^ 2
  have s1 : (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * α j i ^ 2 = (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * α i j ^ 2 := by
    congr 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hP, selfTable_comm]
  have s2 : (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * α i j ^ 2 ≤
      2 * ε.1 * (1 + Real.log (2 * N)) * ((N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2) := by
    calc _ ≤ (N : ℝ)⁻¹ * ∑ i, 2 * ε.1 * (1 + Real.log (2 * N)) * ‖H i‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
          exact row_sq_le hu (H i) i
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc K = (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j,
        ε.1 / 2 * (Real.exp (a i j / ε.1) * ((b i j / ε.1) ^ 2 + 2 * c i j / ε.1)) := by
        rw [hK]
        simp_rw [← Finset.mul_sum]
        ring
    _ ≤ (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, ((ε.1)⁻¹ * (P i j * α i j ^ 2) + (ε.1)⁻¹ * (P i j * α j i ^ 2) +
        (2⁻¹ * (P i j * ‖H i‖ ^ 2) + 2⁻¹ * (P i j * ‖H j‖ ^ 2))) := by
        gcongr with i _ j _
        exact e1 i j
    _ = (ε.1)⁻¹ * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * α i j ^ 2) +
        (ε.1)⁻¹ * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * α j i ^ 2) +
        (2⁻¹ * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * ‖H i‖ ^ 2) +
          2⁻¹ * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * ‖H j‖ ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ = 2 * (ε.1)⁻¹ * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, P i j * α i j ^ 2) + (N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2 := by
        rw [s1, n1, n2]; ring
    _ ≤ 2 * (ε.1)⁻¹ * (2 * ε.1 * (1 + Real.log (2 * N)) * ((N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2)) + (N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2 := by
        gcongr
    _ = _ := by rw [descentConst]; field_simp; ring

end SGF
