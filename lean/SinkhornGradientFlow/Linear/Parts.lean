module
public import SinkhornGradientFlow.Linear.Diagonal
public import SinkhornGradientFlow.Linear.Contraction
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integration by parts against the target

`divF ρ φ = -ρ⁻¹ div(ρ ∇φ)` is the function `f_H` for `H = ∇φ` (l. 5134–5139). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] {ε : Coeff} {p : PTwo V} {m L : ℝ}

/-- `-ρ⁻¹ div(ρ ∇φ)` in the coordinates of an orthonormal basis -/
def divF (b : OrthonormalBasis ι ℝ V) (ρ φ : V → ℝ) (x : V) : ℝ :=
  -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i)

theorem inner_gradient (φ : V → ℝ) (x v : V) : ⟪v, gradient φ x⟫ = fderiv ℝ φ x v := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

theorem contDiff_fderiv_apply {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : V) : ContDiff ℝ ∞ fun x => fderiv ℝ φ x v :=
  (hφ.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const

theorem hasCompactSupport_gradient {φ : V → ℝ} (hφ : HasCompactSupport φ) : HasCompactSupport (gradient φ) :=
  (hφ.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ V).symm) (map_zero _)

variable {ρ φ : V → ℝ} (b : OrthonormalBasis ι ℝ V)

theorem contDiff_mul_gradient (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ) (i : ι) : ContDiff ℝ ∞ fun y => ρ y * ⟪b i, gradient φ y⟫ := by
  simp only [inner_gradient]
  exact hρ.mul (contDiff_fderiv_apply hφ _)

theorem hasCompactSupport_mul_gradient (hφc : HasCompactSupport φ) (i : ι) : HasCompactSupport fun y => ρ y * ⟪b i, gradient φ y⟫ := by
  have h : HasCompactSupport fun y => ⟪b i, gradient φ y⟫ :=
    (hasCompactSupport_gradient hφc).comp_left (g := fun z => ⟪b i, z⟫) (inner_zero_right _)
  exact h.mul_left

theorem continuous_divF (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ x, 0 < ρ x) (hφ : ContDiff ℝ ∞ φ) : Continuous (divF b ρ φ) := by
  unfold divF
  have h1 := hρ.continuous
  have h2 : ∀ i, Continuous fun x => fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i) := fun i =>
    (contDiff_fderiv_apply (contDiff_mul_gradient b hρ hφ i) _).continuous
  exact (h1.inv₀ fun x => (hρ0 x).ne').neg.mul (continuous_finsetSum _ fun i _ => h2 i)

theorem hasCompactSupport_divF (hφc : HasCompactSupport φ) : HasCompactSupport (divF b ρ φ) := by
  have h : HasCompactSupport fun x => ∑ i, fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i) := by
    refine HasCompactSupport.intro hφc fun x hx => Finset.sum_eq_zero fun i _ => ?_
    have h1 : tsupport (fun y => ρ y * ⟪b i, gradient φ y⟫) ⊆ tsupport φ := by
      refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
      by_contra h2
      refine hy ?_
      have h3 : gradient φ y = 0 := by
        rw [← norm_eq_zero, norm_gradient_eq, norm_eq_zero]
        exact image_eq_zero_of_notMem_tsupport fun h4 => h2 (tsupport_fderiv_subset ℝ h4)
      simp only [h3, inner_zero_right, mul_zero]
    have h2 := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ fun y => ρ y * ⟪b i, gradient φ y⟫) (x := x)
      fun h4 => hx (h1 (tsupport_fderiv_subset ℝ h4))
    rw [h2]; rfl
  exact h.mul_left

/-- **integration by parts**: `∫ v f_φ ρ dx = ∫ ⟨∇v, ∇φ⟩ ρ dx` -/
theorem integral_mul_divF (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ x, 0 < ρ x) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {v : V → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ x, ρ x * (v x * divF b ρ φ x) = ∫ x, ρ x * ⟪gradient v x, gradient φ x⟫ := by
  have hvc := hv.continuous
  have hv' : ∀ i, Continuous fun x => fderiv ℝ v x (b i) := fun i => (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : ∀ i, ContDiff ℝ ∞ fun y => ρ y * ⟪b i, gradient φ y⟫ := contDiff_mul_gradient b hρ hφ
  have h2 : ∀ i, HasCompactSupport fun y => ρ y * ⟪b i, gradient φ y⟫ := hasCompactSupport_mul_gradient b hφc
  have h3 : ∀ i, Continuous fun x => fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i) := fun i => (contDiff_fderiv_apply (h1 i) _).continuous
  have h4 : ∀ i, HasCompactSupport fun x => fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i) := fun i =>
    ((h2 i).fderiv (𝕜 := ℝ)).comp_left (g := fun T : V →L[ℝ] ℝ => T (b i)) rfl
  have i1 : ∀ i, Integrable fun x => v x * fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i) := fun i =>
    (hvc.mul (h3 i)).integrable_of_hasCompactSupport (h4 i).mul_left
  have i2 : ∀ i, Integrable fun x => fderiv ℝ v x (b i) * (ρ x * ⟪b i, gradient φ x⟫) := fun i =>
    ((hv' i).mul (h1 i).continuous).integrable_of_hasCompactSupport (h2 i).mul_left
  have i3 : ∀ i, Integrable fun x => v x * (ρ x * ⟪b i, gradient φ x⟫) := fun i =>
    (hvc.mul (h1 i).continuous).integrable_of_hasCompactSupport (h2 i).mul_left
  have e1 : ∀ x, ρ x * (v x * divF b ρ φ x) = -∑ i, v x * fderiv ℝ (fun y => ρ y * ⟪b i, gradient φ y⟫) x (b i) := fun x => by
    have := (hρ0 x).ne'
    rw [divF, ← Finset.mul_sum]; field_simp
  have e2 : ∀ x, ρ x * ⟪gradient v x, gradient φ x⟫ = ∑ i, fderiv ℝ v x (b i) * (ρ x * ⟪b i, gradient φ x⟫) := fun x => by
    rw [← b.sum_inner_mul_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, inner_gradient]; ring
  simp only [e1, e2]
  rw [integral_neg, integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 i) (i1 i) (i3 i) (fun x _ => hv.differentiable one_ne_zero x)
    (fun x _ => (h1 i).differentiable (by simp) x), neg_neg]

/-- the same, against the target -/
theorem IsPotential.integral_mul_divF {U : V → ℝ} (h : IsPotential m L p U) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {v : V → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ x, v x * divF b (fun x => Real.exp (-U x)) φ x ∂p.meas = ∫ x, ⟪gradient v x, gradient φ x⟫ ∂p.meas := by
  rw [h.integral_eq, h.integral_eq]
  exact Lin.integral_mul_divF b h.contDiff.neg.exp (fun x => Real.exp_pos _) hφ hφc hv

theorem memLp_of_continuous_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E] {F : V → E} (hF : Continuous F) (hc : HasCompactSupport F) :
    MemLp F 2 p.meas := hF.memLp_of_hasCompactSupport hc

end SGF.Lin
