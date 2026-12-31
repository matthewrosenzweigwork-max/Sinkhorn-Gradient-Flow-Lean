module
public import SinkhornGradientFlow.Empirical.EnergyGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The energy of the positions in Euclidean coordinates

Manuscript, Section 6.2: the coordinates `X/√N` (l. 8276) turn the inner product `N⁻¹ ∑ X_i·H_i` into the Euclidean one. In
them the energy is real analytic, and its gradient is minus the velocity at the positions. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Gradient
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

/-- the norm `‖X‖₂` with `‖X‖₂² = N⁻¹ ∑ |X_i|²` -/
def avgNorm (X : Fin N → V) : ℝ := √((N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2)

theorem avgNorm_nonneg (X : Fin N → V) : 0 ≤ avgNorm X := Real.sqrt_nonneg _

theorem avgNorm_sq (X : Fin N → V) : avgNorm X ^ 2 = (N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- the velocities of the positions, minus the gradient of the energy -/
def posVelocity (ε : Coeff) (ν : PTwo V) (X : Fin N → V) : Fin N → V := fun i => velocity ε (empirical X) ν (X i)

theorem particleStep_eq (ε : Coeff) (ν : PTwo V) (h : ℝ) (X : Fin N → V) :
    particleStep ε ν h X = X + h • posVelocity ε ν X := rfl

/-- the coordinates `X/√N` -/
def scaled : (Fin N → V) →L[ℝ] PiLp 2 fun _ : Fin N => V :=
  (√(N : ℝ))⁻¹ • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => V).symm : (Fin N → V) →L[ℝ] PiLp 2 fun _ : Fin N => V)

/-- the positions of given coordinates -/
def unscaled : (PiLp 2 fun _ : Fin N => V) →L[ℝ] (Fin N → V) :=
  √(N : ℝ) • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => V) : (PiLp 2 fun _ : Fin N => V) →L[ℝ] (Fin N → V))

@[simp] theorem scaled_apply (X : Fin N → V) (i : Fin N) : scaled X i = (√(N : ℝ))⁻¹ • X i := rfl

@[simp] theorem unscaled_apply (Z : PiLp 2 fun _ : Fin N => V) (i : Fin N) : unscaled Z i = √(N : ℝ) • Z i := rfl

theorem sqrt_natCast_ne_zero (N : ℕ) [NeZero N] : √(N : ℝ) ≠ 0 :=
  (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))).ne'

@[simp] theorem unscaled_scaled (X : Fin N → V) : unscaled (scaled X) = X :=
  funext fun i => by simp [smul_smul, sqrt_natCast_ne_zero N]

@[simp] theorem scaled_unscaled (Z : PiLp 2 fun _ : Fin N => V) : scaled (unscaled Z) = Z :=
  PiLp.ext fun i => by simp [smul_smul, sqrt_natCast_ne_zero N]

theorem norm_scaled (X : Fin N → V) : ‖scaled X‖ = avgNorm X := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, avgNorm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaled_apply, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]

/-- the energy in the coordinates `X/√N` -/
def scaledEnergy (ε : Coeff) (ν : PTwo V) (Z : PiLp 2 fun _ : Fin N => V) : ℝ := sinkhornDiv ε (empirical (unscaled Z)) ν

@[simp] theorem scaledEnergy_scaled (ε : Coeff) (ν : PTwo V) (X : Fin N → V) :
    scaledEnergy ε ν (scaled X) = sinkhornDiv ε (empirical X) ν := by rw [scaledEnergy, unscaled_scaled]

variable (ε : Coeff) {ν : PTwo V} (hν : ν.meas.support.Finite)
include hν

theorem analyticAt_scaledEnergy (Z : PiLp 2 fun _ : Fin N => V) : AnalyticAt ℝ (scaledEnergy ε ν) Z :=
  AnalyticAt.comp (g := fun X : Fin N → V => sinkhornDiv ε (empirical X) ν)
    (analyticOnNhd_sinkhornDiv_empirical (N := N) ε hν (unscaled Z) (mem_univ _)) (unscaled.analyticAt Z)

theorem hasGradientAt_scaledEnergy (Z : PiLp 2 fun _ : Fin N => V) :
    HasGradientAt (scaledEnergy ε ν) (-scaled (posVelocity ε ν (unscaled Z))) Z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν)
      (fderiv ℝ (fun X : Fin N → V => sinkhornDiv ε (empirical X) ν) (unscaled Z)) (unscaled Z) :=
    (analyticOnNhd_sinkhornDiv_empirical (N := N) ε hν (unscaled Z) (mem_univ _)).differentiableAt.hasFDerivAt
  refine (h1.comp Z (unscaled (N := N) (V := V)).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [ContinuousLinearMap.comp_apply, fderiv_sinkhornDiv_empirical ε hν, InnerProductSpace.toDual_apply_apply, inner_neg_left,
    PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unscaled_apply, scaled_apply, real_inner_smul_left, real_inner_smul_left, inner_neg_right, real_inner_comm]
  have e : (N : ℝ)⁻¹ * √(N : ℝ) = (√(N : ℝ))⁻¹ := by
    nth_rw 1 [← Real.mul_self_sqrt hN.le]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (sqrt_natCast_ne_zero N), mul_one]
  rw [← mul_assoc, e, mul_neg]
  rfl

theorem gradient_scaledEnergy (Z : PiLp 2 fun _ : Fin N => V) :
    ∇ (scaledEnergy ε ν) Z = -scaled (posVelocity ε ν (unscaled Z)) := (hasGradientAt_scaledEnergy ε hν Z).gradient

theorem contDiff_neg_gradient_scaledEnergy :
    ContDiff ℝ 1 fun Z : PiLp 2 fun _ : Fin N => V => -∇ (scaledEnergy ε ν) Z := by
  have h1 : ContDiff ℝ 2 (scaledEnergy (N := N) ε ν) :=
    contDiff_iff_contDiffAt.2 fun Z => (analyticAt_scaledEnergy ε hν Z).contDiffAt
  exact ((InnerProductSpace.toDual ℝ (PiLp 2 fun _ : Fin N => V)).symm.contDiff.comp
    (h1.fderiv_right (m := 1) (by norm_num))).neg

/-- the velocities depend continuously on the positions -/
theorem continuous_posVelocity : Continuous (posVelocity (N := N) ε ν) := by
  have h1 := (contDiff_neg_gradient_scaledEnergy (N := N) ε hν).continuous
  have h2 : posVelocity (N := N) ε ν = fun X => unscaled (-∇ (scaledEnergy ε ν) (scaled X)) := funext fun X => by
    rw [gradient_scaledEnergy ε hν, neg_neg, unscaled_scaled, unscaled_scaled]
  rw [h2]
  exact unscaled.continuous.comp (h1.comp scaled.continuous)

omit hν in
/-- the sublevel sets are bounded -/
theorem isBounded_sublevel (ν : PTwo V) (c : ℝ) : Bornology.IsBounded {Z : PiLp 2 fun _ : Fin N => V | scaledEnergy ε ν Z ≤ c} := by
  have h1 : Bornology.IsBounded {X : Fin N → V | sinkhornDiv ε (empirical X) ν ≤ c} := by
    rw [← Bornology.isCobounded_compl_iff]
    filter_upwards [(tendsto_sinkhornDiv_empirical (N := N) ε ν).eventually (eventually_gt_atTop c)] with X hX using not_le.2 hX
  refine ((scaled (N := N) (V := V)).lipschitz.isBounded_image h1).subset fun Z hZ => ⟨unscaled Z, hZ, scaled_unscaled Z⟩

end SGF
