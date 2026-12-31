module
public import SinkhornGradientFlow.Background.CutScale
public import SinkhornGradientFlow.Background.CutMassC
public import SinkhornGradientFlow.Background.BandFactor

/-! # The array of Section 5.4: helpers for the rows N138-N143

Manuscript, l. 6294-6685. The Fourier measure of the factor `u`, the diagonal maps, the retained mass, and the powers of `a⁻¹` with one constant in the
coefficient and in the exponent, as the texts have them. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

theorem exists_factorRep_of_isFactor {u : E d → ℝ} (hu : IsFactor u) : ∃ (ν : Measure (E d)) (θ : E d → ℂ) (K : ℝ), FactorRep ν θ K u := by
  obtain ⟨-, ν, θ, K, h1, h2, h3, h4, h5⟩ := hu
  exact ⟨ν, θ, max K 0, h1, h2, h3, le_max_right _ _,
    measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall (le_max_left _ _))) h4, h5⟩

/-- one constant for the coefficient and the exponent -/
theorem coeff_exp_le {M p C a : ℝ} (hM : 0 ≤ M) (h1 : M ≤ C) (h2 : p ≤ C) (ha : 0 < a) (ha1 : a ≤ 1) : M * a⁻¹ ^ p ≤ C * a⁻¹ ^ C := by
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have : a⁻¹ ^ p ≤ a⁻¹ ^ C := Real.rpow_le_rpow_of_exponent_le hai h2
  exact mul_le_mul h1 this (by positivity) (hM.trans h1)

theorem coeff_exp_le_nat {M C a : ℝ} {n : ℕ} (hM : 0 ≤ M) (h1 : M ≤ C) (h2 : (n : ℝ) ≤ C) (ha : 0 < a) (ha1 : a ≤ 1) : M * a⁻¹ ^ n ≤ C * a⁻¹ ^ C := by
  rw [← Real.rpow_natCast]; exact coeff_exp_le hM h1 h2 ha ha1

theorem coeff_le {M C a : ℝ} (hM : 0 ≤ M) (h1 : M ≤ C) (ha : 0 < a) (ha1 : a ≤ 1) : M ≤ C * a⁻¹ ^ C := by
  simpa using coeff_exp_le_nat (n := 0) hM h1 (by simpa using hM.trans h1) ha ha1

/-- `diag (a_i)` as a continuous linear map -/
@[expose] def dgL (a : Fin d → ℝ) : E d →L[ℝ] E d := LinearMap.toContinuousLinearMap
  { toFun := dg a, map_add' := fun x y => by ext i; simp [dg_apply, mul_add], map_smul' := fun c x => by ext i; simp [dg_apply]; ring }

@[simp] theorem dgL_apply (a : Fin d → ℝ) (x : E d) : dgL a x = dg a x := rfl

theorem norm_dg_le {a : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |a i| ≤ M) (x : E d) : ‖dg a x‖ ≤ M * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dg_apply, norm_mul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (by positivity)

theorem inner_dg (a : Fin d → ℝ) (x y : E d) : ⟪x, dg a y⟫ = ⟪dg a x, y⟫ := by
  simp only [PiLp.inner_apply, dg_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Data.IsMotion.norm_le {a : ℝ} {X : Fin N × D.𝓛 → E d} (h : D.IsMotion a X) (j) : ‖X j‖ ≤ D.r a := h.1 j

namespace Data.OK
variable (hD : D.OK)
include hD

theorem om_nonneg (k : Fin N) : 0 ≤ D.om k := (hD.cubature.pos k).le

theorem exists_rep : ∃ (ν : Measure (E d)) (θ : E d → ℂ) (K : ℝ), FactorRep ν θ K D.u := exists_factorRep_of_isFactor hD.factor

theorem isMotion_off {a : ℝ} (ha : 0 < a) {X : Fin N × D.𝓛 → E d} (hX : D.IsMotion a X) : ∀ j ∉ (hD.finite_ret ha).toFinset, X j = 0 :=
  fun j hj => hX.2 j fun h => hj ((hD.finite_ret ha).mem_toFinset.2 h)

/-- the retained mass as a power of `a⁻¹` -/
theorem exists_ret_mass_pow : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ha : 0 < a, 1 + ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j ≤ C * a⁻¹ ^ d := by
  obtain ⟨C, hC, h⟩ := hD.exists_ret_mass
  have hB := hD.B₀_pos
  refine ⟨1 + C * (D.B₀ + 1) ^ d, by linarith [show 0 ≤ C * (D.B₀ + 1) ^ d by positivity], ?_⟩
  filter_upwards [h, eventually_small one_pos] with a h1 ⟨_, ha1⟩ ha
  rw [hD.tsum_ret ha] at h1
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have h2 : D.R a + 1 ≤ (D.B₀ + 1) * a⁻¹ := by rw [Data.R, div_eq_mul_inv]; linarith
  have h3 : 0 ≤ D.R a := (div_pos hB ha).le
  calc _ ≤ 1 * a⁻¹ ^ d + C * ((D.B₀ + 1) * a⁻¹) ^ d := by
        refine add_le_add (by rw [one_mul]; exact one_le_pow₀ hai) (h1.trans ?_); gcongr
    _ = _ := by rw [mul_pow]; ring

/-- the array of `CutDefs` at `t = t(a)`: the bounds of the nodes and of the motions -/
theorem exists_node : ∃ W : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ D.r a ≤ a ∧ (∀ k, ‖D.wt (D.t a) k‖ ≤ W) ∧ ∀ X, D.IsMotion a X → ∀ j, ‖X j‖ ≤ a := by
  obtain ⟨W, -, h⟩ := hD.exists_scale
  exact ⟨W, h.mono fun a h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
end Data.OK
end SGF.Arr
