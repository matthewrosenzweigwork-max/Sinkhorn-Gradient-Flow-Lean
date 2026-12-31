module
public import SinkhornGradientFlow.Flow.JacobianWeight
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The logarithm of the determinant of a perturbation of the identity

Manuscript, Section 7.2, lines 9048–9055, and the change of variables of lines 9030–9047 on the set where the map is
injective. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- the square of the Hilbert–Schmidt norm -/
@[expose] def hsSq (A : V →L[ℝ] V) : ℝ := ∑ i, ‖A (stdOrthonormalBasis ℝ V i)‖ ^ 2

theorem hsSq_nonneg (A : V →L[ℝ] V) : 0 ≤ hsSq A := Finset.sum_nonneg fun _ _ => by positivity

theorem hsSq_le (A : V →L[ℝ] V) : hsSq A ≤ Module.finrank ℝ V * ‖A‖ ^ 2 := by
  calc hsSq A ≤ ∑ _i : Fin (Module.finrank ℝ V), ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := A.le_opNorm (stdOrthonormalBasis ℝ V i)
        rw [(stdOrthonormalBasis ℝ V).norm_eq_one, mul_one] at this
        gcongr
    _ = _ := by simp

theorem hsSq_smul (h : ℝ) (A : V →L[ℝ] V) : hsSq (h • A) = h ^ 2 * hsSq A := by
  have e (v : V) : (h • A) v = h • A v := rfl
  simp only [hsSq, e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem hsSq_eq_trace {A : V →L[ℝ] V} (hA : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) :
    hsSq A = LinearMap.trace ℝ V (A.toLinearMap ∘ₗ A.toLinearMap) := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V), hsSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ⟪stdOrthonormalBasis ℝ V i, A (A (stdOrthonormalBasis ℝ V i))⟫
  rw [← real_inner_self_eq_norm_sq, ← hA]
  exact real_inner_comm _ _

/-- l. 9048 -/
theorem sub_sq_le_log_one_add {z : ℝ} (hz : |z| ≤ 1 / 2) : z - z ^ 2 ≤ Real.log (1 + z) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h3 : 0 < 1 + z := by linarith
  rcases le_total 0 z with h0 | h0
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h3)
    have e : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    rw [e, le_div_iff₀ h3]
    nlinarith [pow_nonneg h0 3]
  · rw [Real.le_log_iff_exp_le h3]
    set x := -z with hx
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 / 2 := by linarith
    have h4 := Real.quadratic_le_exp_of_nonneg (x := x + x ^ 2) (by positivity)
    have h5 : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by linarith))
      have h6 : (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) = 1 + x ^ 2 / 2 * (1 - x - x ^ 2 - x ^ 3) := by ring
      rw [h6]
      have h7 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have h8 : x ^ 3 ≤ 1 / 8 := by nlinarith
      have : 0 ≤ x ^ 2 / 2 * (1 - x - x ^ 2 - x ^ 3) := mul_nonneg (by positivity) (by linarith)
      linarith
    have e1 : z - z ^ 2 = -(x + x ^ 2) := by rw [hx]; ring
    have e2 : 1 + z = 1 - x := by rw [hx]; ring
    rw [e1, e2, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact h5

/-- l. 9048: `log(1+z) ≥ z - z²` on each eigenvalue -/
theorem trace_sub_hsSq_le_log_det {A : V →L[ℝ] V} (hA : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (h : ‖A‖ ≤ 1 / 2) :
    0 < (ContinuousLinearMap.id ℝ V + A).det ∧
      (1 / 2 : ℝ) ^ Module.finrank ℝ V ≤ (ContinuousLinearMap.id ℝ V + A).det ∧
      LinearMap.trace ℝ V A.toLinearMap - hsSq A ≤ Real.log (ContinuousLinearMap.id ℝ V + A).det ∧
      Real.log (ContinuousLinearMap.id ℝ V + A).det ≤ LinearMap.trace ℝ V A.toLinearMap := by
  set T : V →ₗ[ℝ] V := (ContinuousLinearMap.id ℝ V + A).toLinearMap with hT
  have hTs : T.IsSymmetric := fun u v => by
    change ⟪u + A u, v⟫ = ⟪u, v + A v⟫
    rw [inner_add_left, inner_add_right, hA]
  set b := hTs.eigenvectorBasis rfl with hb
  set μ := hTs.eigenvalues rfl with hμ
  have hAb (i) : A (b i) = (μ i - 1) • b i := by
    have h1 : T (b i) = μ i • b i := hTs.apply_eigenvectorBasis rfl i
    have h2 : T (b i) = b i + A (b i) := rfl
    rw [sub_smul, one_smul, ← h1, h2, add_sub_cancel_left]
  have hdet : (ContinuousLinearMap.id ℝ V + A).det = ∏ i, μ i := by
    have := hTs.det_eq_prod_eigenvalues rfl
    simpa using this
  have htr : LinearMap.trace ℝ V A.toLinearMap = ∑ i, (μ i - 1) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪b i, A (b i)⟫ = _
    rw [hAb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
  have hhs : hsSq A = ∑ i, (μ i - 1) ^ 2 := by
    rw [hsSq_eq_trace hA, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪b i, A (A (b i))⟫ = _
    rw [hAb, map_smul, hAb, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
  have hle (i) : |μ i - 1| ≤ 1 / 2 := by
    have h1 := A.le_opNorm (b i)
    rw [hAb, norm_smul, b.norm_eq_one, mul_one, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans h
  have hlow (i) : 1 / 2 ≤ μ i := by linarith [(abs_le.1 (hle i)).1]
  have hpos (i) : 0 < μ i := by linarith [hlow i]
  refine ⟨by rw [hdet]; exact Finset.prod_pos fun i _ => hpos i, ?_, ?_, ?_⟩
  · rw [hdet]
    calc (1 / 2 : ℝ) ^ Module.finrank ℝ V = ∏ _i : Fin (Module.finrank ℝ V), (1 / 2 : ℝ) := by simp
      _ ≤ _ := by gcongr with i _; exact hlow i
  · rw [hdet, Real.log_prod fun i _ => (hpos i).ne', htr, hhs, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := sub_sq_le_log_one_add (z := μ i - 1) (hle i)
    rwa [add_sub_cancel] at h1
  · rw [hdet, Real.log_prod fun i _ => (hpos i).ne', htr]
    exact Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hpos i)

end SGF
