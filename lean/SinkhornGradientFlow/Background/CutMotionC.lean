module
public import SinkhornGradientFlow.Background.CutScale

/-! # N153: the coefficients of the array before and after the motions

Manuscript, l. 7827-7836. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N}

/-- the change of a plane wave under a motion of the point -/
theorem norm_plane_sub_le (ξ x y : E d) :
    ‖Complex.exp (-(Complex.I * (⟪ξ, x⟫ : ℝ))) - Complex.exp (-(Complex.I * (⟪ξ, y⟫ : ℝ)))‖ ≤ ‖ξ‖ * ‖x - y‖ := by
  have h1 : Complex.exp (-(Complex.I * (⟪ξ, x⟫ : ℝ))) - Complex.exp (-(Complex.I * (⟪ξ, y⟫ : ℝ))) =
      Complex.exp (Complex.I * ((-⟪ξ, y⟫ : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((-⟪ξ, x - y⟫ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]; congr 2 <;> push_cast <;> ring
  rw [h1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [norm_neg]; exact norm_inner_le_norm _ _

/-- **l. 7827–7829**: before the motions the nonconstant frequencies retained by `T_a` have coefficients `O(t)` -/
theorem retained_coefficients (hD : D.OK) : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l ∈ frequencies D.𝓛, l ≠ 0 → ‖l‖ ≤ D.θ₂ →
    ‖∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.wt t k⟫ : ℝ)))‖ ≤ C * t := by
  refine ⟨D.θ₂ * D.C, ?_⟩
  filter_upwards [hD.interp] with t ht l hl hl0 hlθ
  have h0 : 0 ≤ D.θ₂ := (norm_nonneg l).trans hlθ
  have hv : ∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.w k⟫ : ℝ))) = 0 := by
    have h1 := hD.cubature.cancel l hl hl0 ((Real.lt_sqrt (norm_nonneg l)).1 (hlθ.trans_lt hD.θ₂_lt))
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [map_sum, map_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← sub_zero (∑ k, _), ← hv, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k, D.om k * (D.θ₂ * (D.C * t)) := norm_sum_le_of_le _ fun k _ => by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD.cubature.pos k).le]
        exact mul_le_mul_of_nonneg_left ((norm_plane_sub_le _ _ _).trans (mul_le_mul hlθ (ht.2 k).1 (norm_nonneg _) h0)) (hD.cubature.pos k).le
    _ = _ := by rw [← Finset.sum_mul, hD.cubature.sum_one]; ring

/-- **l. 7829–7836**: the change of the Fourier transform by the independent motions -/
theorem motion_transform (hD : D.OK) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ ξ : E d,
    ‖∑' j : D.ret a, (D.mass a j.1 : ℂ) * (Complex.exp (-(Complex.I * (⟪ξ, D.pos a X j.1⟫ : ℝ))) - Complex.exp (-(Complex.I * (⟪ξ, D.pos0 a j.1⟫ : ℝ))))‖ ≤
        ‖ξ‖ * D.r a * ∑' j : D.ret a, D.mass a j.1 ∧
      ‖ξ‖ * D.r a * ∑' j : D.ret a, D.mass a j.1 ≤ C * ‖ξ‖ * D.r a * (D.R a + 1) ^ d := by
  obtain ⟨C, hC, hm⟩ := hD.exists_ret_mass
  refine ⟨C, ?_⟩
  filter_upwards [hm, self_mem_nhdsWithin] with a h1 (ha : 0 < a) X hX ξ
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have h0 : 0 ≤ ‖ξ‖ * D.r a := mul_nonneg (norm_nonneg _) (D.r_pos a).le
  refine ⟨?_, ?_⟩
  · rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    have h2 := norm_plane_sub_le ξ (D.pos a X j.1) (D.pos0 a j.1)
    rw [Data.pos, add_sub_cancel_left] at h2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD.mass_nonneg ha.le _), mul_comm (‖ξ‖ * D.r a)]
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hX.1 _) (norm_nonneg _))) (hD.mass_nonneg ha.le _)
  · calc _ ≤ ‖ξ‖ * D.r a * (C * (D.R a + 1) ^ d) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring

end SGF.Arr
