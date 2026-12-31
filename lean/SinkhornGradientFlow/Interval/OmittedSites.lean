module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The contribution of the omitted sites

Manuscript lines 11884-11925, as a statement on integrals: `z_j = -∫ S_j`, `z_0 = -∫ S_0`, `A` is the inverse matrix, `P` the row
`K(x, X) A`, `J` the set of derivative entries. -/

public section
open MeasureTheory Set
namespace SGF

theorem abs_le_of_omitted {n : ℕ} {μ : Measure ℝ} {I : Set ℝ} (hI : MeasurableSet I) {A : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {S : Fin n → ℝ → ℝ} {S₀ : ℝ → ℝ} {z : Fin n → ℝ} {z₀ : ℝ} (hS : ∀ j, Integrable (S j) μ) (hz : ∀ j, ∫ y, S j y ∂μ = -z j)
    (hS₀ : Integrable S₀ μ) (hz₀ : ∫ y, S₀ y ∂μ = -z₀) {J : Fin n → Prop} (hz0 : ∀ j, ¬J j → z j = 0) (hz1 : ∀ j, 0 ≤ z j)
    (hA : ∀ k l, J k → J l → 0 < A k l) (hLI : ∀ k, J k → ∀ᵐ y ∂μ, y ∈ I → 0 ≤ ∑ j, A k j * S j y)
    (hHI : ∀ᵐ y ∂μ, y ∈ I → S₀ y - ∑ j, P j * S j y = 0) {G : ℝ → ℝ} (hG : IntegrableOn G Iᶜ μ) (hG0 : ∀ y, 0 ≤ G y)
    (hLb : ∀ k, J k → ∀ y ∈ Iᶜ, |∑ j, A k j * S j y| ≤ √(A k k) * G y) (hHb : ∀ y ∈ Iᶜ, |S₀ y - ∑ j, P j * S j y| ≤ G y)
    {q : ℝ} (hq : 0 ≤ q) (hP : ∀ j, J j → |P j| ≤ √(A j j) * q) : |z₀| ≤ (1 + n * q) * ∫ y in Iᶜ, G y ∂μ := by
  classical
  set T := ∫ y in Iᶜ, G y ∂μ with hT
  have hT0 : 0 ≤ T := integral_nonneg hG0
  have hsum (c : Fin n → ℝ) : Integrable (fun y => ∑ j, c j * S j y) μ ∧ ∫ y, ∑ j, c j * S j y ∂μ = -∑ j, c j * z j := by
    refine ⟨integrable_finsetSum _ fun j _ => (hS j).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun j _ => (hS j).const_mul _, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hz]; ring
  -- `√(d_i) z_i ≤ T`
  have h1 (k : Fin n) (hk : J k) : √(A k k) * z k ≤ T := by
    have hd := hA k k hk hk
    obtain ⟨i1, e1⟩ := hsum (A k)
    have h2 : A k k * z k ≤ ∑ j, A k j * z j := by
      refine Finset.single_le_sum (f := fun j => A k j * z j) (fun j _ => ?_) (Finset.mem_univ k)
      by_cases hj : J j
      · exact mul_nonneg (hA k j hk hj).le (hz1 j)
      · simp only [hz0 j hj, mul_zero, le_refl]
    have h3 : 0 ≤ ∫ y in I, ∑ j, A k j * S j y ∂μ :=
      setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hI).2 (hLI k hk))
    have h4 : -∫ y in Iᶜ, ∑ j, A k j * S j y ∂μ ≤ √(A k k) * T := by
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs, hT, ← integral_const_mul]
      exact norm_integral_le_of_norm_le (hG.const_mul _) ((ae_restrict_iff' hI.compl).2 (.of_forall fun y hy => hLb k hk y hy))
    have h5 := integral_add_compl hI i1
    have h6 : A k k * z k ≤ √(A k k) * T := by linarith
    have h7 : 0 < √(A k k) := Real.sqrt_pos.2 hd
    refine le_of_mul_le_mul_left ?_ h7
    rwa [← mul_assoc, Real.mul_self_sqrt hd.le]
  -- the representation of `z_1(x)`
  obtain ⟨i2, e2⟩ := hsum P
  have h2 : z₀ = ∑ j, P j * z j - ∫ y in Iᶜ, (S₀ y - ∑ j, P j * S j y) ∂μ := by
    have h3 := integral_add_compl hI (hS₀.sub i2)
    have h4 : ∫ y in I, (S₀ - fun y => ∑ j, P j * S j y) y ∂μ = 0 :=
      (integral_congr_ae ((ae_restrict_iff' hI).2 hHI)).trans (integral_zero _ _)
    have h5 : ∫ y, (S₀ - fun y => ∑ j, P j * S j y) y ∂μ = -z₀ + ∑ j, P j * z j := by
      rw [integral_sub' hS₀ i2, hz₀, e2]; ring
    rw [h4, h5, zero_add] at h3
    change ∫ y in Iᶜ, (S₀ y - ∑ j, P j * S j y) ∂μ = _ at h3
    linarith
  have h3 : |∫ y in Iᶜ, (S₀ y - ∑ j, P j * S j y) ∂μ| ≤ T := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hG ((ae_restrict_iff' hI.compl).2 (.of_forall fun y hy => hHb y hy))
  have h4 : |∑ j, P j * z j| ≤ n * (q * T) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin n, q * T := Finset.sum_le_sum fun j _ => by
          by_cases hj : J j
          · rw [abs_mul, abs_of_nonneg (hz1 j)]
            calc _ ≤ √(A j j) * q * z j := mul_le_mul_of_nonneg_right (hP j hj) (hz1 j)
              _ = q * (√(A j j) * z j) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (h1 j hj) hq
          · rw [hz0 j hj, mul_zero, abs_zero]; positivity
      _ = _ := by simp
  rw [h2]
  calc _ ≤ |∑ j, P j * z j| + |∫ y in Iᶜ, (S₀ y - ∑ j, P j * S j y) ∂μ| := abs_sub _ _
    _ ≤ n * (q * T) + T := add_le_add h4 h3
    _ = _ := by ring

end SGF
