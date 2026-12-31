module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix

/-!
# Solving an analytic family of linear systems (manuscript line 7325)

If the matrices `M s` depend analytically on `s` and `M 1` is surjective, then `M s x = b` has
solutions of size `O(s^{-J})` for small `s > 0`.
-/

public section
open Filter Topology Set Matrix
namespace SGF.Interp

lemma analytic_det {α : Type*} [Fintype α] [DecidableEq α] (G : ℝ → Matrix α α ℝ)
    (hG : ∀ i j x, AnalyticAt ℝ (fun s => G s i j) x) (x : ℝ) :
    AnalyticAt ℝ (fun s => (G s).det) x := by
  simp only [det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => hG _ _ _

theorem exists_solution_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (M : ℝ → Matrix α β ℝ) (hM : ∀ i j x, AnalyticAt ℝ (fun s => M s i j) x)
    (hsurj : ∀ b : α → ℝ, ∃ x : β → ℝ, M 1 *ᵥ x = b) (b : α → ℝ) :
    ∃ (C : ℝ) (J : ℕ), 0 < C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x : β → ℝ,
      M s *ᵥ x = b ∧ ∑ j, |x j| ≤ C * s⁻¹ ^ J := by
  set G : ℝ → Matrix α α ℝ := fun s => M s * (M s)ᵀ with hG
  have hGa : ∀ i j x, AnalyticAt ℝ (fun s => G s i j) x := by
    intro i j x
    simp only [hG, mul_apply, transpose_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (hM i k x).mul (hM j k x)
  have h1 : (G 1).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hGv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have hT : (M 1)ᵀ *ᵥ v = 0 := by
      have : (M 1)ᵀ *ᵥ v ⬝ᵥ (M 1)ᵀ *ᵥ v = 0 := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]
        change G 1 *ᵥ v ⬝ᵥ v = 0
        rw [hGv, zero_dotProduct]
      exact dotProduct_self_eq_zero.1 this
    obtain ⟨u, hu⟩ := hsurj v
    have : v ⬝ᵥ v = 0 := by
      conv_lhs => arg 2; rw [← hu]
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, zero_dotProduct]
    exact hv (dotProduct_self_eq_zero.1 this)
  set δ : ℝ → ℝ := fun s => (G s).det with hδ
  have hδa : ∀ x, AnalyticAt ℝ δ x := analytic_det G hGa
  have hne : ¬∀ᶠ s in 𝓝 (0 : ℝ), δ s = 0 := by
    intro h
    have hon : AnalyticOnNhd ℝ δ univ := fun x _ => hδa x
    exact h1 (hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) h (mem_univ 1))
  obtain ⟨J, g, hg, hg0, hfac⟩ := (hδa 0).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  -- the numerator of Cramer's rule
  set y : ℝ → β → ℝ := fun s => (M s)ᵀ *ᵥ ((G s).adjugate *ᵥ b) with hy
  have hyc : ContinuousAt (fun s => ∑ j, |y s j|) 0 := by
    have hGc : Continuous G := by
      refine continuous_matrix fun i j => ?_
      exact continuous_iff_continuousAt.2 fun x => (hGa i j x).continuousAt
    have hMc : Continuous M := by
      refine continuous_matrix fun i j => ?_
      exact continuous_iff_continuousAt.2 fun x => (hM i j x).continuousAt
    have : Continuous y := Continuous.matrix_mulVec hMc.matrix_transpose
      (hGc.matrix_adjugate.matrix_mulVec continuous_const)
    exact (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp this).abs).continuousAt
  set K := (∑ j, |y 0 j|) + 1 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ ∑ j, |y 0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hg' : (0 : ℝ) < |g 0| := abs_pos.2 hg0
  refine ⟨2 * K / |g 0|, J, by positivity, ?_⟩
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∑ j, |y s j| < K :=
    hyc.tendsto.eventually_lt_const (by linarith)
  have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), |g 0| / 2 < |g s| :=
    hg.continuousAt.abs.tendsto.eventually_const_lt (by linarith)
  filter_upwards [nhdsWithin_le_nhds (e1.and (e2.and hfac)), self_mem_nhdsWithin] with s hs hs0
  obtain ⟨hsK, hsg, hsf⟩ := hs
  have hs0 : 0 < s := hs0
  rw [sub_zero, smul_eq_mul] at hsf
  have hgs : 0 < |g s| := lt_trans (by positivity) hsg
  have hδs : δ s ≠ 0 := by
    rw [hsf]
    exact mul_ne_zero (pow_ne_zero _ hs0.ne') (abs_pos.1 hgs)
  refine ⟨(δ s)⁻¹ • y s, ?_, ?_⟩
  · rw [mulVec_smul, hy]
    simp only [mulVec_mulVec]
    rw [← Matrix.mul_assoc]
    change (δ s)⁻¹ • ((G s * (G s).adjugate) *ᵥ b) = b
    rw [mul_adjugate, smul_mulVec, one_mulVec, smul_smul]
    change ((δ s)⁻¹ * δ s) • b = b
    rw [inv_mul_cancel₀ hδs, one_smul]
  · have e : ∑ j, |((δ s)⁻¹ • y s) j| = |δ s|⁻¹ * ∑ j, |y s j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    have hδabs : s ^ J * (|g 0| / 2) ≤ |δ s| := by
      rw [hsf, abs_mul, abs_of_pos (pow_pos hs0 J)]
      exact mul_le_mul_of_nonneg_left hsg.le (pow_nonneg hs0.le J)
    have hpos : 0 < s ^ J * (|g 0| / 2) := by positivity
    rw [e]
    calc |δ s|⁻¹ * ∑ j, |y s j| ≤ (s ^ J * (|g 0| / 2))⁻¹ * K :=
          mul_le_mul (inv_anti₀ hpos hδabs) hsK.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (inv_nonneg.2 hpos.le)
      _ = 2 * K / |g 0| * s⁻¹ ^ J := by
          rw [inv_pow]
          field_simp

end SGF.Interp
