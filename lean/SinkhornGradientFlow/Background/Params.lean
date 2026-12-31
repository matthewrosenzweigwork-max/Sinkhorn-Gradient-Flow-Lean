module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! # The parameters of the array

Support for Proposition 5.5 (manuscript, Section 5.4, "The parameters", from line 6300). The numerical conditions under
which the residual is small against the interpolated maxima. Here `η` bounds the frequencies of the interpolant in the
variable `y`, and `η² < M` is the range condition of the proposition. -/

public section
namespace SGF

/-- the choice of the cutoffs and rates -/
theorem exists_params {α η M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hη : 0 ≤ η) (hM : η ^ 2 < M) (J : ℕ) :
    ∃ ϑ δ γ β Δ B₀ : ℝ, 0 < ϑ ∧ ϑ ^ 2 < M ∧ 0 < δ ∧ γ ^ 2 < 1 ∧ 0 < β ∧ 0 ≤ Δ ∧ 0 < B₀ ∧ α * B₀ + α + Δ ≤ B₀ ∧
      (η + 2 * δ) ^ 2 / 2 + (3 * J + 4) * β ≤ γ ^ 2 * ϑ ^ 2 / 2 ∧ (3 * J + 3) * β ≤ γ ^ 2 * δ ^ 2 / 2 ∧
      (η + 2 * δ) ^ 2 / 2 + (3 * J + 4) * β ≤ (1 - α ^ 2) / 8 * Δ ^ 2 := by
  have hM0 : 0 ≤ M := (sq_nonneg η).trans hM.le
  set m := √M with hm
  have hmM : m ^ 2 = M := Real.sq_sqrt hM0
  have hηm : η < m := by
    rw [← hmM] at hM; exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hM
  set g := m - η with hg
  have hg0 : 0 < g := sub_pos.2 hηm
  have hm' : m = η + g := by rw [hg]; ring
  have hϑ : 0 < η + 7 / 8 * g := by positivity
  have hJ : (0 : ℝ) < 3 * J + 4 := by positivity
  set γ := (η + g / 2) / (η + 7 / 8 * g) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := (div_lt_one hϑ).2 (by linarith)
  have hγϑ : γ ^ 2 * (η + 7 / 8 * g) ^ 2 = (η + g / 2) ^ 2 := by rw [hγ, div_pow, div_mul_cancel₀ _ (by positivity)]
  set β : ℝ := min (((η + g / 2) ^ 2 - (η + g / 4) ^ 2) / 2) (γ ^ 2 * (g / 8) ^ 2 / 2) / (3 * (J : ℝ) + 4) with hβ
  have hmin : 0 < min (((η + g / 2) ^ 2 - (η + g / 4) ^ 2) / 2) (γ ^ 2 * (g / 8) ^ 2 / 2) :=
    lt_min (by nlinarith) (by positivity)
  have hβ0 : 0 < β := div_pos hmin hJ
  have hβJ : (3 * (J : ℝ) + 4) * β = min (((η + g / 2) ^ 2 - (η + g / 4) ^ 2) / 2) (γ ^ 2 * (g / 8) ^ 2 / 2) :=
    mul_div_cancel₀ _ hJ.ne'
  have hα : 0 < 1 - α ^ 2 := by nlinarith
  have hα' : 0 < 1 - α := by linarith
  set s := (η + 2 * (g / 8)) ^ 2 / 2 + (3 * (J : ℝ) + 4) * β with hs
  have hs0 : 0 ≤ s := by positivity
  set Δ := 8 * s / (1 - α ^ 2) + 1 with hΔ
  have hΔ1 : 1 ≤ Δ := by have : 0 ≤ 8 * s / (1 - α ^ 2) := by positivity
                         linarith
  refine ⟨η + 7 / 8 * g, g / 8, γ, β, Δ, (α + Δ) / (1 - α), hϑ, ?_, by positivity, by nlinarith, hβ0, by linarith,
    by positivity, ?_, ?_, ?_, ?_⟩
  · rw [← hmM, hm']; gcongr; linarith
  · refine le_of_eq ?_; field_simp; ring
  · rw [hγϑ, hβJ]
    have := min_le_left (((η + g / 2) ^ 2 - (η + g / 4) ^ 2) / 2) (γ ^ 2 * (g / 8) ^ 2 / 2)
    nlinarith
  · have := min_le_right (((η + g / 2) ^ 2 - (η + g / 4) ^ 2) / 2) (γ ^ 2 * (g / 8) ^ 2 / 2)
    linarith
  · have h1 : s ≤ (1 - α ^ 2) / 8 * Δ := by
      have : (1 - α ^ 2) / 8 * Δ = s + (1 - α ^ 2) / 8 := by rw [hΔ]; field_simp
      rw [this]; linarith
    refine h1.trans ?_
    gcongr
    nlinarith
end SGF
