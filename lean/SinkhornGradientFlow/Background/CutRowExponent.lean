module
public import SinkhornGradientFlow.Background.CutScale

/-! # The two exponents of the residual

Manuscript, l. 6571-6577 (N141): after division by `ℓ_a r_a²` the two exponentials of the residual have positive exponents `ν₁`, `ν₂`. -/

public section
open Filter Topology Set SGF
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N}

/-- **l. 6571–6577** -/
theorem residual_exponents (hD : D.OK) : 0 < (D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b ∧ 0 < D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b ∧
    ∀ a : ℝ, 0 < a → Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) =
        D.l a * D.r a ^ 2 * Real.exp (-(((D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b) / a ^ 2)) ∧
      D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) =
        D.l a * D.r a ^ 2 * Real.exp (-((D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b) / a ^ 2)) := by
  refine ⟨by linarith [hD.b_low], by nlinarith [hD.b_high, hD.b_pos], fun a ha => ⟨?_, ?_⟩⟩
  · rw [D.l_eq, D.r_eq, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; push_cast; ring
  · rw [mul_assoc, mul_assoc, D.r_eq, Data.t, ← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp; push_cast; ring
end SGF.Arr
