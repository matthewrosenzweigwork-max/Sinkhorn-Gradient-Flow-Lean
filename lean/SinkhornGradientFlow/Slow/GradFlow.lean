module

public import SinkhornGradientFlow.Slow.StateBasic
public import SinkhornGradientFlow.Slow.Expansion

/-! # Proposition C.11: the velocity is the negative gradient of the energy up to `𝒫 t`, (ng:eq:energy-ineq), first formula -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- **l. 17746–17758, (ng:eq:energy-ineq), first formula** -/
theorem gradient_flow (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    ∀ᵐ w ∂Λ.P, ‖Z.V w + (t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w‖ ≤ cP Ccut t C * t := by
  obtain ⟨t₀, t0, t1, hball⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨C, t₀', t0', h⟩ := gradient_expansion (D := D) Ccut
  obtain ⟨C', -, hC⟩ : Pl Ccut fun t => 1 + cP Ccut t C := by pl
  refine ⟨C', min t₀ t₀', lt_min t0 t0', fun t ht ht₁ Λ Z => ?_⟩
  have htt := ht.2.trans_le (min_le_left _ _)
  have hb := hball t ⟨ht.1, htt⟩ Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith [hb.1]
  have p48 := pow_pos ht.1 48
  filter_upwards [Z.vel, h t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ ht₁ Z.ε Z.coeff Λ Z.X Z.measX (hb.2.mono fun w hw => hw.1) Z.q Z.law] with w h1 h2
  have e : Z.V w + (t ^ 48)⁻¹ • Λ.gradE Z.ε t Z.X w = (Z.V w - (t ^ 48)⁻¹ • velocity Z.ε Z.q (D.p t) (Z.X w)) +
      (t ^ 48)⁻¹ • (Λ.gradE Z.ε t Z.X w + velocity Z.ε Z.q (D.p t) (Z.X w)) := by
    rw [smul_add]; abel
  rw [e]
  have h3 : ‖(t ^ 48)⁻¹ • (Λ.gradE Z.ε t Z.X w + velocity Z.ε Z.q (D.p t) (Z.X w))‖ ≤ cP Ccut t C * t := by
    rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg ht.1.le, inv_mul_le_iff₀ p48]
    exact h2.trans (le_of_eq (by ring))
  refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC t hL)) ht.1.le)
  nlinarith [ht.1]

end SGF.SlowText.Data
