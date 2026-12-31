module
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Independent.CodeQuadratureStatement

/-! # The nodes of the final assembly, l. 18338–18339

Lemma C.4 is applied with `B = 1` and the nodes are multiplied by `B`; so the threshold for the prime `J` does not depend on `B`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem lineGaussian_eq_map (B : ℝ) : lineGaussian B = (gaussianReal 0 1).map fun x => B * x := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, lineGaussian]
  rfl

theorem integral_pow_lineGaussian (B : ℝ) (k : ℕ) : ∫ x, x ^ k ∂lineGaussian B = B ^ k * ∫ x, x ^ k ∂lineGaussian 1 := by
  rw [lineGaussian_eq_map, integral_map (by fun_prop) (by fun_prop), lineGaussian_eq_map 1, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp only [mul_pow, one_mul]

/-- **l. 18338–18339**: the nodes of Lemma C.4 for the standard Gaussian, rescaled by `B`. The size of the prime `J`
does not depend on `B` -/
theorem exists_nodes : ∃ J₀ : ℕ, ∀ J : ℕ, J.Prime → J₀ ≤ J → ∀ [NeZero J], ∀ B : ℝ, 0 < B →
    ∃ h : ZMod J → ℝ, IsNodes J B h := by
  obtain ⟨J₀, H⟩ := code_quadrature 1 one_pos 120 le_rfl
  refine ⟨J₀, fun J hJ hJ0 _ B hB => ?_⟩
  obtain ⟨h, h1, h2, h3⟩ := H J hJ hJ0
  refine ⟨fun s => B * h s, fun s s' e => h1 (mul_left_cancel₀ hB.ne' e), fun k hk => ?_, fun n hn P Q hP hQ e => ?_⟩
  · simp only [mul_pow]
    rw [← Finset.mul_sum, mul_left_comm, h2 k hk, integral_pow_lineGaussian]; rfl
  · have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have hd : (Polynomial.C (B : ℂ) * Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X _ hB'
    have hc : ∀ P : Polynomial ℂ, P.natDegree ≤ 52 → (P.comp (Polynomial.C (B : ℂ) * Polynomial.X)).natDegree ≤ 52 := fun P hP => by
      rwa [Polynomial.natDegree_comp, hd, mul_one]
    have h0 : ∀ P : Polynomial ℂ, P.comp (Polynomial.C (B : ℂ) * Polynomial.X) = 0 → P = 0 := fun P hP => by
      rcases Polynomial.comp_eq_zero_iff.1 hP with h | ⟨-, h⟩
      · exact h
      · rw [h, Polynomial.natDegree_C] at hd; exact absurd hd (by norm_num)
    obtain ⟨g1, g2⟩ := h3 n hn _ _ (hc P hP) (hc Q hQ) fun s => by
      have := e s
      push_cast at this
      simpa [Polynomial.eval_comp] using this
    exact ⟨h0 _ g1, h0 _ g2⟩

end SGF.EndText
