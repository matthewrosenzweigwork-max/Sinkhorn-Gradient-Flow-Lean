module

public import SinkhornGradientFlow.Independent.ArrayMain

/-! # Lemma `ng:lem:code-array` (line 15969) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF

theorem code_array (J : ℕ) [NeZero J] (hJ : 2 ≤ J) :
    (∃ v : ZMod J → E (J - 1), IsCodeFrame J v) ∧
    ∀ v : ZMod J → E (J - 1), IsCodeFrame J v →
      (∑ c, v c = 0 ∧ ∀ u w, (J : ℝ)⁻¹ * ∑ c, ⟪v c, u⟫ * ⟪v c, w⟫ = ⟪u, w⟫) ∧
      ∀ᶠ e : ℕ in atTop, ∀ δ, 0 < δ → δ < 1 → ∃ (c₀ : ℝ) (Ck : ℕ → ℝ) (η₀ : ℝ), 0 < c₀ ∧ 0 < η₀ ∧
        ∀ η, 0 < η → η < η₀ → ∃ S : SiteArray J e, S.IsCode v η ∧ ∃ θ₁ > 0, ∀ θ₀, 0 < θ₀ → θ₀ < θ₁ →
          ∃ t₁ > 0, ∃ p r, IsBlockFamily S δ θ₀ t₁ c₀ Ck p r ∧ IsFlat S t₁ p := by
  refine ⟨CodeArr.exists_frame J, fun v hv => ⟨⟨CodeArr.frame_sum hv, CodeArr.frame_parseval hv⟩, ?_⟩⟩
  obtain ⟨Λ, _, _, _, g, mom'⟩ := CodeArr.exists_letters
  obtain ⟨D0, hD0⟩ := CodeArr.exists_prime_window
    (J * 24 ^ (J - 1) * 2 * (5 * 5 ^ 25 * Fintype.card Λ ^ 25))
  refine eventually_atTop.2 ⟨max D0 1, fun e he δ δ0 _ => ?_⟩
  obtain ⟨p, pp, p28, pe, count⟩ := hD0 e (le_of_max_le_left he)
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨ζ, c₀, Ck, ζ0, c00, blk⟩ := CodeArr.block_family J e δ δ0
  obtain ⟨η₀, η00, arr⟩ := CodeArr.exists_array hJ hv (le_of_max_le_right he) g mom' p28 pe count ζ ζ0
  refine ⟨c₀, Ck, η₀, c00, η00, fun η η0 ηη => ?_⟩
  obtain ⟨S, code, close⟩ := arr η η0 ηη
  exact ⟨S, code, blk v η S code close⟩

end SGF
