module
public import SinkhornGradientFlow.Background.CutFirstC
public import SinkhornGradientFlow.Independent.CutTargetLog
import SinkhornGradientFlow.Strip.Cutoff

/-! # Both marginals of the array converge to the background

Manuscript, l. 6679-6680, 7374 and 7630 (N143). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- **l. 6679–6680**: `s_a → b_u` in `W₂`; and `p_a → b_u` in `W₂`, which follows from the preceding statement (l. 7374, 7630) -/
theorem marginals_tendsto (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i)
    {b : PTwo (E d)} (hb : IsBackground ε lam D.α D.u b) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
      ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → dist s b ≤ η ∧ dist p b ≤ η := by
  obtain ⟨e₀, he₀, h⟩ := Strip.exists_logRatio_dist_lt (background_hasGaussianMoment hF hlam hb) hη
  filter_upwards [first_law_dist_le hF hlam hb hη, target_log_ratio hF hR hlam hb 0 he₀] with a h1 h2 X hX e he s p hp
  obtain ⟨v, hv, h3⟩ := h2 X hX e he s p hp
  refine ⟨h1 X hX _ s p hp, (h p v hv fun x => ?_).le⟩
  have := h3 0 le_rfl x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

end SGF.Arr
