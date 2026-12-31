module
public import SinkhornGradientFlow.Background.CutRowConcave
public import SinkhornGradientFlow.Background.CutPairStrict
import SinkhornGradientFlow.Background.NonGaussian

/-! # Critical sites form a strict finite equilibrium

Manuscript, l. 6611-6619 and 6682-6685 (N143). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- **l. 6611–6619 and 6682–6685**: at a motion whose sites are critical, `s_a` is a strict finite equilibrium for `p_a`, and `p_a` is not Gaussian -/
theorem critical_pair (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∀ j ∈ D.ret a, gradient (D.fX ϑ a X e) (D.pos a X j) = 0) → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
      HasStrictEquilibrium ε p s ∧ ¬ IsGaussian p.meas := by
  have hD := hF.ok
  obtain ⟨c₁, hc₁, h⟩ := log_ratio_concave hF hR
  filter_upwards [pair_ready hF ε, h 1 one_pos, eventually_sites_injective hD] with a ⟨ha, hne, h1⟩ h2 h3 X hX e he hcrit s p hp
  obtain ⟨k1, k2, ⟨b, hb, k3⟩, -, -, k6⟩ := h1 X hX e he
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have hw := hD.weight_pos ha X
  have hL := k6 inferInstance
  have hl := D.l_pos a
  rw [hD.sig_eq] at hp
  have hp' : Cut.IsPair ε _ _ s p := hp
  have hs : HasStrictEquilibrium ε p s := by
    obtain ⟨n, i, q, κ, hq⟩ := hp'.exists_strict (z := fun j : D.ret a => D.pos a X j) ((h3 X hX).comp Subtype.val_injective) hw hb k3 k1
      (fun j => by rw [← hL]; exact hcrit j j.2) (κ := c₁ * D.l a * a⁻¹ ^ 2) (by positivity) fun j v => by
        rw [← hL]
        refine ((h2 X hX e he j j.2).2.1 _ ?_ v).2
        rw [Data.pos, add_sub_cancel_left]
        linarith [hX.1 j, D.r_pos a]
    exact ⟨n, _, q, κ, hq⟩
  have : NeZero d := ⟨hF.dim.ne'⟩
  refine ⟨hs, hs.not_isGaussian ?_⟩
  obtain ⟨ρ, -, -, h4⟩ := Cut.IsPair.hasAnalyticDensity hw hb k3 hp' k2
  rw [h4]; exact withDensity_absolutelyContinuous _ _

end SGF.Arr
