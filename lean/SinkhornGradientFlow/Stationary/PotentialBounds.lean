module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.Stationary.LineWeight
public import SinkhornGradientFlow.Stationary.HeatBounds

/-! Lemma A.1 of the manuscript (`sc:pot`, lines 10929–11020). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace unitInterval
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Lemma A.1**: bounds on the potential of the cross plan and on its heat evolution -/
theorem potential_bounds {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ C : ℝ, ∀ f g : ℝ → ℝ, IsDualPair unitCoeff s p f g →
      (∀ τ ∈ Icc (0 : ℝ) 1, (∀ x, 0 < heatU U s f τ x) ∧ ContDiff ℝ 2 (heatU U s f τ)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 1, ContDiff ℝ 1 (heatV U s f τ)) ∧
      ContinuousOn (Function.uncurry (heatV U s f)) (Icc 0 1 ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, |heatB U s f τ x| ≤ C * (1 + |x|) ∧
        -(C * (1 + x ^ 2)) ≤ heatV U s f τ x ∧ (0 < τ → -(1 / τ) ≤ heatV U s f τ x) ∧ heatV U s f τ x ≤ C) ∧
      ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ L ≥ (1 : ℝ),
        ∫ x in (-L)..L, |deriv (heatV U s f τ) x| ≤ C * L * τ ^ (-(3 / 4) : ℝ) := by
  obtain ⟨m, C₀, hm, hC₀, hW⟩ := h.exists_isHeatWeight
  obtain ⟨K₁, h₁, H₁⟩ := IsHeatWeight.exists_weightB_le hm hC₀
  obtain ⟨K₂, h₂, H₂⟩ := IsHeatWeight.exists_le_weightV hm hC₀
  obtain ⟨K₃, h₃, H₃⟩ := IsHeatWeight.exists_integral_abs_deriv_le hm hC₀
  have h₄ : 0 ≤ 1 / m := by positivity
  refine ⟨K₁ + K₂ + K₃ + 1 / m, fun f g hd => ?_⟩
  have w := hW f g hd
  have e {τ : ℝ} (hτ : 0 ≤ τ) := heatU_eq hd h.potential w hτ
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, ?_, fun τ hτ x => ⟨?_, ?_, fun h0 => ?_, ?_⟩, fun τ hτ L hL => ?_⟩
  · rw [(e hτ.1).1]
    exact ⟨w.u_pos hτ.2, w.contDiff_u hτ⟩
  · rw [(e hτ.1.le).2.2]
    exact w.contDiff_weightV hτ
  · refine w.continuousOn_weightV.congr fun z hz => ?_
    exact congrFun (e hz.1.1).2.2 z.2
  · rw [(e hτ.1).2.1]
    refine (H₁ _ w τ hτ x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  · rw [(e hτ.1).2.2]
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (by positivity))) (H₂ _ w τ hτ x)
    linarith
  · rw [(e hτ.1).2.2]
    exact w.neg_inv_le_weightV ⟨h0, hτ.2⟩ x
  · rw [(e hτ.1).2.2]
    refine (w.weightV_le hτ x).trans ?_
    linarith
  · rw [(e hτ.1.le).2.2]
    refine (H₃ _ w τ hτ L hL).trans ?_
    have := hτ.1
    gcongr
    linarith

end SGF
