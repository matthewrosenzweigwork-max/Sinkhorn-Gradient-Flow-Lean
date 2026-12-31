module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.Comparison.ListCompare

/-! Lemma A.2 of the manuscript (`sc:bridge`, line 11152). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace unitInterval
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Lemma A.2**: comparison of the determinants of the bridge kernel with those of the heat kernel -/
theorem determinant_comparison (C : ℝ) : ∃ C' : ℝ, ∀ D : ℝ → ℝ → ℝ, IsBridgePotential C D →
    (∀ X Y, IsListPair (bridgeKernel D) X Y →
      0 < (listKernel (bridgeKernel D) X Y).det ∧
      0 < (listKernel (fun x y => heatKernel 1 (x - y)) X Y).det) ∧
    ∀ (L : ℝ) (n : ℕ), 2 ≤ L →
      (∀ X Y X' Y', IsListPair (bridgeKernel D) X Y → IsListPair (bridgeKernel D) X' Y' →
        (∀ x ∈ X ++ Y ++ X' ++ Y', x ∈ Icc (-L) L) → X.length ≤ n → X'.length ≤ n → IsOneStep X Y X' Y' →
        |Real.log (detRatio D X' Y') - Real.log (detRatio D X Y)| ≤ C' * (L + √(n * Real.log (2 + n + L)))) ∧
      ∀ X Y, IsListPair (bridgeKernel D) X Y → (∀ x ∈ X ++ Y, x ∈ Icc (-L) L) → X.length ≤ n →
        Real.exp (-(C' * n * Real.log (2 + n + L))) ≤ detRatio D X Y := by
  set c := max C 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  obtain ⟨κ, hκ0, hκ⟩ := exists_lossConst hc1
  have hs : 0 ≤ √(c + κ + 6) := Real.sqrt_nonneg _
  set a := 585 * c + 144 * (c * √(c + κ + 6)) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨a + 2 * κ, fun D hD0 => ?_⟩
  have hD : IsBridgePotential c D := hD0.mono (le_max_left _ _)
  refine ⟨fun X Y h => ?_, fun L n hL => ⟨fun X Y X' Y' h h' hb hn hn' hst => ?_, fun X Y h hb hn => ?_⟩⟩
  · have mX := monotone_entries rfl h.2.1
    have mY := monotone_entries h.1.symm h.2.2.1
    have h1 := ratioMixed_pos hc1 hκ0 hκ hD mX mY (h.hasMixedDerivs rfl)
    have h2 := detMixed_heat_pos mX mY
    rw [det_listKernel rfl h.1.symm, det_listKernel rfl h.1.symm]
    exact ⟨(div_pos_iff_of_pos_right h2).1 h1, h2⟩
  · have hn1 : 1 ≤ n := by
      rcases hst with ⟨a, b, pX, -⟩ | ⟨l, a, a', pX, -, -⟩ | ⟨l, b, b', pY, -, -⟩
      · have := pX.length_eq; simp only [List.length_cons] at this; lia
      · have := pX.length_eq; simp only [List.length_cons] at this; lia
      · have := pY.length_eq; simp only [List.length_cons] at this; have := h.1; lia
    refine (abs_log_oneStep_le hc1 hκ0 hκ hD hL h h' hb hn hst).trans ((oneStep_const hc1 hκ0 hn1 hL).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hY : Y.length = X.length := h.1.symm
    rw [detRatio_eq D rfl hY]
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (exp_le_ratioMixed hc1 hκ0 hκ hD n hL hn (monotone_entries rfl h.2.1)
      (monotone_entries hY h.2.2.1) (h.hasMixedDerivs rfl)
      (abs_entries_le rfl fun x hx => hb x (List.mem_append_left _ hx))
      (abs_entries_le hY fun x hx => hb x (List.mem_append_right _ hx)))
    refine (lower_const hκ0 n hL).trans ?_
    have hl : 0 ≤ Real.log (2 + n + L) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have : 0 ≤ a * n * Real.log (2 + n + L) := by positivity
    calc _ ≤ a * n * Real.log (2 + n + L) + 2 * κ * n * Real.log (2 + n + L) := by linarith
      _ = _ := by ring

end SGF
