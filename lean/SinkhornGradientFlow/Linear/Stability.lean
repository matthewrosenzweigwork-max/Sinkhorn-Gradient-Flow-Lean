module
public import SinkhornGradientFlow.Flow.TrackingCompact
public import SinkhornGradientFlow.Strict.Transfer

/-! # Theorem 2.5, first assertion: Lyapunov stability of the target (l. 5098–5119) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m : ℝ}

theorem exists_stability (hm : 0 < m) (hp : IsStronglyLogConcave m p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ q, IsFlow (fun _ => ε) p q → dist (q 0) p < r → ∀ t ≥ 0, dist (q t) p ≤ δ := by
  obtain ⟨K, hK, hKρ⟩ := exists_isCompact_iterate hm hp ε p
  obtain ⟨η₁, hη₁, hco⟩ := exists_dist_le_of_sinkhornDiv_le ε hK p hδ
  obtain ⟨η₂, hη₂, hit⟩ := hKρ (η₁ / 2) (half_pos hη₁)
  set c := √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨min (min η₁ η₂) (min 1 (η₁ / (3 * c + 1))), by positivity, fun q hq h0 t ht => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at h0
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h0
  -- the divergence at time `t`
  have hS : sinkhornDiv ε (q t) p ≤ η₁ := by
    refine (hq.antitoneOn_sinkhornDiv (mem_Ici.2 le_rfl) ht ht).trans ?_
    have h5 := (abs_le.1 (abs_sinkhornDiv_sub_le ε (q 0) p p)).2
    rw [sinkhornDiv_self, sub_zero, ← hc] at h5
    refine h5.trans ?_
    have h6 : √(∫ y, ‖y‖ ^ 2 ∂(q 0).meas) ≤ c + dist (q 0) p := sqrt_integral_sq_le_add_dist _ _
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith [dist_nonneg (x := q 0) (y := p)]
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht
  · obtain ⟨s, hs, hd⟩ := hit (q 0) p h2.le (by rw [dist_self]; exact hη₂.le) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) 0
    exact hco s hs _ (hd.trans (by linarith)) hS
  -- the flow is close to the compact set
  have h7 : ∀ᶠ j : ℕ in atTop, t / ((j : ℝ) + 1) ≤ 1 := by
    have h0 : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
    exact h0.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨j, hj1, hj2⟩ := (h7.and ((hq.tendsto_iterate hm hp ht).eventually (Metric.ball_mem_nhds _ (half_pos hη₁)))).exists
  obtain ⟨s, hs, hd⟩ := hit (q 0) p h2.le (by rw [dist_self]; exact hη₂.le) (fun _ => t / (j + 1)) (fun _ => ⟨by positivity, hj1⟩) (j + 1)
  refine hco s hs _ ?_ hS
  have h8 : dist (q t) (iterate ε p (fun _ => t / (j + 1)) (q 0) (j + 1)) < η₁ / 2 := by rw [dist_comm]; exact hj2
  linarith [dist_triangle (q t) (iterate ε p (fun _ => t / (j + 1)) (q 0) (j + 1)) s]

end SGF
