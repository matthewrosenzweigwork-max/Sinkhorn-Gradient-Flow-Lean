module
public import SinkhornGradientFlow.Flow.StartDefs
import SinkhornGradientFlow.Flow.CurveTube
import SinkhornGradientFlow.Flow.TubeMass
import SinkhornGradientFlow.Flow.NearTarget
import SinkhornGradientFlow.Flow.RawGap
import SinkhornGradientFlow.Independent.Dilation

/-! # A single test for all the iterates, from Proposition 7.1

Manuscript, l. 8693–8714. Proposition 7.1 enters through its statement, which is a hypothesis here. It is
proved, and the result without this hypothesis is in Flow/StartFailureProved. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.StartText

/-- **l. 8693–8714** from the statement of Proposition 7.1: a single test for all the iterates; `r`, the target and the test are fixed
before `σ` tends to zero -/
theorem single_test_of (H71 : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (C : ℕ) (I : Finset (Fin d)),
    0 < m₀ ∧ 2 ≤ I.card ∧ ∀ r : ℝ, 0 < r → r < 1 →
    ∃ (ε : Coeff) (p : PTwo (E d)) (Γ : Fin C → ℝ → E d),
      p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ i, ContinuousOn (Γ i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∉ I, Γ i s j = 0) ∧
      ∑ i, eVariationOn (Γ i) (Icc 0 1) ≤ C ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ h₀ δ₀ a₀ C₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < δ₀ ∧ 0 < a₀ ∧ a₀ < m₀ / 8 ∧
        ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ ∧
        ∀ (g : PTwo (E d)), g.meas = scaledGaussian d σ → ∀ (N M : ℕ) [NeZero N] [NeZero M]
          (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) g + dist (empirical y) p < δ₀ →
          ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ →
          ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
          0.98 ≤ (iterate ε (empirical y) h (empirical x) k).meas.real
            {x | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
              dist (WithLp.toLp 2 fun j => if j ∈ I then x j else 0) (Γ i s) ≤ r}) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ (m₀ : ℝ) (r : ℝ≥0) (ε : Coeff) (p : PTwo (E d)) (φ : E d → ℝ),
    0 < m₀ ∧ 0 < r ∧ r < 1 ∧ p ∈ targetClass ⊤ m₀ ((1 + δ) * m₀) ∧ HasAnalyticDensity p.meas ∧ ∫ x, x ∂p.meas = 0 ∧
      (∀ v : E d, 1 / 2 * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧ covarianceBilin p.meas v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ LipschitzWith r⁻¹ φ ∧ ∫ x, φ x ∂p.meas ≤ 0.01 ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), TestAtLeast ε p φ m₀ σ := by
  filter_upwards [H71] with d Hd δ hδ
  obtain ⟨m₀, C, I, hm, hI, H⟩ := Hd δ hδ
  have hmM : m₀ ≤ (1 + δ) * m₀ := by nlinarith
  obtain ⟨K, hK, HK⟩ := tube_mass d hm hmM C C
  set r : ℝ := min (1 / 2) (0.01 / K)
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨ε, p, Γ, h1, h2, h3, h4, h5, h6, h7⟩ := H r hr hr1
  have hC : NeZero C := by
    refine ⟨fun hC => ?_⟩
    subst hC
    obtain ⟨σ, h₀, δ₀, a₀, C₀, hh, -, hδ₀, ha, ha', hC₀, h8⟩ := h7.exists
    obtain ⟨g₁, hg₁⟩ : ∃ g : PTwo (E d), g.meas = stdGaussian (E d) := by
      have hid : MemLp (fun x : E d => x) 2 (stdGaussian (E d)) := IsGaussian.memLp_two_id
      exact ⟨lawOf (hid.toLp _), by rw [lawOf_meas, Measure.map_congr hid.coeFn_toLp, Measure.map_id']⟩
    obtain ⟨g, hg⟩ := Dil.exists_scaled σ g₁
    rw [hg₁] at hg
    have hint : Integrable (fun y => Real.exp (a₀ * ‖y‖ ^ 2)) p.meas := by
      obtain ⟨K', -, hK'⟩ := near_target_moment hm hmM p ha'
      have := hK' p h1 (by simp)
      have h9 : Integrable (fun y => Real.exp (2 * a₀ * ‖y‖ ^ 2)) p.meas :=
        (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top this)
      refine h9.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (by nlinarith [show 0 ≤ a₀ * ‖y‖ ^ 2 by positivity])
    obtain ⟨N, _, x, hx⟩ := exists_empirical_near g (show 0 < δ₀ / 4 by positivity)
    obtain ⟨M, _, y, hy, hy'⟩ := exists_empirical_target p hint hC₀ (show 0 < δ₀ / 4 by positivity)
    have h9 := h8 g hg N M x y (by linarith) hy' (fun _ => h₀) (fun _ => ⟨hh, le_rfl⟩) 0
    have h10 : {x : E d | ∃ i : Fin 0, ∃ s ∈ Icc (0 : ℝ) 1, dist (WithLp.toLp 2 fun j => if j ∈ I then x j else 0) (Γ i s) ≤ r} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨i, _⟩ => i.elim0
    rw [h10, measureReal_empty] at h9
    norm_num at h9
  have hΓ : IsCurveFamily I C Γ := ⟨h5, by simpa using h6⟩
  set r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : 0 < r' := hr
  obtain ⟨c1, c2, -, -, c3⟩ := cutoff_bounds hΓ hr'
  refine ⟨m₀, r', ε, p, cutoff I Γ r', hm, hr', hr1, h1, h2, h3, h4, c1, c2, ?_, h7.mono fun σ ⟨h₀, δ₀, a₀, C₀, k1, k2, k3, k4, k5, k6, k7⟩ => ?_⟩
  · refine (c3 p).2.trans (((HK I hI p h1 Γ hΓ r hr hr1).2).trans ?_)
    calc K * r ^ (I.card - 1) ≤ K * (0.01 / K) := by
          gcongr
          exact (pow_le_of_le_one hr.le hr1.le (by omega)).trans (min_le_right _ _)
      _ = 0.01 := by field_simp
  · exact ⟨h₀, δ₀, a₀, C₀, k1, k2, k3, k4, k5, k6, fun g hg N M _ _ x y hd hy h hh k => (k7 g hg N M x y hd hy h hh k).trans (c3 _).1⟩

end SGF.StartText
