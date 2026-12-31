module
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Generic.StrictPush
import SinkhornGradientFlow.Strict.StrictTransfer
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Strict.AnalyticApprox
import SinkhornGradientFlow.Nested.StrictCenters

/-! # One pair of a target and a strict finite equilibrium

L. 7651–7666: Theorem 5.2 with `h_* = 1/Λ_*` gives a ball of targets and a ball of initial laws on which convergence fails, with one test,
one set of constants and one interval of coefficients. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ps s : PTwo V} {m L : ℝ}

theorem exists_fail_ball [Nontrivial V] (ε : Coeff) (hm : 0 < m) (hmL : m < L) (hps : ps ∈ targetClass ⊤ m L) (hS : HasStrictEquilibrium ε ps s)
    {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ (r₁ r₂ : ℝ) (φ : V → ℝ) (hs' C : ℝ) (J : Set Coeff), 0 < r₁ ∧ r₁ ≤ ρ ∧ 0 < r₂ ∧ r₂ ≤ ρ ∧ IsGoodBall (Metric.ball s r₂) ∧ IsCutoff φ ∧
      0 < hs' ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
      ∀ p ∈ Metric.ball ps r₁ ∩ targetClass ⊤ m L, FailsOnBall J (dist s ps + 2 * ρ) (1 - η) (Metric.ball s r₂) φ hs' C p := by
  obtain ⟨n, z, a, κ, rfl, hs⟩ := hS.exists_discrete
  have hΛ := one_le_forceBound ε ps hs.weight_pos z
  have hz : ps.meas (range z) = 0 := by
    refine le_antisymm ((meas_le_volume_of_mem hm (hm.trans hmL) hps _).trans ?_) bot_le
    rw [(finite_range z).measure_zero, mul_zero]
  have hΛ0 : 0 < forceBound ε ps a z := one_pos.trans_le hΛ
  obtain ⟨𝒰, G, δ, φ, c, C, hU, hpU, -, -, hδ, -, hφ, -, hC, -, hemp, hflow, ⟨r, hr, hrG⟩, -⟩ :=
    strict_transfer ε hs hz (hs' := (forceBound ε ps a z)⁻¹) (by positivity) (by rw [div_eq_mul_inv]; linarith [inv_pos.2 hΛ0]) hps
      (exists_uniform_gaussianMoment hm ps L) hη hη2
  obtain ⟨r', hr', hrU⟩ := Metric.isOpen_iff.1 hU ps hpU
  have hr2 : 0 < min r ρ := lt_min hr hρ
  obtain ⟨q₁, hq₁, hq₁a⟩ := exists_analytic_near_discrete a z hr2
  refine ⟨min r' ρ, min r ρ, φ, (forceBound ε ps a z)⁻¹, C, {ε' : Coeff | |ε'.1 - ε.1| < δ}, lt_min hr' hρ, min_le_right _ _, hr2, min_le_right _ _,
    ⟨⟨_, _, hr2, rfl⟩, q₁, hq₁, hq₁a⟩, hφ, by positivity, hC, ?_, by simpa using hδ, ?_⟩
  · exact isOpen_lt (by fun_prop) continuous_const
  · rintro p ⟨hp1, hp2⟩ q₀ hq₀
    have hG := hrG q₀ (Metric.ball_subset_ball (min_le_left _ _) hq₀)
    have hpU' : p ∈ 𝒰 ∩ targetClass ⊤ m L := ⟨hrU (Metric.ball_subset_ball (min_le_left _ _) hp1), hp2⟩
    refine ⟨?_, fun ε' hε' q hq h0 t ht => (hflow q₀ hG p hpU' m L hm hmL hp2 ε' hε' q hq h0 t ht).1, fun Ω _ P _ ξ ζ hsa N₀ hN₀ => ?_⟩
    · have h1 : dist q₀ (discrete a z) < ρ := (Metric.mem_ball.1 hq₀).trans_le (min_le_right _ _)
      have h2 : dist p ps < ρ := (Metric.mem_ball.1 hp1).trans_le (min_le_right _ _)
      have h3 := dist_triangle4 q₀ (discrete a z) ps p
      rw [dist_comm ps p] at h3
      linarith
    · refine (measure_mono fun w hw => ?_).trans (hemp q₀ hG p hpU' Ω P ξ ζ hsa N₀ hN₀)
      refine fun hgood => hw fun N M _ _ hN hM ε' hε' h hh k => ?_
      obtain ⟨S, grp, -, h1⟩ := hgood N hN
      exact (h1 M hM ε' hε' h hh k).1

end SGF
