module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Ranges.Choice
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Generic.FailBall
import SinkhornGradientFlow.Generic.GaussianClass
import SinkhornGradientFlow.Generic.GaussianFamily
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Flow.Wellposed

/-! # Theorem 2.6: failure near every nondegenerate Gaussian law in an explicit range (proof l. 7374–7395) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem failure_near_gaussian : ∃ D : ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (Λ : Matrix (Fin d) (Fin d) ℝ),
    Λ.PosDef → ∀ lam, IsGreatest (spectrum ℝ Λ) lam →
    (ExplicitRange d (ε.1 * lam) ∨ (D (ε.1 * lam) ≤ d ∧ ε.1 * lam < 1 / √2)) →
    ∃ (p q₀ : ℕ → PTwo (E d)) (v : ℕ → E d → ℝ), (∀ j, ¬ IsGaussian (p j).meas) ∧
      (∀ j, HasAnalyticDensity (p j).meas ∧ HasAnalyticDensity (q₀ j).meas) ∧
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (p j).meas = (multivariateGaussian 0 Λ⁻¹).withDensity
        fun x => ENNReal.ofReal (Real.exp (v j x))) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ j in atTop, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ δ) ∧
      Tendsto (fun j => dist (q₀ j) (p j)) atTop (𝓝 0) ∧
      ∀ j, ∃ φ : E d → ℝ, IsCutoff φ ∧
        (∀ q, IsFlow (fun _ => ε) (p j) q → q 0 = q₀ j → ∀ t ≥ 0, 1 / 2 ≤ gap φ (q t) (p j)) ∧
        ∃ hs > 0, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P (q₀ j) (p j) ξ ζ →
          ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
            P {w | ¬ ∀ (h : ℕ → ℝ), (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
              1 / 2 ≤ gap φ (particleLaw ε h ξ ζ N M k w) (p j)} ≤ ENNReal.ofReal δ := by
  obtain ⟨D, hD⟩ := exists_admissible_cubature
  refine ⟨D, fun d ε Λ hΛ lam hlam hrange => ?_⟩
  have hd : NeZero d := ⟨by
    rintro rfl
    obtain ⟨h, -⟩ := hlam
    exact spectrum.mem_iff.1 h (isUnit_of_subsingleton _)⟩
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd.out⟩⟩
    infer_instance
  obtain ⟨𝓛, _, _, M, n₀, J, hcub, hM⟩ := hD d _ hrange
  obtain ⟨γ, hγ⟩ : ∃ γ : PTwo (E d), γ.meas = multivariateGaussian 0 Λ⁻¹ := by
    have hG : HasFiniteMoment 2 (multivariateGaussian (0 : E d) Λ⁻¹) := hasFiniteMoment_iff_memLp_id.2 IsGaussian.memLp_two_id
    exact ⟨.mk ⟨multivariateGaussian 0 Λ⁻¹, inferInstance⟩ hG, PTwo.meas_mk _ _⟩
  obtain ⟨m, L, hm, hmL, hγc⟩ := exists_targetClass_gaussian hΛ.inv hγ
  have hγg : HasGaussianMoment γ.meas := (isStronglyLogConcave_of_mem hγc).hasGaussianMoment hm
  obtain ⟨p, s, v, h1, h2, h3⟩ := exists_gaussian_family ε hΛ (a := ε.1 * lam)
    (fun μ hμ => mul_le_mul_of_nonneg_left (hlam.2 hμ) ε.2.le) hγ 𝓛 hcub hM
  -- the class of the targets and their convergence
  have h4 : ∀ᶠ a in 𝓝[>] (0 : ℝ), p a ∈ targetClass ⊤ (m / 2) (L + m / 2) := by
    filter_upwards [h1, h2 2 (m / 2) (by positivity)] with a g1 g2
    have := g1.2.2.2.mem_targetClass hγc g2
    rwa [sub_half] at this
  have h5 : Tendsto p (𝓝[>] 0) (𝓝 γ) := tendsto_of_logRatio hγg (h1.mono fun a h => h.2.2.2) fun δ hδ =>
    (h2 0 δ hδ).mono fun a h x => by simpa [norm_iteratedFDeriv_zero] using h x
  obtain ⟨σ₀, hσ₀⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hσ₀.eventually (h1.and h4))
  set σ : ℕ → ℝ := fun j => σ₀ (j + j₀)
  have hσ : Tendsto σ atTop (𝓝[>] 0) := hσ₀.comp (tendsto_add_atTop_nat j₀)
  have hP : ∀ j, (¬ IsGaussian (p (σ j)).meas ∧ HasAnalyticDensity (p (σ j)).meas ∧ HasStrictEquilibrium ε (p (σ j)) (s (σ j)) ∧
      HasLogRatio (p (σ j)) γ (v (σ j))) ∧ p (σ j) ∈ targetClass ⊤ (m / 2) (L + m / 2) := fun j => hj₀ (j + j₀) (by omega)
  -- the balls
  have hf : ∀ j : ℕ, ∃ q₀ : PTwo (E d), dist q₀ (s (σ j)) ≤ 1 / ((j : ℝ) + 1) ∧ HasAnalyticDensity q₀.meas ∧ ∃ (r : ℝ) (φ : E d → ℝ) (hs C : ℝ),
      IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ FailsOnBall {ε} r (1 / 2) {q₀} φ hs C (p (σ j)) := fun j => by
    obtain ⟨r₁, r₂, φ, hs, C, J, hr₁, -, hr₂, hr₂', ⟨-, q₀, hq₀, hq₀a⟩, hφ, hhs, hC, -, hεJ, H⟩ :=
      exists_fail_ball ε (by positivity : 0 < m / 2) (by linarith : m / 2 < L + m / 2) (hP j).2 (hP j).1.2.2.1 (ρ := 1 / ((j : ℝ) + 1)) (by positivity)
        (η := 1 / 4) (by norm_num) (by norm_num)
    refine ⟨q₀, (Metric.mem_ball.1 hq₀).le.trans hr₂', hq₀a, dist (s (σ j)) (p (σ j)) + 2 * (1 / ((j : ℝ) + 1)), φ, hs, C, hφ, hhs, hC, ?_⟩
    rintro q rfl
    obtain ⟨g1, g2, g3⟩ := H _ ⟨Metric.mem_ball_self hr₁, (hP j).2⟩ q hq₀
    refine ⟨g1, ?_, fun Ω _ P _ ξ ζ hsa N₀ hN₀ => (measure_mono fun w hw => ?_).trans (g3 Ω P ξ ζ hsa N₀ hN₀)⟩
    · rintro ε' rfl q' hq' h0 t ht
      exact (by norm_num : (1 : ℝ) / 2 ≤ 1 - 1 / 4).trans (g2 _ hεJ q' hq' h0 t ht)
    · refine fun hg => hw fun N M _ _ hN hM ε' hε' h hh k => ?_
      rw [mem_singleton_iff.1 hε']
      exact (by norm_num : (1 : ℝ) / 2 ≤ 1 - 1 / 4).trans (hg N M hN hM ε hεJ h hh k)
  choose q₀ hq₀ hq₀a r φ hs C hφ hhs hC hfail using hf
  refine ⟨fun j => p (σ j), q₀, fun j => v (σ j), fun j => (hP j).1.1, fun j => ⟨(hP j).1.2.1, hq₀a j⟩, fun j => ?_, fun k δ hδ => ?_, ?_, fun j => ?_⟩
  · have := (hP j).1.2.2.2
    exact ⟨this.1, hγ ▸ this.2⟩
  · have h6 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i ∈ Iic k, ∀ x, ‖iteratedFDeriv ℝ i (v a) x‖ ≤ δ :=
      (eventually_all_finite (finite_Iic k)).2 fun i _ => h2 i δ hδ
    exact hσ.eventually h6
  · have h6 : Tendsto (fun j => dist (s (σ j)) (p (σ j))) atTop (𝓝 0) := by
      have := (h3.comp hσ).dist (h5.comp hσ)
      rwa [dist_self] at this
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => (dist_triangle _ (s (σ j)) _).trans (add_le_add_left (hq₀ j) _)) ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add h6
  · obtain ⟨-, g2, g3⟩ := hfail j (q₀ j) rfl
    refine ⟨φ j, hφ j, g2 ε rfl, hs j, hhs j, fun Ω _ P _ ξ ζ hsa δ hδ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C j / δ)
    have hn0 : (0 : ℝ) < n := (div_pos (hC j) hδ).trans hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    refine ⟨n, fun N M _ _ hN hM => ((measure_mono fun w hw => ?_).trans (g3 Ω P ξ ζ hsa n hn1)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact fun hg => hw fun h hh k => hg N M hN hM ε rfl h hh k
    · rw [div_le_iff₀ hn0]
      rw [div_lt_iff₀ hδ] at hn
      linarith

end SGF
