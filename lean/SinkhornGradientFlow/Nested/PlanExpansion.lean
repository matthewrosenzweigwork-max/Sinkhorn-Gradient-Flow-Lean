module
public import SinkhornGradientFlow.Nested.PlanGain
import SinkhornGradientFlow.Nested.PlanGainUpper
import SinkhornGradientFlow.Nested.TrialPlan
import SinkhornGradientFlow.Nested.LiftedPlan
import SinkhornGradientFlow.Nested.DisplacedPlan
import SinkhornGradientFlow.Linear.ZeroMeansDense

/-! # The second-order expansion of the gain, (planexpand)

Manuscript, l. 5279–5380. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory Asymptotics SGF.Lin
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **N126 (planexpand)**, l. 5306, with the statements of l. 5279–5303, 5323–5331 and 5374–5380. The function `w` is `𝖯D` -/
theorem plan_expansion (ε : Coeff) {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {H J : V → V}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    ∃ (δ₀ : ℝ) (π' : ℝ → Measure (V × V)) (w : V × V → ℝ), 0 < δ₀ ∧
      -- `w = 𝖯D`
      (MemLp (planSlope ε H J) 2 (optimalPlan ε p p) ∧ MemLp w 2 (optimalPlan ε p p) ∧ HasZeroMeans (optimalPlan ε p p) w ∧
        ∀ r, MemLp r 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) r →
          ∫ z, (planSlope ε H J z - w z) * r z ∂optimalPlan ε p p = 0) ∧
      -- `π_δ` is the optimal plan of the displaced marginals, lifted to the labels, and it maximizes `𝒥_δ`
      (∀ δ : ℝ, |δ| < δ₀ → ∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) → ν.meas = p.meas.map (fun y => y + δ • J y) →
        (π' δ).map (fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν ∧
        payoff ε q ν - payoff ε p p = ε.1 * planGain ε p H J δ (π' δ)) ∧
      (∀ δ : ℝ, |δ| < δ₀ → IsCoupling (π' δ) p.meas p.meas ∧ klDiv (π' δ) (optimalPlan ε p p) ≠ ⊤ ∧
        ∀ ϖ, IsCoupling ϖ p.meas p.meas → klDiv ϖ (optimalPlan ε p p) ≠ ⊤ → klDiv ϖ (π' δ) ≠ ⊤ ∧ planGain ε p H J δ (π' δ) - planGain ε p H J δ ϖ = (klDiv ϖ (π' δ)).toReal) ∧
      -- (planexpand)
      (fun δ : ℝ => planGain ε p H J δ (π' δ) - planGain ε p H J δ (optimalPlan ε p p) - 2⁻¹ * δ ^ 2 * ∫ z, w z ^ 2 ∂optimalPlan ε p p)
        =o[𝓝 0] (fun δ => δ ^ 2) ∧
      -- the trial plans `(1 + δr)π`
      ∀ (r : V × V → ℝ) (R : ℝ), Measurable r → (∀ z, |r z| ≤ R) → HasZeroMeans (optimalPlan ε p p) r →
        (∀ δ : ℝ, |δ| * R < 1 → IsCoupling ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) p.meas p.meas) ∧
        (fun δ : ℝ => planGain ε p H J δ ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) -
          planGain ε p H J δ (optimalPlan ε p p) -
          2⁻¹ * δ ^ 2 * (∫ z, w z ^ 2 ∂optimalPlan ε p p - ∫ z, (r z - w z) ^ 2 ∂optimalPlan ε p p)) =o[𝓝 0] (fun δ => δ ^ 2) ∧
        (fun δ : ℝ => (klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) (π' δ)).toReal -
          2⁻¹ * δ ^ 2 * ∫ z, (w z - r z) ^ 2 ∂optimalPlan ε p p) =o[𝓝 0] (fun δ => δ ^ 2) := by
  have hG := hasGaussianMoment_of_mem hm hp
  have hπ := isCoupling_optimalPlan ε p p
  obtain ⟨cD, cE, K, K0, hD, hE⟩ := planSlope_bound ε hH hHc hJ hJc
  have hD2 : MemLp (planSlope ε H J) 2 (optimalPlan ε p p) := memLp_of_growth hG hπ cD.measurable (K := K) (B := 0) fun z => by linarith [hD z]
  -- the projection
  obtain ⟨a₀, b₀, -, -, ha₀, hb₀, hw, h0⟩ := exists_projection hm hmL hp hD2
  obtain ⟨w, ew⟩ : ∃ w : V × V → ℝ, w = fun y => planSlope ε H J y - a₀ y.1 - b₀ y.2 := ⟨_, rfl⟩
  rw [← ew] at hw h0
  have ho : ∀ r, MemLp r 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) r → ∫ z, (planSlope ε H J z - w z) * r z ∂optimalPlan ε p p = 0 := fun r hr hz => by
    rw [← HasZeroMeans.orthogonal_sum hz hr ha₀ hb₀]
    exact integral_congr_ae (ae_of_all _ fun z => by rw [ew]; ring)
  -- the lifted plans
  obtain ⟨δ₁, h1, D₁⟩ := measurableEmbedding_displacement hH hHc
  obtain ⟨δ₂, h2, D₂⟩ := measurableEmbedding_displacement hJ hJc
  have hex : ∀ δ : ℝ, ∃ ϖ₀ : Measure (V × V), |δ| < min δ₁ δ₂ →
      (∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) → ν.meas = p.meas.map (fun y => y + δ • J y) →
        ϖ₀.map (fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν ∧
        payoff ε q ν - payoff ε p p = ε.1 * planGain ε p H J δ ϖ₀) ∧
      IsCoupling ϖ₀ p.meas p.meas ∧ klDiv ϖ₀ (optimalPlan ε p p) ≠ ⊤ ∧
      ∀ ϖ, IsCoupling ϖ p.meas p.meas → klDiv ϖ (optimalPlan ε p p) ≠ ⊤ →
        klDiv ϖ ϖ₀ ≠ ⊤ ∧ planGain ε p H J δ ϖ₀ - planGain ε p H J δ ϖ = (klDiv ϖ ϖ₀).toReal := fun δ => by
    by_cases hδ : |δ| < min δ₁ δ₂
    · obtain ⟨ϖ₀, h⟩ := exists_lifted (ε := ε) hG hH hHc hJ hJc (D₁ δ (hδ.trans_le (min_le_left _ _))) (D₂ δ (hδ.trans_le (min_le_right _ _)))
      exact ⟨ϖ₀, fun _ => h⟩
    · exact ⟨0, fun h => (hδ h).elim⟩
  choose π' hπ' using hex
  have near : ∀ᶠ δ : ℝ in 𝓝 0, |δ| < min δ₁ δ₂ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min h1 h2)] with δ hδ
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hδ
  have nearR (R : ℝ) : ∀ᶠ δ : ℝ in 𝓝 0, |δ| * R < 1 := by
    have : Tendsto (fun δ : ℝ => |δ| * R) (𝓝 0) (𝓝 (|0| * R)) := Continuous.tendsto (by fun_prop) _
    rw [abs_zero, zero_mul] at this
    exact this.eventually_lt_const one_pos
  have trial {r : V × V → ℝ} {R : ℝ} (mr : Measurable r) (hR : ∀ z, |r z| ≤ R) (hr : HasZeroMeans (optimalPlan ε p p) r) :=
    trial_expansion (ε := ε) hG hH hHc hJ hJc mr hR hr hw (ho r (MemLp.of_bound mr.aestronglyMeasurable R (ae_of_all _ hR)) hr)
  have main : (fun δ : ℝ => planGain ε p H J δ (π' δ) - planGain ε p H J δ (optimalPlan ε p p) - 2⁻¹ * δ ^ 2 * ∫ z, w z ^ 2 ∂optimalPlan ε p p)
      =o[𝓝 0] (fun δ => δ ^ 2) := by
    refine isLittleO_iff.2 fun c hc => ?_
    -- the upper bound
    obtain ⟨up1, up2⟩ := plan_expansion_upper ε hm hmL hp hH hHc hJ hJc
    obtain ⟨a, b, ma, mb, ba, bb, hv⟩ := (up2 w hw h0 ho).2 c hc
    obtain ⟨u1, u2⟩ := up1 a b ma mb ba bb
    -- the lower bound
    have cs := continuous_selfPot ε p
    obtain ⟨r, mr, ⟨R, hR⟩, hr, hrw⟩ := (zeroMeans_dense ε hm hmL hp (l := fun z => Real.exp ((⟪z.1, z.2⟫ - selfPot ε p z.1 - selfPot ε p z.2) / ε.1)) (by fun_prop)
      (fun z => Real.exp_pos _) (isDualPair_selfPot ε p).optimalPlan_eq).2.2 w hw h0 c hc
    have e : ∫ z, (r z - w z) ^ 2 ∂optimalPlan ε p p = ∫ z, (w z - r z) ^ 2 ∂optimalPlan ε p p := integral_congr_ae (ae_of_all _ fun z => by ring)
    filter_upwards [near, nearR R, isLittleO_iff.1 u2 (half_pos hc), isLittleO_iff.1 (trial mr hR hr) (half_pos hc)] with δ d1 d2 d3 d4
    obtain ⟨-, k1, k2, k3⟩ := hπ' δ d1
    have g1 := (u1 δ (π' δ) k1 k2).2
    have g2 := (k3 _ (isCoupling_trial mr hR hr d2) (klDiv_trial mr hR hr d2).1).2
    have g3 := ENNReal.toReal_nonneg (a := klDiv ((optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (1 + δ * r z)) (π' δ))
    rw [← g2] at g3
    have s0 : ‖δ ^ 2‖ = δ ^ 2 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)]
    rw [s0, Real.norm_eq_abs, abs_le] at d3 d4
    rw [s0, Real.norm_eq_abs, abs_le]
    rw [e] at d4
    have p1 := mul_le_mul_of_nonneg_left hv.le (sq_nonneg δ)
    have p2 := mul_le_mul_of_nonneg_left hrw.le (sq_nonneg δ)
    constructor
    · linarith [d4.1]
    · linarith [d3.2]
  refine ⟨min δ₁ δ₂, π', w, lt_min h1 h2, ⟨hD2, hw, h0, ho⟩, fun δ hδ => (hπ' δ hδ).1, fun δ hδ => (hπ' δ hδ).2, main, fun r R mr hR hr => ⟨fun δ hδ => isCoupling_trial mr hR hr hδ, trial mr hR hr, ?_⟩⟩
  have e : ∫ z, (r z - w z) ^ 2 ∂optimalPlan ε p p = ∫ z, (w z - r z) ^ 2 ∂optimalPlan ε p p := integral_congr_ae (ae_of_all _ fun z => by ring)
  refine (main.sub (trial mr hR hr)).congr' ?_ EventuallyEq.rfl
  filter_upwards [near, nearR R] with δ d1 d2
  rw [← ((hπ' δ d1).2.2.2 _ (isCoupling_trial mr hR hr d2) (klDiv_trial mr hR hr d2).1).2, e]
  ring

end SGF
