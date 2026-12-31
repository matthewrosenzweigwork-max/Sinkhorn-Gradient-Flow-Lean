module
public import SinkhornGradientFlow.Background.SiteSum

/-! # The array as the scale tends to zero

Support for Proposition 5.5 (manuscript, Section 5.4, from line 6290). For a family of arrays with scales `a → 0`, nodes
close to those of a cubature and small motions, the band-limited factors tend to `u` and `H u` with all derivatives, and
the heat integral of the retained sites is exponentially close to the band-limited part well inside the ball. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF

/-- half the number of lattice cells per direction at scale `a` -/
def cellSize (Cn B₀ a : ℝ) : ℕ := ⌈Cn * (B₀ / a / a + 1)⌉₊

/-- the period of the array -/
def period (Cn B₀ a : ℝ) : ℝ := 2 * (cellSize Cn B₀ a : ℝ) * a

section scale
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {Cn B₀ : ℝ} (hCn : 1 ≤ Cn) (hB : 0 < B₀)
include hCn hB

theorem le_cellSize {a : ℝ} : Cn * (B₀ / a / a + 1) ≤ cellSize Cn B₀ a := Nat.le_ceil _

theorem cellSize_pos {a : ℝ} (ha : 0 < a) : 0 < cellSize Cn B₀ a := Nat.ceil_pos.2 (by positivity)

theorem le_period {a : ℝ} (ha : 0 < a) : B₀ / a ≤ period Cn B₀ a := by
  have h := le_cellSize hCn hB (a := a)
  have h1 : 0 < B₀ / a / a := by positivity
  have h2 : B₀ / a / a ≤ cellSize Cn B₀ a := by nlinarith
  have h3 : B₀ / a = B₀ / a / a * a := by field_simp
  rw [h3, period]
  have h4 : (0 : ℝ) ≤ cellSize Cn B₀ a := Nat.cast_nonneg _
  gcongr; linarith

include ha
theorem eventually_one_le_period : ∀ᶠ i in L, 1 ≤ period Cn B₀ (a i) := by
  filter_upwards [eventually_pos ha, eventually_lt ha hB] with i h1 h2
  exact ((one_le_div h1).2 h2.le).trans (le_period hCn hB h1)

theorem eventually_one_le_period_mul {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ i in L, 1 ≤ period Cn B₀ (a i) * (ϑ / a i) := by
  filter_upwards [eventually_pos ha, eventually_lt ha hϑ, eventually_one_le_period ha hCn hB] with i h1 h2 h3
  exact one_le_mul_of_one_le_of_one_le h3 ((one_le_div h1).2 h2.le)

theorem rate_period : Rate L a 0 fun i => period Cn B₀ (a i) := by
  have h1 := (((((rate_inv ha).pow_zero_rate ha 2).const_mul ha B₀).add (rate_const ha 1) ha).const_mul ha Cn).add
    (rate_const ha 1) ha
  refine (h1.const_mul ha 2).of_le ?_
  filter_upwards [eventually_pos ha, eventually_lt ha one_pos] with i h2 h3
  have h4 : 0 ≤ Cn * (B₀ / a i / a i + 1) := by positivity
  have h5 := (Nat.ceil_lt_add_one h4).le
  have h6 : B₀ * (a i)⁻¹ ^ 2 = B₀ / a i / a i := by field_simp
  rw [h6, period, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h7 : (cellSize Cn B₀ (a i) : ℝ) ≤ Cn * (B₀ / a i / a i + 1) + 1 := h5
  calc _ ≤ 2 * (Cn * (B₀ / a i / a i + 1) + 1) * 1 := by gcongr
    _ = _ := by ring
end scale

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

section smooth
variable {I : Type} [Fintype I] {ν : Measure V} [IsFiniteMeasure ν] {K T : ℝ} {q : I → ℝ} {z : I → V} {θ : V → ℂ}

theorem analyticOnNhd_band (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (hTρ : 1 ≤ T * ρ) :
    AnalyticOnNhd ℝ (bandU 𝓛 ν T q z θ (level 𝓛 T ρ)) univ ∧
      AnalyticOnNhd ℝ (bandH 𝓛 ν T q z θ (level 𝓛 T ρ)) univ := by
  have h := integrable_band (z := z) 𝓛 hν hθ hθ1 hq hq1 hT hρ hTρ (subset_refl (level 𝓛 T ρ))
  have hC := measurable_bandCut (level 𝓛 T ρ) (measurable_arrayAmp 𝓛 T q z hθ)
  exact ⟨analyticOnNhd_rwave (measurable_arrayFreq 𝓛 T).aestronglyMeasurable hC.aestronglyMeasurable h.1,
    analyticOnNhd_rwave (measurable_arrayFreq 𝓛 T).aestronglyMeasurable
      (measurable_mul_gauss 𝓛 hC T).aestronglyMeasurable h.2⟩
end smooth

variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}
  {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {Cn B₀ : ℝ} (hCn : 1 ≤ Cn) (hB : 0 < B₀)
  {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hK : 0 ≤ K) {θ : V → ℂ}
  (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {u : V → ℝ}
  (hu : ∀ w, (u w : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) {M : ℝ} {w : Fin N → V} {om : Fin N → ℝ}
  (hcub : IsCubature 𝓛 M w om) {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V} {μ₀ : ι → ℝ} {β : ℝ} (hβ : 0 < β)
  (hμ₀ : Rate L a β μ₀) (hw' : ∀ᶠ i in L, ∀ k, ‖w' i k - w k‖ ≤ μ₀ i) (hX : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ μ₀ i)

/-- the band-limited factor of the array, before the Gaussian convolution -/
def famU (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandU 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))

/-- the band-limited factor of the array, after the Gaussian convolution -/
def famH (ν : Measure V) (θ : V → ℂ) (Cn B₀ : ℝ) (om : Fin N → ℝ) (ϑ a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) :
    V → ℝ :=
  bandH 𝓛 ν (period Cn B₀ a) (nodeShare (κ := κ) (cellSize Cn B₀ a) om) (nodePos b (cellSize Cn B₀ a) a w' X) θ
    (level 𝓛 (period Cn B₀ a) (ϑ / a))

/-- the heat integral of the retained sites with radius `B₀ / a` -/
def famρ (Cn B₀ : ℝ) (om : Fin N → ℝ) (u : V → ℝ) (a : ℝ) (w' : Fin N → V) (X : Fin N × 𝓛 → V) : V → ℝ :=
  siteSum (retained b (cellSize Cn B₀ a) a (B₀ / a) w') (fun i => siteMass 𝓛 a (om i)) (nodeSite a w' X) u

include ha hCn hB hν hθ hθ1 hcub in
theorem analytic_fam {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ i in L,
    AnalyticOnNhd ℝ (famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) univ ∧
      AnalyticOnNhd ℝ (famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i)) univ := by
  filter_upwards [eventually_pos ha, eventually_one_le_period ha hCn hB, eventually_one_le_period_mul ha hCn hB hϑ]
    with i h1 h2 h3
  exact analyticOnNhd_band hν hθ hθ1 (nodeShare_nonneg hcub.pos)
    (sum_nodeShare (cellSize_pos hCn hB h1) hcub.sum_one) (by linarith) (by positivity) h3

include ha hCn hB hν hθ hθ1 hu hcub hβ hμ₀ hw' hX in
/-- the band-limited factors tend to `u` and `H u` with all derivatives -/
theorem smallJets_fam {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑM : ϑ ^ 2 < M) :
    SmallJets L (fun i y => famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - u y) ∧
      SmallJets L (fun i y => famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - heat 1 u y) := by
  obtain ⟨B, hB', h⟩ := exists_band_sub_le 𝓛 hν hθ hθ1 hu
  set τ : ι → ℝ := fun i => ϑ / a i * ((a i + 1) * |μ₀ i|) with hτ
  have hbound : ∀ᶠ i in L, ∀ (n : ℕ) (y : V),
      ‖iteratedFDeriv ℝ n (fun y => famU b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - u y) y‖ ≤ n ! * (B *
        (period Cn B₀ (a i) * (ϑ / a i)) ^ Module.finrank ℝ V * (Real.exp (ϑ / a i + K) * τ i)) ∧
      ‖iteratedFDeriv ℝ n (fun y => famH b ν θ Cn B₀ om ϑ (a i) (w' i) (X i) y - heat 1 u y) y‖ ≤ n ! * (B *
        (period Cn B₀ (a i) * (ϑ / a i)) ^ Module.finrank ℝ V * (Real.exp (ϑ / a i + K) * τ i)) := by
    filter_upwards [eventually_pos ha, eventually_one_le_period ha hCn hB, eventually_one_le_period_mul ha hCn hB hϑ,
      hw', hX] with i h1 h2 h3 h4 h5
    have hn := cellSize_pos hCn hB h1
    refine h _ _ _ (nodeShare_nonneg hcub.pos) (sum_nodeShare hn hcub.sum_one) _ (by linarith) _ (by positivity) h3
      (τ i) (by positivity) fun m hm hm0 => ?_
    have hm' : ‖freqOf (period Cn B₀ (a i)) (m : V)‖ ≤ ϑ / a i := hm
    have hz := coef_nodePos_eq_zero b hcub hn h1 m.2 (fun h => hm0 (Subtype.ext h)) (by
      refine lt_of_le_of_lt ?_ hϑM
      rw [norm_smul, Real.norm_of_nonneg h1.le]
      have h6 : a i * ‖freqOf (period Cn B₀ (a i)) (m : V)‖ ≤ ϑ := by
        rw [← le_div_iff₀' h1]; exact hm'
      exact pow_le_pow_left₀ (by positivity) h6 2)
    have h7 := norm_coef_sub_le (nodeShare_nonneg (κ := κ) (n := cellSize Cn B₀ (a i)) hcub.pos)
      (sum_nodeShare hn hcub.sum_one) (z := nodePos b (cellSize Cn B₀ (a i)) (a i) (w' i) (X i))
      (z' := nodePos b (cellSize Cn B₀ (a i)) (a i) w 0) (r := (a i + 1) * |μ₀ i|) (fun p => by
        have h8 : nodePos b (cellSize Cn B₀ (a i)) (a i) (w' i) (X i) p -
            nodePos b (cellSize Cn B₀ (a i)) (a i) w 0 p = a i • (w' i p.1 - w p.1) +
              X i (p.1, cellPt b _ p.2) := by
          rw [nodePos, nodePos, Pi.zero_apply]; module
        rw [h8]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg h1.le, add_mul, one_mul]
        have h9 := (h4 p.1).trans (le_abs_self _)
        have h10 := (h5 (p.1, cellPt b _ p.2)).trans (le_abs_self _)
        gcongr) (freqOf (period Cn B₀ (a i)) (m : V))
    rw [show period Cn B₀ (a i) = 2 * (cellSize Cn B₀ (a i) : ℝ) * a i from rfl, hz, sub_zero] at h7
    refine h7.trans ?_
    exact mul_le_mul_of_nonneg_right hm' (by positivity)
  have hrate : ∀ n : ℕ, Rate L a β fun i => n ! * (B * (period Cn B₀ (a i) * (ϑ / a i)) ^ Module.finrank ℝ V *
      (Real.exp (ϑ / a i + K) * τ i)) := by
    intro n
    have r1 : Rate L a 0 fun i => period Cn B₀ (a i) * (ϑ / a i) := by
      simpa [div_eq_mul_inv] using (rate_period ha hCn hB).mul ((rate_inv ha).const_mul ha ϑ)
    have r2 : Rate L a 0 fun i => Real.exp (ϑ / a i + K) := by
      refine ((rate_exp_inv ha ϑ).const_mul ha (Real.exp K)).of_le (.of_forall fun i => le_of_eq ?_)
      rw [Real.exp_add, mul_comm, div_eq_mul_inv]
    have r3 : Rate L a β τ := by
      have h1 : Rate L a β fun i => |μ₀ i| := hμ₀.of_le (.of_forall fun i => by rw [abs_abs])
      have h2 : Rate L a 0 fun i => a i + 1 := by
        refine (rate_const ha 2).of_le ?_
        filter_upwards [eventually_pos ha, eventually_lt ha one_pos] with i h3 h4
        rw [abs_of_pos (by linarith), abs_two]; linarith
      have h3 := ((rate_inv ha).const_mul ha ϑ).mul (h2.mul h1)
      simpa [div_eq_mul_inv, hτ] using h3
    have h4 := (((r1.pow_zero_rate ha (Module.finrank ℝ V)).const_mul ha B).mul (r2.mul r3)).const_mul ha (n !)
    simpa using h4
  constructor <;> refine .of_forall fun n δ hδ => ?_
  · filter_upwards [hbound, (hrate n).eventually_small ha hβ hδ] with i h1 h2 y
    exact ((h1 n y).1.trans (le_abs_self _)).trans h2
  · filter_upwards [hbound, (hrate n).eventually_small ha hβ hδ] with i h1 h2 y
    exact ((h1 n y).2.trans (le_abs_self _)).trans h2
end SGF
