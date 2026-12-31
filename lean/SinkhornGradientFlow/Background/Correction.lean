module
public import SinkhornGradientFlow.Background.ArrayFactors

/-! # Inverting the Gaussian convolution on a finite band

Support for Proposition 5.5 (manuscript, Section 5.4, "Inverting the Gaussian convolution", from line 6420). For a real
trigonometric polynomial `Q` with frequencies at most `β` the function `bandCorr` satisfies
`H bandCorr = Q · bandH A`. The inverse acts on a compactly supported measure of frequencies, not on a finite sum. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V)

/-- one frequency of the correction -/
def corrAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (c : ℂ) (b : V)
    (p : ZLattice.dual 𝓛 × V) : ℂ :=
  c * (bandCut A (arrayAmp 𝓛 T q z θ) p * ((gauss (arrayFreq 𝓛 T p) / gauss (arrayFreq 𝓛 T p + b) : ℝ) : ℂ))

/-- the inverse Gaussian convolution of `Q · bandH A` for `Q(y) = ∑ c_l e^{i B_l·y}` -/
def bandCorr (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) (F : Finset V)
    (c : V → ℂ) (B : V → V) (w : V) : ℝ :=
  ∑ l ∈ F, rwave (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + B l) (corrAmp 𝓛 T q z θ A (c l) (B l)) w

theorem integrable_comp_shift {f : V → ℝ} (hf : Continuous f) {b : ℝ} (hb : ∀ w, ‖f w‖ ≤ b) (y : V) :
    Integrable (fun g => f (y + √1 • g)) (stdGaussian V) :=
  (integrable_const b).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun g => hb _)

theorem heat_add {f g : V → ℝ} (hf : Continuous f) (hg : Continuous g) {b b' : ℝ} (hb : ∀ w, ‖f w‖ ≤ b)
    (hb' : ∀ w, ‖g w‖ ≤ b') (y : V) : heat 1 (fun w => f w + g w) y = heat 1 f y + heat 1 g y :=
  integral_add (integrable_comp_shift hf hb y) (integrable_comp_shift hg hb' y)

theorem heat_finsetSum {J : Type} (F : Finset J) {f : J → V → ℝ} (hf : ∀ l ∈ F, Continuous (f l)) {b : J → ℝ}
    (hb : ∀ l ∈ F, ∀ w, ‖f l w‖ ≤ b l) (y : V) : heat 1 (fun w => ∑ l ∈ F, f l w) y = ∑ l ∈ F, heat 1 (f l) y :=
  integral_finsetSum _ fun l hl => integrable_comp_shift (hf l hl) (hb l hl) y

theorem heat_const_mul (s : ℝ) (f : V → ℝ) (y : V) : heat 1 (fun w => s * f w) y = s * heat 1 f y :=
  integral_const_mul _ _

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} {T : ℝ} {q : I → ℝ}
  {z : I → V} {θ : V → ℂ}

theorem measurable_corrAmp (hθ : Measurable θ) (A : Set (ZLattice.dual 𝓛)) (c : ℂ) (b : V) :
    Measurable (corrAmp 𝓛 T q z θ A c b) := by
  have h1 := measurable_bandCut A (measurable_arrayAmp 𝓛 T q z hθ)
  have hS := measurable_arrayFreq 𝓛 T
  have h2 : Measurable fun p => gauss (arrayFreq 𝓛 T p) := continuous_gauss.measurable.comp hS
  have h3 : Measurable fun p => gauss (arrayFreq 𝓛 T p + b) := continuous_gauss.measurable.comp (hS.add_const b)
  unfold corrAmp
  fun_prop

/-- the mass of one frequency of the correction -/
theorem exists_corrAmp_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) :
    ∃ B₀ > 0, ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (c : ℂ) (b : V) (σ : ℝ), ρ + K + ‖b‖ ≤ σ →
        Integrable (fun p => Real.exp ‖arrayFreq 𝓛 T p + b‖ * ‖corrAmp 𝓛 T q z θ (level 𝓛 T ρ) c b p‖)
          (Measure.count.prod ν) ∧
        waveMass (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + b) (corrAmp 𝓛 T q z θ (level 𝓛 T ρ) c b) ≤
          B₀ * (T * ρ) ^ Module.finrank ℝ V * (Real.exp σ * (‖c‖ * Real.exp (σ ^ 2 / 2))) := by
  obtain ⟨B₀, hB₀, h⟩ := exists_waveMass_low_le 𝓛 hν
  refine ⟨B₀, hB₀, fun I _ q z hq hq1 T hT ρ hρ hTρ c b σ hσ => ?_⟩
  refine h T hT ρ hρ hTρ _ _ ((measurable_arrayFreq 𝓛 T).add_const b) (measurable_corrAmp 𝓛 hθ _ c b) _
    (by positivity) σ (fun m hm η _ => ?_) fun m hm η hη => ?_
  · rw [corrAmp, bandCut_of_notMem _ hm]; ring
  · have h1 : ‖arrayFreq 𝓛 T (m, η) + b‖ ≤ σ :=
      (norm_add_le _ _).trans ((add_le_add (norm_arrayFreq_le 𝓛 hm hη) le_rfl).trans hσ)
    refine ⟨h1, ?_⟩
    rw [corrAmp, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (div_pos (gauss_pos _) (gauss_pos _)).le]
    have h2 : gauss (arrayFreq 𝓛 T (m, η)) / gauss (arrayFreq 𝓛 T (m, η) + b) ≤ Real.exp (σ ^ 2 / 2) := by
      rw [div_le_iff₀ (gauss_pos _), gauss, gauss, ← Real.exp_add, Real.exp_le_exp]
      have : ‖arrayFreq 𝓛 T (m, η) + b‖ ^ 2 ≤ σ ^ 2 := by gcongr
      nlinarith [sq_nonneg ‖arrayFreq 𝓛 T (m, η)‖]
    have h3 := (norm_bandCut_le (level 𝓛 T ρ) (arrayAmp 𝓛 T q z θ) (m, η)).trans (norm_arrayAmp_le 𝓛 hθ1 hq hq1 _)
    have h4 := (div_pos (gauss_pos (arrayFreq 𝓛 T (m, η))) (gauss_pos (arrayFreq 𝓛 T (m, η) + b))).le
    calc _ ≤ ‖c‖ * (1 * Real.exp (σ ^ 2 / 2)) := by gcongr
      _ = _ := by rw [one_mul]

/-- the correction with all its derivatives costs `e^{σ + σ²/2}` when its frequencies are at most `σ` -/
theorem exists_bandCorr_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) :
    ∃ B₀ > 0, ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (F : Finset V) (c : V → ℂ) (B : V → V) (σ : ℝ),
        (∀ l ∈ F, ρ + K + ‖B l‖ ≤ σ) →
        AnalyticOnNhd ℝ (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) univ ∧
        ∀ (n : ℕ) (w : V), ‖iteratedFDeriv ℝ n (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) w‖ ≤
          n ! * (B₀ * (T * ρ) ^ Module.finrank ℝ V * Real.exp (σ + σ ^ 2 / 2) * ∑ l ∈ F, ‖c l‖) := by
  obtain ⟨B₀, hB₀, h⟩ := exists_corrAmp_le (K := K) 𝓛 hν hθ hθ1
  refine ⟨B₀, hB₀, fun I _ q z hq hq1 T hT ρ hρ hTρ F c B σ hσ => ?_⟩
  have h1 := fun l hl => h I q z hq hq1 T hT ρ hρ hTρ (c l) (B l) σ (hσ l hl)
  have hS := fun l => ((measurable_arrayFreq 𝓛 T).add_const (B l)).aestronglyMeasurable (μ := Measure.count.prod ν)
  have hC := fun l => (measurable_corrAmp (T := T) (q := q) (z := z) 𝓛 hθ (level 𝓛 T ρ) (c l)
    (B l)).aestronglyMeasurable (μ := Measure.count.prod ν)
  have han := fun l hl => analyticOnNhd_rwave (hS l) (hC l) (h1 l hl).1
  refine ⟨F.analyticOnNhd_fun_sum han, fun n w => ?_⟩
  unfold bandCorr
  rw [iteratedFDeriv_sum fun l hl => (han l hl).contDiff, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  refine (norm_iteratedFDeriv_rwave_le_waveMass (hS l) (hC l) (h1 l hl).1 n w).trans ?_
  gcongr
  refine (h1 l hl).2.trans_eq ?_
  rw [Real.exp_add]; ring

/-- the correction is the inverse Gaussian convolution of `Q · bandH A` -/
theorem heat_bandCorr (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (hTρ : 1 ≤ T * ρ) {F : Finset V}
    {c : V → ℂ} {B : V → V} {Q : V → ℝ} (hQ : ∀ y, (Q y : ℂ) = ∑ l ∈ F, c l * cexp (Complex.I * (⟪B l, y⟫ : ℝ)))
    (y : V) :
    heat 1 (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) y = Q y * bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y := by
  obtain ⟨B₀, hB₀, h⟩ := exists_corrAmp_le (K := K) 𝓛 hν hθ hθ1
  have h1 := fun l => h I q z hq hq1 T hT ρ hρ hTρ (c l) (B l) _ le_rfl
  have hSm := fun l => (measurable_arrayFreq 𝓛 T).add_const (B l)
  have hS := fun l => (hSm l).aestronglyMeasurable (μ := Measure.count.prod ν)
  have hC := fun l => (measurable_corrAmp (T := T) (q := q) (z := z) 𝓛 hθ (level 𝓛 T ρ) (c l)
    (B l)).aestronglyMeasurable (μ := Measure.count.prod ν)
  have hsum : heat 1 (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) y = ∑ l ∈ F, heat 1 (rwave (Measure.count.prod ν)
      (fun p => arrayFreq 𝓛 T p + B l) (corrAmp 𝓛 T q z θ (level 𝓛 T ρ) (c l) (B l))) y :=
    heat_finsetSum F (fun l _ => (contDiff_rwave (n := 0) (hS l) (hC l) (h1 l).1).continuous) (fun l _ w => by
      have := norm_iteratedFDeriv_rwave_le_waveMass (hS l) (hC l) (h1 l).1 0 w
      rwa [norm_iteratedFDeriv_zero] at this) y
  rw [hsum]
  have hterm : ∀ l, heat 1 (rwave (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + B l)
      (corrAmp 𝓛 T q z θ (level 𝓛 T ρ) (c l) (B l))) y = (c l * cexp (Complex.I * (⟪B l, y⟫ : ℝ)) *
        wave (Measure.count.prod ν) (arrayFreq 𝓛 T) (fun p => bandCut (level 𝓛 T ρ) (arrayAmp 𝓛 T q z θ) p *
          gauss (arrayFreq 𝓛 T p)) y).re := by
    intro l
    rw [heat_rwave (hSm l) (integrable_of_exp (hC l) (h1 l).1), rwave, wave, wave, ← integral_const_mul]
    congr 2; funext p
    have hg : (gauss (arrayFreq 𝓛 T p + B l) : ℂ) ≠ 0 := ofReal_ne_zero.2 (gauss_pos _).ne'
    rw [corrAmp, inner_add_left, ofReal_add, mul_add, Complex.exp_add]
    push_cast; field_simp
  rw [Finset.sum_congr rfl fun l _ => hterm l, ← re_sum, ← Finset.sum_mul, ← hQ, re_ofReal_mul]; rfl
end SGF
