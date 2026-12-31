module
public import SinkhornGradientFlow.Background.SpecFamily
public import SinkhornGradientFlow.Background.GradientContinuity

/-! # Continuity of the factors in the motions

Support for Proposition 5.5 (manuscript, Section 5.4, "Critical points", from line 6600): at a fixed scale the factors
`c`, `κ`, `ρ` and the quotient of the Laplace factors depend continuously on the motions, by dominated convergence. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]

theorem continuous_rwave_param {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C : Y → Ω → ℂ} {g : Ω → ℝ}
    (hS : AEStronglyMeasurable S M) (hC : ∀ x, AEStronglyMeasurable (C x) M)
    (hc : ∀ p, Continuous fun x => C x p) (hg : Integrable g M) (hb : ∀ x p, ‖C x p‖ ≤ g p) (y : V) :
    Continuous fun x => rwave M S (C x) y := by
  refine Complex.continuous_re.comp (continuous_of_dominated (bound := g) (fun x => ?_) (fun x => ?_) hg ?_)
  · exact (integrable_wave_integrand hS (hg.mono' (hC x) (ae_of_all _ (hb x))) y).1
  · refine ae_of_all _ fun p => ?_
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hb x p
  · exact ae_of_all _ fun p => continuous_const.mul (hc p)

variable {𝓛 : Submodule ℤ V} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {I : Type} [Fintype I] {ν : Measure V}
  [IsFiniteMeasure ν] {K T : ℝ} {q : I → ℝ} {θ : V → ℂ}

section band
variable (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) (hq : ∀ i, 0 ≤ q i)
  (hq1 : ∑ i, q i = 1) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (hTρ : 1 ≤ T * ρ) {z : Y → I → V}
  (hz : ∀ i, Continuous fun x => z x i)

omit [IsFiniteMeasure ν] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [FirstCountableTopology Y] in
include hz in
theorem continuous_bandCut_param (A : Set (ZLattice.dual 𝓛)) (p : ZLattice.dual 𝓛 × V) :
    Continuous fun x => bandCut A (arrayAmp 𝓛 T q (z x) θ) p := by
  by_cases h : p.1 ∈ A
  · simp_rw [bandCut_of_mem _ h, arrayAmp, coef]
    refine Continuous.mul (continuous_finsetSum _ fun i _ => ?_) continuous_const
    have := hz i
    fun_prop
  · simp_rw [bandCut_of_notMem _ h]; exact continuous_const

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the amplitude is dominated by the one of a single site at the origin -/
theorem norm_bandCut_le_unit (hθ1 : ∀ x, ‖θ x‖ ≤ 1) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (z : I → V)
    (A : Set (ZLattice.dual 𝓛)) (p : ZLattice.dual 𝓛 × V) : ‖bandCut A (arrayAmp 𝓛 T q z θ) p‖ ≤
      ‖bandCut A (arrayAmp 𝓛 T (fun _ : Unit => (1 : ℝ)) (fun _ => 0) (fun _ => 1)) p‖ := by
  by_cases h : p.1 ∈ A
  · rw [bandCut_of_mem _ h, bandCut_of_mem _ h]
    have h1 : arrayAmp 𝓛 T (fun _ : Unit => (1 : ℝ)) (fun _ => (0 : V)) (fun _ => 1) p = 1 := by
      simp [arrayAmp, coef]
    rw [h1, norm_one, arrayAmp, norm_mul]
    exact mul_le_one₀ (norm_coef_le hq hq1 z _) (norm_nonneg _) (hθ1 _)
  · rw [bandCut_of_notMem _ h, norm_zero]; exact norm_nonneg _

include hν hθ hθ1 hq hq1 hT hρ hTρ hz in
theorem continuous_band_param (y : V) : Continuous (fun x => bandU 𝓛 ν T q (z x) θ (level 𝓛 T ρ) y) ∧
    Continuous fun x => bandH 𝓛 ν T q (z x) θ (level 𝓛 T ρ) y := by
  have h1 := integrable_band (q := fun _ : Unit => (1 : ℝ)) (z := fun _ => (0 : V)) (θ := fun _ => 1) 𝓛 hν
    measurable_const (by simp) (by simp) (by simp) hT hρ hTρ (subset_refl (level 𝓛 T ρ))
  have hm : ∀ x, Measurable (bandCut (level 𝓛 T ρ) (arrayAmp 𝓛 T q (z x) θ)) := fun x =>
    measurable_bandCut _ (measurable_arrayAmp 𝓛 T q (z x) hθ)
  have hm1 := measurable_bandCut (level 𝓛 T ρ) (measurable_arrayAmp 𝓛 T (fun _ : Unit => (1 : ℝ)) (fun _ => (0 : V))
    (θ := fun _ => 1) measurable_const)
  have hS := (measurable_arrayFreq 𝓛 T).aestronglyMeasurable (μ := (Measure.count.prod ν))
  constructor
  · exact continuous_rwave_param hS (fun x => (hm x).aestronglyMeasurable) (fun p => continuous_bandCut_param hz _ p)
      (integrable_of_exp hm1.aestronglyMeasurable h1.1).norm (fun x p => norm_bandCut_le_unit hθ1 hq hq1 _ _ p) y
  · refine continuous_rwave_param hS (fun x => (measurable_mul_gauss 𝓛 (hm x) T).aestronglyMeasurable)
      (fun p => (continuous_bandCut_param hz _ p).mul continuous_const)
      (integrable_of_exp (measurable_mul_gauss 𝓛 hm1 T).aestronglyMeasurable h1.2).norm (fun x p => ?_) y
    rw [norm_mul, norm_mul]
    gcongr
    exact norm_bandCut_le_unit hθ1 hq hq1 _ _ p

include hν hθ hθ1 hq hq1 hT hρ hTρ hz in
theorem continuous_corr_param (F : Finset V) (c : V → ℂ) (B : V → V) (y : V) :
    Continuous fun x => bandCorr 𝓛 ν T q (z x) θ (level 𝓛 T ρ) F c B y := by
  obtain ⟨B₀, -, h⟩ := exists_corrAmp_le (ν := ν) (K := K) (θ := fun _ => 1) 𝓛 hν measurable_const (by simp)
  refine continuous_finsetSum _ fun l _ => ?_
  have h1 := (h Unit (fun _ => (1 : ℝ)) (fun _ => (0 : V)) (by simp) (by simp) T hT ρ hρ hTρ (c l) (B l) _ le_rfl).1
  refine continuous_rwave_param ((measurable_arrayFreq 𝓛 T).add_const (B l)).aestronglyMeasurable
    (fun x => (measurable_corrAmp 𝓛 hθ _ _ _).aestronglyMeasurable)
    (fun p => continuous_const.mul ((continuous_bandCut_param hz _ p).mul continuous_const))
    (integrable_of_exp (measurable_corrAmp 𝓛 measurable_const _ _ _).aestronglyMeasurable h1).norm (fun x p => ?_) y
  rw [corrAmp, corrAmp, norm_mul, norm_mul, norm_mul, norm_mul]
  gcongr
  exact norm_bandCut_le_unit hθ1 hq hq1 _ _ p
end band

/-- continuity of the heat integral of the truncated factor -/
theorem continuous_heat_truncFactor {A : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖)
    {c κ ρ : Y → V → ℝ} (hc : ∀ x, Continuous (c x)) (hκ : ∀ x, Continuous (κ x)) (hρ : ∀ x, Continuous (ρ x))
    (hcY : ∀ w, Continuous fun x => c x w) (hκY : ∀ w, Continuous fun x => κ x w) (hρY : ∀ w, Continuous fun x => ρ x w)
    {C m R : ℝ} (hR : 0 ≤ R) (hm : 0 < m) (hcC : ∀ x w, |c x w| ≤ C) (hκC : ∀ x w, |κ x w| ≤ C)
    (hlow : ∀ x y, m * Real.exp (-((max (‖y‖ - R) 0 + 1) ^ 2 / 2)) ≤ ρ x y) (y : V) :
    Continuous fun x => heat 1 (truncFactor A (c x) (κ x) (ρ x)) y := by
  simp_rw [heat_eq_gconv, gconv]
  have hpos : ∀ x y, 0 < ρ x y := fun x y => lt_of_lt_of_le (by positivity) (hlow x y)
  have hg := gaussConst_pos (V := V)
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨x₀⟩⟩
  · exact continuous_of_const fun x => (hY.false x).elim
  have hC : 0 ≤ C := (abs_nonneg _).trans (hcC x₀ 0)
  set B : V → ℝ := fun w => gaussConst V * (C * (C / m)) * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2) with hB
  have hBt : HasTail (volume : Measure V) (fun w => w) B := by
    refine hasTail_volume hα0 hα1 (by simp only [hB]; fun_prop) (B := gaussConst V * (C * (C / m))) fun w => ?_
    rw [abs_of_nonneg (by positivity)]
  have hbound : ∀ x w, ‖gaussConst V * truncFactor A (c x) (κ x) (ρ x) w‖ ≤ B w := fun x w => by
    have h1 : |κ x (A w) / ρ x (A w)| ≤ C / m * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2) := by
      rw [abs_div, abs_of_pos (hpos x _), div_le_iff₀ (hpos x _)]
      have h2 : max (‖A w‖ - R) 0 ≤ α * ‖w‖ := max_le (by linarith [hA w]) (by positivity)
      have h3 : (0 : ℝ) ≤ max (‖A w‖ - R) 0 := le_max_right _ _
      have h4 : m * Real.exp (-((α * ‖w‖ + 1) ^ 2 / 2)) ≤ ρ x (A w) := le_trans (by gcongr) (hlow x (A w))
      calc _ ≤ C := hκC x _
        _ = C / m * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2) * (m * Real.exp (-((α * ‖w‖ + 1) ^ 2 / 2))) := by
          rw [Real.exp_neg]; field_simp
        _ ≤ _ := by gcongr
    rw [Real.norm_eq_abs, truncFactor, abs_mul, abs_mul, abs_of_pos hg, hB]
    calc _ ≤ gaussConst V * (C * (C / m * Real.exp ((α * ‖w‖ + 1) ^ 2 / 2))) := by gcongr; exact hcC x w
      _ = _ := by ring
  have hBi := hBt.integrable y 0
  simp only [zero_mul, Real.exp_zero, one_mul] at hBi
  have hcont : ∀ x, Continuous (truncFactor A (c x) (κ x) (ρ x)) := fun x => by
    have h1 := hc x
    have h2 := hκ x
    have h3 := hρ x
    unfold truncFactor
    exact h1.mul (Continuous.div (by fun_prop) (by fun_prop) fun w => (hpos x _).ne')
  refine continuous_of_dominated (fun x => ?_) (fun x => ae_of_all _ fun w => ?_) hBi (ae_of_all _ fun w => ?_)
  · have := hcont x
    have := continuous_gauss (V := V)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_mul, Real.norm_of_nonneg (gauss_pos _).le]
    have := (gauss_pos (y - w)).le
    gcongr
    exact (hbound x w).trans (le_abs_self _)
  · unfold truncFactor
    exact continuous_const.mul (continuous_const.mul ((hcY w).mul ((hκY _).div (hρY _) fun x => (hpos x _).ne')))
end SGF
