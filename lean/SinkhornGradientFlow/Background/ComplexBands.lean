module
public import SinkhornGradientFlow.Background.ComplexWave
public import SinkhornGradientFlow.Background.Correction

/-! # The band-limited factors at complex points

Support for the convergence on complex boxes (manuscript, Section 5.7, lines 7825 to 7868): the entire extensions of
`bandU`, `bandH` and `bandCorr`, and their distance to the extensions of `u` and `H u` on bounded sets. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {d : ℕ} {I : Type} [Fintype I] (𝓛 : Submodule ℤ (E d))

/-- the extension of `bandU` -/
def bandUC (ν : Measure (E d)) (T : ℝ) (q : I → ℝ) (z : I → E d) (θ : E d → ℂ) (A : Set (ZLattice.dual 𝓛)) : CE d → ℂ :=
  rcwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut A (arrayAmp 𝓛 T q z θ))

/-- the extension of `bandH` -/
def bandHC (ν : Measure (E d)) (T : ℝ) (q : I → ℝ) (z : I → E d) (θ : E d → ℂ) (A : Set (ZLattice.dual 𝓛)) : CE d → ℂ :=
  rcwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
    (fun p => bandCut A (arrayAmp 𝓛 T q z θ) p * gauss (arrayFreq 𝓛 T p))

/-- the extension of `bandCorr` -/
def bandCorrC (ν : Measure (E d)) (T : ℝ) (q : I → ℝ) (z : I → E d) (θ : E d → ℂ) (A : Set (ZLattice.dual 𝓛))
    (F : Finset (E d)) (c : E d → ℂ) (B : E d → E d) (w : CE d) : ℂ :=
  ∑ l ∈ F, rcwave (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + B l) (corrAmp 𝓛 T q z θ A (c l) (B l)) w

variable {𝓛} {ν : Measure (E d)} {T : ℝ} {q : I → ℝ} {z : I → E d} {θ : E d → ℂ} {A : Set (ZLattice.dual 𝓛)}

theorem bandUC_toC (x : E d) : bandUC 𝓛 ν T q z θ A (toC x) = (bandU 𝓛 ν T q z θ A x : ℝ) := rcwave_toC x
theorem bandHC_toC (x : E d) : bandHC 𝓛 ν T q z θ A (toC x) = (bandH 𝓛 ν T q z θ A x : ℝ) := rcwave_toC x
theorem bandCorrC_toC {F : Finset (E d)} {c : E d → ℂ} {B : E d → E d} (x : E d) :
    bandCorrC 𝓛 ν T q z θ A F c B (toC x) = (bandCorr 𝓛 ν T q z θ A F c B x : ℝ) := by
  rw [bandCorrC, bandCorr, ofReal_sum]; exact Finset.sum_congr rfl fun l _ => rcwave_toC x

variable (𝓛) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [IsFiniteMeasure ν] {K : ℝ}

/-- waves with low frequencies on bounded sets -/
theorem exists_rcwave_low_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) : ∃ B > 0, ∀ T > (0 : ℝ), ∀ ρ > (0 : ℝ), 1 ≤ T * ρ →
    ∀ (S : ZLattice.dual 𝓛 × E d → E d) (C : ZLattice.dual 𝓛 × E d → ℂ), Measurable S → Measurable C → ∀ τ ≥ 0, ∀ σ,
      (∀ m ∉ level 𝓛 T ρ, ∀ η, ‖η‖ ≤ K → C (m, η) = 0) →
      (∀ m ∈ level 𝓛 T ρ, ∀ η, ‖η‖ ≤ K → ‖S (m, η)‖ ≤ σ ∧ ‖C (m, η)‖ ≤ τ) →
      Differentiable ℂ (rcwave (Measure.count.prod ν) S C) ∧ ∀ R ≥ 0, ∀ w : CE d, ‖w‖ ≤ R →
        ‖rcwave (Measure.count.prod ν) S C w‖ ≤ B * (T * ρ) ^ Module.finrank ℝ (E d) * (Real.exp (R * σ) * τ) := by
  obtain ⟨B, hB, h⟩ := exists_waveMass_low_le 𝓛 hν
  refine ⟨B, hB, fun T hT ρ hρ hTρ S C hS hC τ hτ σ hout hin => ?_⟩
  have key : ∀ R ≥ 0, Integrable (fun p => Real.exp (R * ‖S p‖) * ‖C p‖) (Measure.count.prod ν) ∧
      ∫ p, Real.exp (R * ‖S p‖) * ‖C p‖ ∂(Measure.count.prod ν) ≤
        B * (T * ρ) ^ Module.finrank ℝ (E d) * (Real.exp (R * σ) * τ) := fun R hR => by
    have h1 := h T hT ρ hρ hTρ (fun p => R • S p) C (hS.const_smul R) hC τ hτ (R * σ) hout fun m hm η hη =>
      ⟨by rw [norm_smul, Real.norm_of_nonneg hR]; exact mul_le_mul_of_nonneg_left (hin m hm η hη).1 hR, (hin m hm η hη).2⟩
    simpa only [waveMass, norm_smul, Real.norm_of_nonneg hR] using h1
  refine ⟨differentiable_rcwave hS.aestronglyMeasurable hC.aestronglyMeasurable fun R => ?_, fun R hR w hw =>
    (norm_rcwave_le (key R hR).1 hw).trans (key R hR).2⟩
  refine (key |R| (abs_nonneg R)).1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr; exact le_abs_self R

section factor
variable (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)

include hν hθ hθ1 in
/-- the extensions of the band-limited factors are entire -/
theorem differentiable_band (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ)
    (hTρ : 1 ≤ T * ρ) : Differentiable ℂ (bandUC 𝓛 ν T q z θ (level 𝓛 T ρ)) ∧
      Differentiable ℂ (bandHC 𝓛 ν T q z θ (level 𝓛 T ρ)) := by
  obtain ⟨B, hB, h⟩ := exists_rcwave_low_le 𝓛 hν
  have hm := measurable_bandCut (level 𝓛 T ρ) (measurable_arrayAmp 𝓛 T q z hθ)
  have h1 : ∀ p, ‖bandCut (level 𝓛 T ρ) (arrayAmp 𝓛 T q z θ) p‖ ≤ 1 := fun p =>
    (norm_bandCut_le _ _ _).trans (norm_arrayAmp_le 𝓛 hθ1 hq hq1 _)
  have h0 : ∀ m ∉ level 𝓛 T ρ, ∀ η, bandCut (level 𝓛 T ρ) (arrayAmp 𝓛 T q z θ) (m, η) = 0 := fun m hm η =>
    bandCut_of_notMem _ hm
  refine ⟨(h T hT ρ hρ hTρ _ _ (measurable_arrayFreq 𝓛 T) hm 1 zero_le_one (ρ + K) (fun m hm η _ => h0 m hm η)
    fun m hm η hη => ⟨norm_arrayFreq_le 𝓛 hm hη, h1 _⟩).1,
    (h T hT ρ hρ hTρ _ _ (measurable_arrayFreq 𝓛 T) (measurable_mul_gauss 𝓛 hm T) 1 zero_le_one (ρ + K)
    (fun m hm η _ => by rw [h0 m hm η, zero_mul]) fun m hm η hη => ⟨norm_arrayFreq_le 𝓛 hm hη, ?_⟩).1⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg (gauss_pos _).le]
  exact mul_le_one₀ (h1 _) (gauss_pos _).le (gauss_le_one _)

variable {u : E d → ℝ} (hu : ∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) {𝒰 ℋ : CE d → ℂ}
  (h𝒰 : Differentiable ℂ 𝒰) (hℋ : Differentiable ℂ ℋ) (h𝒰u : ∀ w, 𝒰 (toC w) = (u w : ℝ))
  (hℋu : ∀ w, ℋ (toC w) = (heat 1 u w : ℝ))

include hν hθ hθ1 hu h𝒰 hℋ h𝒰u hℋu in
/-- the low frequencies of the array other than zero change the extensions by little on bounded sets -/
theorem exists_bandC_sub_le : ∃ B > 0, ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → E d), (∀ i, 0 ≤ q i) →
    ∑ i, q i = 1 → ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ τ ≥ 0,
      (∀ m ∈ level 𝓛 T ρ, m ≠ 0 → ‖coef q z (freqOf T (m : E d))‖ ≤ τ) → ∀ R ≥ 0, ∀ w : CE d, ‖w‖ ≤ R →
        ‖bandUC 𝓛 ν T q z θ (level 𝓛 T ρ) w - 𝒰 w‖ ≤
          B * (T * ρ) ^ Module.finrank ℝ (E d) * (Real.exp (R * (ρ + K)) * τ) ∧
        ‖bandHC 𝓛 ν T q z θ (level 𝓛 T ρ) w - ℋ w‖ ≤
          B * (T * ρ) ^ Module.finrank ℝ (E d) * (Real.exp (R * (ρ + K)) * τ) := by
  obtain ⟨B, hB, h⟩ := exists_rcwave_low_le 𝓛 hν
  refine ⟨B, hB, fun I _ q z hq hq1 T hT ρ hρ hTρ τ hτ hco R hR w hw => ?_⟩
  set A := level 𝓛 T ρ
  set C := arrayAmp 𝓛 T q z θ
  have hCm : Measurable C := measurable_arrayAmp 𝓛 T q z hθ
  have hS := measurable_arrayFreq 𝓛 T
  have h0 : ({0} : Set (ZLattice.dual 𝓛)) ⊆ A := by simpa using zero_mem_level 𝓛 hρ.le
  have hz := bandU_zero (z := z) (T := T) 𝓛 hν hθ hθ1 hu hq hq1
  have hiA := integrable_band (z := z) 𝓛 hν hθ hθ1 hq hq1 hT hρ hTρ (subset_refl A)
  have hi0 := integrable_band (z := z) 𝓛 hν hθ hθ1 hq hq1 hT hρ hTρ h0
  have hmA := measurable_bandCut A hCm
  have hm0 := measurable_bandCut {(0 : ZLattice.dual 𝓛)} hCm
  have hmd := measurable_bandCut (A \ {0}) hCm
  have hmdg := measurable_mul_gauss 𝓛 hmd T
  obtain ⟨hdU, hdH⟩ := differentiable_band (z := z) 𝓛 hν hθ hθ1 hq hq1 hT hρ hTρ
  have hτ' : ∀ m ∈ A, ∀ η, ‖bandCut (A \ {0}) C (m, η)‖ ≤ τ := fun m hm η => by
    by_cases h' : m = 0
    · have hn : ((m, η) : ZLattice.dual 𝓛 × E d).1 ∉ A \ {0} := fun h => h.2 h'
      rw [bandCut_of_notMem C hn, norm_zero]; exact hτ
    · have hn : ((m, η) : ZLattice.dual 𝓛 × E d).1 ∈ A \ {0} := ⟨hm, h'⟩
      rw [bandCut_of_mem C hn, show C (m, η) = coef q z (freqOf T (m : E d)) * θ η from rfl, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hθ1 _)).trans (hco m hm h')
  have hout : ∀ m ∉ A, ∀ η, ‖η‖ ≤ K → bandCut (A \ {0}) C (m, η) = 0 := fun m hm η _ => bandCut_of_notMem C fun h => hm h.1
  constructor
  · obtain ⟨h1, h2⟩ := h T hT ρ hρ hTρ (arrayFreq 𝓛 T) _ hS hmd τ hτ (ρ + K) hout fun m hm η hη =>
      ⟨norm_arrayFreq_le 𝓛 hm hη, hτ' m hm η⟩
    have e : (fun w => bandUC 𝓛 ν T q z θ A w - 𝒰 w) =
        rcwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut (A \ {0}) C) := by
      refine eq_of_eq_toC (hdU.sub h𝒰) h1 fun y => ?_
      rw [bandUC_toC, h𝒰u, rcwave_toC, ← ofReal_sub]
      congr 1
      rw [← hz, bandU, bandU, rwave_sub hS.aestronglyMeasurable (integrable_of_exp hmA.aestronglyMeasurable hiA.1)
        (integrable_of_exp hm0.aestronglyMeasurable hi0.1)]
      congr 1; funext p; exact bandCut_sub h0 C p
    exact (congrArg norm (congrFun e w)).trans_le (h2 R hR w hw)
  · obtain ⟨h1, h2⟩ := h T hT ρ hρ hTρ (arrayFreq 𝓛 T) _ hS hmdg τ hτ (ρ + K)
      (fun m hm η hη => by rw [hout m hm η hη, zero_mul]) fun m hm η hη =>
      ⟨norm_arrayFreq_le 𝓛 hm hη, by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (gauss_pos _).le]
        exact (mul_le_of_le_one_right (norm_nonneg _) (gauss_le_one _)).trans (hτ' m hm η)⟩
    have e : (fun w => bandHC 𝓛 ν T q z θ A w - ℋ w) = rcwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
        (fun p => bandCut (A \ {0}) C p * gauss (arrayFreq 𝓛 T p)) := by
      refine eq_of_eq_toC (hdH.sub hℋ) h1 fun y => ?_
      rw [bandHC_toC, hℋu, rcwave_toC, ← ofReal_sub]
      congr 1
      rw [← hz, heat_bandU 𝓛 hν hθ hθ1 hq hq1 hT hρ hTρ h0, bandH, bandH, rwave_sub hS.aestronglyMeasurable
        (integrable_of_exp (measurable_mul_gauss 𝓛 hmA T).aestronglyMeasurable hiA.2)
        (integrable_of_exp (measurable_mul_gauss 𝓛 hm0 T).aestronglyMeasurable hi0.2)]
      congr 1; funext p; rw [← sub_mul, bandCut_sub h0 C p]
    exact (congrArg norm (congrFun e w)).trans_le (h2 R hR w hw)

include hν hθ hθ1 in
/-- the extension of the correction is entire, with its bound on bounded sets -/
theorem exists_bandCorrC_le : ∃ B > 0, ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → E d), (∀ i, 0 ≤ q i) →
    ∑ i, q i = 1 → ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (F : Finset (E d)) (c : E d → ℂ) (B' : E d → E d) (σ : ℝ),
      (∀ l ∈ F, ρ + K + ‖B' l‖ ≤ σ) → Differentiable ℂ (bandCorrC 𝓛 ν T q z θ (level 𝓛 T ρ) F c B') ∧
        ∀ R ≥ 0, ∀ w : CE d, ‖w‖ ≤ R → ‖bandCorrC 𝓛 ν T q z θ (level 𝓛 T ρ) F c B' w‖ ≤
          B * (T * ρ) ^ Module.finrank ℝ (E d) * Real.exp (R * σ + σ ^ 2 / 2) * ∑ l ∈ F, ‖c l‖ := by
  obtain ⟨B, hB, h⟩ := exists_rcwave_low_le 𝓛 hν
  refine ⟨B, hB, fun I _ q z hq hq1 T hT ρ hρ hTρ F c B' σ hσ => ?_⟩
  have key := fun l (hl : l ∈ F) => h T hT ρ hρ hTρ _ _ ((measurable_arrayFreq 𝓛 T).add_const (B' l))
    (measurable_corrAmp (T := T) (q := q) (z := z) 𝓛 hθ (level 𝓛 T ρ) (c l) (B' l)) (‖c l‖ * Real.exp (σ ^ 2 / 2))
    (by positivity) σ (fun m hm η _ => by rw [corrAmp, bandCut_of_notMem _ hm]; ring) fun m hm η hη => by
      have h1 : ‖arrayFreq 𝓛 T (m, η) + B' l‖ ≤ σ :=
        (norm_add_le _ _).trans ((add_le_add (norm_arrayFreq_le 𝓛 hm hη) le_rfl).trans (hσ l hl))
      refine ⟨h1, ?_⟩
      rw [corrAmp, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (div_pos (gauss_pos _) (gauss_pos _)).le]
      have h2 : gauss (arrayFreq 𝓛 T (m, η)) / gauss (arrayFreq 𝓛 T (m, η) + B' l) ≤ Real.exp (σ ^ 2 / 2) := by
        rw [div_le_iff₀ (gauss_pos _), gauss, gauss, ← Real.exp_add, Real.exp_le_exp]
        have : ‖arrayFreq 𝓛 T (m, η) + B' l‖ ^ 2 ≤ σ ^ 2 := by gcongr
        nlinarith [sq_nonneg ‖arrayFreq 𝓛 T (m, η)‖]
      have h3 := (norm_bandCut_le (level 𝓛 T ρ) (arrayAmp 𝓛 T q z θ) (m, η)).trans (norm_arrayAmp_le 𝓛 hθ1 hq hq1 _)
      have h4 := (div_pos (gauss_pos (arrayFreq 𝓛 T (m, η))) (gauss_pos (arrayFreq 𝓛 T (m, η) + B' l))).le
      calc _ ≤ ‖c l‖ * (1 * Real.exp (σ ^ 2 / 2)) := by gcongr
        _ = _ := by rw [one_mul]
  refine ⟨Differentiable.fun_sum fun l hl => (key l hl).1, fun R hR w hw => ?_⟩
  unfold bandCorrC
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ((key l hl).2 R hR w hw).trans_eq ?_
  rw [Real.exp_add]; ring
end factor
end SGF
