module
public import SinkhornGradientFlow.Background.Correction

/-! # The wave bounds, uniformly in the Fourier measure

Support for Lemma 8.3 (manuscript, Section 8.2, "Choice of frequencies", from line 10057). There the factor `u` changes with
`ε`; its Fourier measure keeps its mass bounded and its support in one ball. The constants of (eq:low), (eq:high) and of
the correction depend on nothing else. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (𝓛 : Submodule ℤ V) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {K : ℝ}

/-- the part of the heat integral above the frequency `ρ` uniformly in the measure -/
theorem exists_waveMass_high_unif (m : ℝ) (hK : 0 ≤ K) {κ : ℝ} (hκ : κ ^ 2 < 1) :
    ∃ B > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ T ≥ (1 : ℝ), ∀ ρ ≥ (0 : ℝ), ∀ C : ZLattice.dual 𝓛 × V → ℂ, Measurable C → (∀ p, ‖C p‖ ≤ 1) →
      (∀ m ∈ level 𝓛 T ρ, ∀ η, C (m, η) = 0) →
      Integrable (fun p => Real.exp ‖arrayFreq 𝓛 T p‖ * ‖C p * gauss (arrayFreq 𝓛 T p)‖) (Measure.count.prod ν) ∧
      waveMass (Measure.count.prod ν) (arrayFreq 𝓛 T) (fun p => C p * gauss (arrayFreq 𝓛 T p)) ≤
        B * T ^ Module.finrank ℝ V * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2)) := by
  obtain ⟨B₁, hB₁, c, hc, h1⟩ := exists_exp_mul_gauss_shift_le (V := V) hκ hK
  obtain ⟨B₂, hB₂, h2⟩ := exists_tsum_scaled_le (ZLattice.dual 𝓛) hc
  refine ⟨B₁ * B₂ * (|m| + 1), by positivity, fun ν _ hm hν T hT ρ hρ C hC hC1 hCρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have hS := measurable_arrayFreq 𝓛 T
  have hsum : Summable fun m : ZLattice.dual 𝓛 => B₁ * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2)) *
      Real.exp (-(c * ‖(2 * π / T) • (m : V)‖ ^ 2)) := by
    simpa using (summable_scaled (ZLattice.dual 𝓛) hc hT0 0).mul_left (B₁ * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2)))
  have hg : Measurable fun p => gauss (arrayFreq 𝓛 T p) := continuous_gauss.measurable.comp hS
  have h3 := integrable_count_prod (E := ℝ) (Γ := ZLattice.dual 𝓛) hν
    (f := fun p => Real.exp ‖arrayFreq 𝓛 T p‖ * ‖C p * gauss (arrayFreq 𝓛 T p)‖)
    (by exact Measurable.aestronglyMeasurable (by fun_prop)) hsum (fun m η hη => by
      rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_real, Real.norm_of_nonneg (gauss_pos _).le]
      by_cases hm : m ∈ level 𝓛 T ρ
      · rw [hCρ m hm η]; simp; positivity
      · have hm' : ρ < ‖freqOf T (m : V)‖ := not_le.1 hm
        have h4 := h1 (freqOf T (m : V)) η hη
        have h5 : ρ ^ 2 ≤ ‖freqOf T (m : V)‖ ^ 2 := by gcongr
        have := gauss_pos (arrayFreq 𝓛 T (m, η))
        calc _ ≤ Real.exp ‖arrayFreq 𝓛 T (m, η)‖ * (1 * gauss (arrayFreq 𝓛 T (m, η))) := by
              gcongr; exact hC1 _
          _ = Real.exp ‖freqOf T (m : V) + η‖ * gauss (freqOf T (m : V) + η) := by rw [one_mul]; rfl
          _ ≤ _ := h4
          _ ≤ B₁ * (Real.exp (-(κ ^ 2 * ρ ^ 2 / 2)) * Real.exp (-(c * ‖freqOf T (m : V)‖ ^ 2))) := by
              rw [← Real.exp_add]
              gcongr
              nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg κ)]
          _ = _ := by rw [mul_assoc]; rfl)
  refine ⟨h3.1, ?_⟩
  have h4 : waveMass (Measure.count.prod ν) (arrayFreq 𝓛 T) (fun p => C p * gauss (arrayFreq 𝓛 T p)) =
      ∫ p, ‖Real.exp ‖arrayFreq 𝓛 T p‖ * ‖C p * gauss (arrayFreq 𝓛 T p)‖‖ ∂(Measure.count.prod ν) := by
    rw [waveMass]; congr 1; funext p; rw [Real.norm_of_nonneg (by positivity)]
  rw [h4]
  refine h3.2.trans ?_
  rw [tsum_mul_left]
  calc _ ≤ B₁ * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2)) * (B₂ * T ^ Module.finrank ℝ V) * (|m| + 1) := by
        gcongr
        · exact h2 T hT
        · linarith [le_abs_self m]
    _ = _ := by ring

/-- finitely many low frequencies with small amplitudes uniformly in the measure -/
theorem exists_waveMass_low_unif (m K : ℝ) :
    ∃ B > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ T > (0 : ℝ), ∀ ρ > (0 : ℝ), 1 ≤ T * ρ → ∀ (S : ZLattice.dual 𝓛 × V → V) (C : ZLattice.dual 𝓛 × V → ℂ),
      Measurable S → Measurable C → ∀ τ ≥ 0, ∀ σ,
      (∀ m ∉ level 𝓛 T ρ, ∀ η, ‖η‖ ≤ K → C (m, η) = 0) →
      (∀ m ∈ level 𝓛 T ρ, ∀ η, ‖η‖ ≤ K → ‖S (m, η)‖ ≤ σ ∧ ‖C (m, η)‖ ≤ τ) →
      Integrable (fun p => Real.exp ‖S p‖ * ‖C p‖) (Measure.count.prod ν) ∧
      waveMass (Measure.count.prod ν) S C ≤ B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp σ * τ) := by
  obtain ⟨B₂, hB₂, h2⟩ := exists_tsum_scaled_le (ZLattice.dual 𝓛) (c := 1) one_pos
  refine ⟨Real.exp 1 * B₂ * (|m| + 1), by positivity, fun ν _ hm hν T hT0 ρ hρ hTρ S C hS hC τ hτ σ hC0 hCτ => ?_⟩
  have hsum : Summable fun m : ZLattice.dual 𝓛 => Real.exp 1 * (Real.exp σ * τ) *
      Real.exp (-(1 * ‖(2 * π / (T * ρ)) • (m : V)‖ ^ 2)) := by
    simpa using (summable_scaled (ZLattice.dual 𝓛) one_pos (T := T * ρ) (by positivity) 0).mul_left
      (Real.exp 1 * (Real.exp σ * τ))
  have h3 := integrable_count_prod (E := ℝ) (Γ := ZLattice.dual 𝓛) hν (f := fun p => Real.exp ‖S p‖ * ‖C p‖)
    (by exact Measurable.aestronglyMeasurable (by fun_prop)) hsum (fun m η hη => by
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hm : m ∈ level 𝓛 T ρ
      · have h4 := hCτ m hm η hη
        have h5 : ‖(2 * π / (T * ρ)) • (m : V)‖ ≤ 1 := by
          have e : (2 * π / (T * ρ)) • (m : V) = ρ⁻¹ • freqOf T (m : V) := by
            rw [freqOf, smul_smul]; congr 1; field_simp
          rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hρ, mul_one]; exact hm
        have h6 : 1 ≤ Real.exp 1 * Real.exp (-(1 * ‖(2 * π / (T * ρ)) • (m : V)‖ ^ 2)) := by
          rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith [norm_nonneg ((2 * π / (T * ρ)) • (m : V))]
        calc _ ≤ Real.exp σ * τ * 1 := by rw [mul_one]; gcongr; exacts [h4.1, h4.2]
          _ ≤ Real.exp σ * τ * (Real.exp 1 * Real.exp (-(1 * ‖(2 * π / (T * ρ)) • (m : V)‖ ^ 2))) := by gcongr
          _ = _ := by ring
      · rw [hC0 m hm η hη]; simp; positivity)
  refine ⟨h3.1, ?_⟩
  have h4 : waveMass (Measure.count.prod ν) S C = ∫ p, ‖Real.exp ‖S p‖ * ‖C p‖‖ ∂(Measure.count.prod ν) := by
    rw [waveMass]; congr 1; funext p; rw [Real.norm_of_nonneg (by positivity)]
  rw [h4]
  refine h3.2.trans ?_
  rw [tsum_mul_left]
  calc _ ≤ Real.exp 1 * (Real.exp σ * τ) * (B₂ * (T * ρ) ^ Module.finrank ℝ V) * (|m| + 1) := by
        gcongr
        · exact h2 _ hTρ
        · linarith [le_abs_self m]
    _ = _ := by ring
/-- the low frequencies of the array other than zero change `u` and `H u` by little, with all derivatives, uniformly in `u` -/
theorem exists_band_sub_unif (m K : ℝ) :
    ∃ B > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ (θ : V → ℂ), Measurable θ → (∀ x, ‖θ x‖ ≤ 1) → ∀ (u : V → ℝ),
      (∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) →
      ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ τ ≥ 0, (∀ m ∈ level 𝓛 T ρ, m ≠ 0 → ‖coef q z (freqOf T (m : V))‖ ≤ τ) →
      ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => bandU 𝓛 ν T q z θ (level 𝓛 T ρ) y - u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) ∧
        ‖iteratedFDeriv ℝ n (fun y => bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y - heat 1 u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) := by
  obtain ⟨B, hB, h⟩ := exists_waveMass_low_unif 𝓛 m K
  refine ⟨B, hB, fun ν _ hm hν θ hθ hθ1 u hu I _ q z hq hq1 T hT ρ hρ hTρ τ hτ hco n y => ?_⟩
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
  have hτ' : ∀ m ∈ A, ∀ η, ‖bandCut (A \ {0}) C (m, η)‖ ≤ τ := fun m hm η => by
    by_cases h' : m = 0
    · have hn : ((m, η) : ZLattice.dual 𝓛 × V).1 ∉ A \ {0} := fun h => h.2 h'
      rw [bandCut_of_notMem C hn, norm_zero]; exact hτ
    · have hn : ((m, η) : ZLattice.dual 𝓛 × V).1 ∈ A \ {0} := ⟨hm, h'⟩
      rw [bandCut_of_mem C hn, show C (m, η) = coef q z (freqOf T (m : V)) * θ η from rfl, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hθ1 _)).trans (hco m hm h')
  have hout : ∀ m ∉ A, ∀ η, ‖η‖ ≤ K → bandCut (A \ {0}) C (m, η) = 0 := fun m hm η _ => bandCut_of_notMem C fun h => hm h.1
  constructor
  · have h1 := h ν hm hν T hT ρ hρ hTρ (arrayFreq 𝓛 T) _ hS hmd τ hτ (ρ + K) hout fun m hm η hη =>
      ⟨norm_arrayFreq_le 𝓛 hm hη, hτ' m hm η⟩
    have e : (fun y => bandU 𝓛 ν T q z θ A y - u y) =
        rwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut (A \ {0}) C) := by
      funext y
      rw [← hz, bandU, bandU, rwave_sub hS.aestronglyMeasurable (integrable_of_exp hmA.aestronglyMeasurable hiA.1)
        (integrable_of_exp hm0.aestronglyMeasurable hi0.1)]
      congr 1; funext p; exact bandCut_sub h0 C p
    rw [e]
    exact (norm_iteratedFDeriv_rwave_le_waveMass hS.aestronglyMeasurable hmd.aestronglyMeasurable h1.1 n y).trans
      (by gcongr; exact h1.2)
  · have hmdg := measurable_mul_gauss 𝓛 hmd T
    have h1 := h ν hm hν T hT ρ hρ hTρ (arrayFreq 𝓛 T) _ hS hmdg τ hτ (ρ + K)
      (fun m hm η hη => by rw [hout m hm η hη, zero_mul]) fun m hm η hη =>
      ⟨norm_arrayFreq_le 𝓛 hm hη, by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (gauss_pos _).le]
        exact (mul_le_of_le_one_right (norm_nonneg _) (gauss_le_one _)).trans (hτ' m hm η)⟩
    have e : (fun y => bandH 𝓛 ν T q z θ A y - heat 1 u y) = rwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
        (fun p => bandCut (A \ {0}) C p * gauss (arrayFreq 𝓛 T p)) := by
      funext y
      rw [← hz, heat_bandU 𝓛 hν hθ hθ1 hq hq1 hT hρ hTρ h0, bandH, bandH, rwave_sub hS.aestronglyMeasurable
        (integrable_of_exp (measurable_mul_gauss 𝓛 hmA T).aestronglyMeasurable hiA.2)
        (integrable_of_exp (measurable_mul_gauss 𝓛 hm0 T).aestronglyMeasurable hi0.2)]
      congr 1; funext p; rw [← sub_mul, bandCut_sub h0 C p]
    rw [e]
    exact (norm_iteratedFDeriv_rwave_le_waveMass hS.aestronglyMeasurable hmdg.aestronglyMeasurable h1.1 n y).trans
      (by gcongr; exact h1.2)

/-- the heat integral of `u` times the whole array differs from its band-limited part by `e^{-κ²ρ²/2}`, uniformly in `u` -/
theorem exists_array_sub_bandH_unif (m : ℝ) (hK : 0 ≤ K) {κ : ℝ} (hκ : κ ^ 2 < 1) :
    ∃ B > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ (θ : V → ℂ), Measurable θ → (∀ x, ‖θ x‖ ≤ 1) → ∀ (u : V → ℝ),
      (∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) →
      ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] (q : I → ℝ) (z : I → V),
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∀ T ≥ 1, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y -
          bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y) y‖ ≤
          n ! * (B * T ^ Module.finrank ℝ V * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2))) := by
  obtain ⟨B, hB, h⟩ := exists_waveMass_high_unif 𝓛 m hK hκ
  refine ⟨B, hB, fun ν _ hm hν θ hθ hθ1 u hu I _ _ _ q z hq hq1 T hT ρ hρ hTρ n y => ?_⟩
  have hT0 : 0 < T := by linarith
  set A := level 𝓛 T ρ
  set C := arrayAmp 𝓛 T q z θ
  have hCm : Measurable C := measurable_arrayAmp 𝓛 T q z hθ
  have hC1 : ∀ p, ‖C p‖ ≤ 1 := norm_arrayAmp_le 𝓛 hθ1 hq hq1
  have hS := measurable_arrayFreq 𝓛 T
  have hmA := measurable_bandCut A hCm
  have hmc := measurable_bandCut Aᶜ hCm
  have hiA := integrable_band (z := z) 𝓛 hν hθ hθ1 hq hq1 hT0 hρ hTρ (subset_refl A)
  have h1 := h ν hm hν T hT ρ hρ.le _ hmc (fun p => (norm_bandCut_le _ _ _).trans (hC1 p)) fun m hm η =>
    bandCut_of_notMem C fun h => h hm
  have hsplit : ∀ p, C p * gauss (arrayFreq 𝓛 T p) = bandCut A C p * gauss (arrayFreq 𝓛 T p) +
      bandCut Aᶜ C p * gauss (arrayFreq 𝓛 T p) := fun p => by
    by_cases hp : p.1 ∈ A
    · have hn : p.1 ∉ Aᶜ := fun h => h hp
      rw [bandCut_of_mem C hp, bandCut_of_notMem C hn]; ring
    · have hn : p.1 ∈ Aᶜ := hp
      rw [bandCut_of_notMem C hp, bandCut_of_mem C hn]; ring
  have iA := integrable_of_exp (measurable_mul_gauss 𝓛 hmA T).aestronglyMeasurable hiA.2
  have ic := integrable_of_exp (measurable_mul_gauss 𝓛 hmc T).aestronglyMeasurable h1.1
  have hint : Integrable (fun p => C p * gauss (arrayFreq 𝓛 T p)) (Measure.count.prod ν) := by
    simp_rw [hsplit]; exact iA.add ic
  have e : (fun y => gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y -
      bandH 𝓛 ν T q z θ A y) = rwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
        (fun p => bandCut Aᶜ C p * gauss (arrayFreq 𝓛 T p)) := by
    funext y
    rw [gconv_array_eq_rwave 𝓛 hT hθ hθ1 hu hint, bandH, rwave_sub hS.aestronglyMeasurable hint iA]
    congr 1; funext p; rw [hsplit p]; ring
  rw [e]
  exact (norm_iteratedFDeriv_rwave_le_waveMass hS.aestronglyMeasurable
    (measurable_mul_gauss 𝓛 hmc T).aestronglyMeasurable h1.1 n y).trans (by gcongr; exact h1.2)
/-- the mass of one frequency of the correction, uniformly in the measure -/
theorem exists_corrAmp_unif (m K : ℝ) :
    ∃ B₀ > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ (θ : V → ℂ), Measurable θ → (∀ x, ‖θ x‖ ≤ 1) →
      ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (c : ℂ) (b : V) (σ : ℝ), ρ + K + ‖b‖ ≤ σ →
        Integrable (fun p => Real.exp ‖arrayFreq 𝓛 T p + b‖ * ‖corrAmp 𝓛 T q z θ (level 𝓛 T ρ) c b p‖)
          (Measure.count.prod ν) ∧
        waveMass (Measure.count.prod ν) (fun p => arrayFreq 𝓛 T p + b) (corrAmp 𝓛 T q z θ (level 𝓛 T ρ) c b) ≤
          B₀ * (T * ρ) ^ Module.finrank ℝ V * (Real.exp σ * (‖c‖ * Real.exp (σ ^ 2 / 2))) := by
  obtain ⟨B₀, hB₀, h⟩ := exists_waveMass_low_unif 𝓛 m K
  refine ⟨B₀, hB₀, fun ν _ hm hν θ hθ hθ1 I _ q z hq hq1 T hT ρ hρ hTρ c b σ hσ => ?_⟩
  refine h ν hm hν T hT ρ hρ hTρ _ _ ((measurable_arrayFreq 𝓛 T).add_const b) (measurable_corrAmp 𝓛 hθ _ c b) _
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

/-- the correction with all its derivatives costs `e^{σ + σ²/2}`, uniformly in the measure -/
theorem exists_bandCorr_unif (m K : ℝ) :
    ∃ B₀ > 0, ∀ (ν : Measure V) [IsFiniteMeasure ν], ν.real univ ≤ m → ν (Metric.closedBall 0 K)ᶜ = 0 → 
      ∀ (θ : V → ℂ), Measurable θ → (∀ x, ‖θ x‖ ≤ 1) →
      ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (F : Finset V) (c : V → ℂ) (B : V → V) (σ : ℝ),
        (∀ l ∈ F, ρ + K + ‖B l‖ ≤ σ) →
        AnalyticOnNhd ℝ (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) univ ∧
        ∀ (n : ℕ) (w : V), ‖iteratedFDeriv ℝ n (bandCorr 𝓛 ν T q z θ (level 𝓛 T ρ) F c B) w‖ ≤
          n ! * (B₀ * (T * ρ) ^ Module.finrank ℝ V * Real.exp (σ + σ ^ 2 / 2) * ∑ l ∈ F, ‖c l‖) := by
  obtain ⟨B₀, hB₀, h⟩ := exists_corrAmp_unif 𝓛 m K
  refine ⟨B₀, hB₀, fun ν _ hm hν θ hθ hθ1 I _ q z hq hq1 T hT ρ hρ hTρ F c B σ hσ => ?_⟩
  have h1 := fun l hl => h ν hm hν θ hθ hθ1 I q z hq hq1 T hT ρ hρ hTρ (c l) (B l) σ (hσ l hl)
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
end SGF
