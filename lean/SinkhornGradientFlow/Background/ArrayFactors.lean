module
public import SinkhornGradientFlow.Background.ArrayBounds

/-! # The band-limited factors of a periodic array

Support for Proposition 5.5 (manuscript, Section 5.4, from line 6340). `bandU A` is `u` times the part of the array with
frequency index in `A`, and `bandH A` is its Gaussian convolution. We compare them with `u`, with `H u` and with the heat
integral of the whole array, together with all derivatives. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V)

/-- `u` times the frequencies in `A` of the array -/
def bandU (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut A (arrayAmp 𝓛 T q z θ))

/-- the Gaussian convolution of `bandU` -/
def bandH (ν : Measure V) (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (A : Set (ZLattice.dual 𝓛)) : V → ℝ :=
  rwave (Measure.count.prod ν) (arrayFreq 𝓛 T)
    (fun p => bandCut A (arrayAmp 𝓛 T q z θ) p * gauss (arrayFreq 𝓛 T p))

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ} {T : ℝ} {q : I → ℝ}
  {z : I → V} {θ : V → ℂ}

theorem norm_arrayAmp_le (hθ1 : ∀ x, ‖θ x‖ ≤ 1) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (p : ZLattice.dual 𝓛 × V) : ‖arrayAmp 𝓛 T q z θ p‖ ≤ 1 := by
  rw [arrayAmp, norm_mul]
  exact mul_le_one₀ (norm_coef_le hq hq1 z _) (norm_nonneg _) (hθ1 _)

theorem coef_zero (hq1 : ∑ i, q i = 1) (z : I → V) : coef q z 0 = 1 := by
  simp [coef, ← ofReal_sum, hq1]

theorem norm_arrayFreq_le {ρ : ℝ} {m : ZLattice.dual 𝓛} (hm : m ∈ level 𝓛 T ρ) {η : V} (hη : ‖η‖ ≤ K) :
    ‖arrayFreq 𝓛 T (m, η)‖ ≤ ρ + K := (norm_add_le _ _).trans (add_le_add hm hη)

theorem zero_mem_level {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : ZLattice.dual 𝓛) ∈ level 𝓛 T ρ := by
  simpa [level, freqOf] using hρ

open scoped Classical in
/-- the frequency zero of the array carries `u` itself -/
theorem bandU_zero (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {u : V → ℝ}
    (hu : ∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    bandU 𝓛 ν T q z θ {0} = u := by
  funext w
  have hm := measurable_bandCut {(0 : ZLattice.dual 𝓛)} (measurable_arrayAmp 𝓛 T q z hθ)
  have hb : Summable fun m : ZLattice.dual 𝓛 => if m = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq (0 : ZLattice.dual 𝓛) (1 : ℝ)).summable
  have hC : Integrable (bandCut {(0 : ZLattice.dual 𝓛)} (arrayAmp 𝓛 T q z θ)) (Measure.count.prod ν) :=
    (integrable_count_prod hν hm.aestronglyMeasurable hb fun m η _ => by
      by_cases h : m = 0
      · rw [ite_eq_left h]; exact (norm_bandCut_le _ _ _).trans (norm_arrayAmp_le 𝓛 hθ1 hq hq1 _)
      · rw [ite_eq_right h, bandCut_of_notMem _ (by simpa using h), norm_zero]).1
  have hI := integrable_wave_integrand (measurable_arrayFreq 𝓛 T).aestronglyMeasurable hC w
  have h0 : ∀ m : ZLattice.dual 𝓛, m ≠ 0 → ∀ η, bandCut {(0 : ZLattice.dual 𝓛)} (arrayAmp 𝓛 T q z θ) (m, η) = 0 :=
    fun m hm η => bandCut_of_notMem _ (by simpa using hm)
  have h1 : wave (Measure.count.prod ν) (arrayFreq 𝓛 T) (bandCut {(0 : ZLattice.dual 𝓛)} (arrayAmp 𝓛 T q z θ)) w = u w := by
    rw [wave, integral_prod _ hI, integral_count_eq_tsum, tsum_eq_single (0 : ZLattice.dual 𝓛), hu]
    · congr 1; funext η
      rw [bandCut_of_mem _ (by simp), arrayAmp, arrayFreq]
      simp [freqOf, coef_zero hq1]
    · intro m hm; simp [h0 m hm]
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      simp [h0 m (by simpa using hm)]
  rw [bandU, rwave, h1, ofReal_re]

/-- integrability of the band-limited amplitudes, with and without the Gaussian factor -/
theorem integrable_band (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (hTρ : 1 ≤ T * ρ)
    {A : Set (ZLattice.dual 𝓛)} (hA : A ⊆ level 𝓛 T ρ) :
    Integrable (fun p => Real.exp ‖arrayFreq 𝓛 T p‖ * ‖bandCut A (arrayAmp 𝓛 T q z θ) p‖) (Measure.count.prod ν) ∧
    Integrable (fun p => Real.exp ‖arrayFreq 𝓛 T p‖ * ‖bandCut A (arrayAmp 𝓛 T q z θ) p * gauss (arrayFreq 𝓛 T p)‖)
      (Measure.count.prod ν) := by
  obtain ⟨B, -, h⟩ := exists_waveMass_low_le 𝓛 hν
  have hm := measurable_bandCut A (measurable_arrayAmp 𝓛 T q z hθ)
  have h1 := (h T hT ρ hρ hTρ (arrayFreq 𝓛 T) _ (measurable_arrayFreq 𝓛 T) hm 1 zero_le_one (ρ + K)
    (fun m hm η _ => bandCut_of_notMem _ fun h => hm (hA h)) fun m hm η hη => ⟨norm_arrayFreq_le 𝓛 hm hη,
      (norm_bandCut_le _ _ _).trans (norm_arrayAmp_le 𝓛 hθ1 hq hq1 _)⟩).1
  refine ⟨h1, h1.mono' ?_ (ae_of_all _ fun p => ?_)⟩
  · have hS := measurable_arrayFreq 𝓛 T
    have hg : Measurable fun p => gauss (arrayFreq 𝓛 T p) := continuous_gauss.measurable.comp hS
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_real, Real.norm_of_nonneg (gauss_pos _).le]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (gauss_le_one _)

theorem measurable_mul_gauss {C : ZLattice.dual 𝓛 × V → ℂ} (hC : Measurable C) (T : ℝ) :
    Measurable fun p => C p * gauss (arrayFreq 𝓛 T p) := by
  have hg : Measurable fun p => gauss (arrayFreq 𝓛 T p) := continuous_gauss.measurable.comp (measurable_arrayFreq 𝓛 T)
  fun_prop

/-- Gaussian convolution of `u` times a band-limited array -/
theorem heat_bandU (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (hTρ : 1 ≤ T * ρ)
    {A : Set (ZLattice.dual 𝓛)} (hA : A ⊆ level 𝓛 T ρ) (y : V) :
    heat 1 (bandU 𝓛 ν T q z θ A) y = bandH 𝓛 ν T q z θ A y :=
  heat_rwave (measurable_arrayFreq 𝓛 T) (integrable_of_exp (measurable_bandCut A
    (measurable_arrayAmp 𝓛 T q z hθ)).aestronglyMeasurable (integrable_band 𝓛 hν hθ hθ1 hq hq1 hT hρ hTρ hA).1) y

theorem bandCut_sub {Γ : Type} {A B : Set Γ} (hAB : A ⊆ B) (C : Γ × V → ℂ) (p : Γ × V) :
    bandCut B C p - bandCut A C p = bandCut (B \ A) C p := by
  by_cases h : p.1 ∈ A
  · have hn : p.1 ∉ B \ A := fun h' => h'.2 h
    rw [bandCut_of_mem C (hAB h), bandCut_of_mem C h, bandCut_of_notMem C hn, sub_self]
  · by_cases h' : p.1 ∈ B
    · have hn : p.1 ∈ B \ A := ⟨h', h⟩
      rw [bandCut_of_mem C h', bandCut_of_notMem C h, bandCut_of_mem C hn, sub_zero]
    · have hn : p.1 ∉ B \ A := fun h'' => h' h''.1
      rw [bandCut_of_notMem C h', bandCut_of_notMem C h, bandCut_of_notMem C hn, sub_zero]

/-- the low frequencies of the array other than zero change `u` and `H u` by little, with all derivatives -/
theorem exists_band_sub_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    {u : V → ℝ} (hu : ∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν) :
    ∃ B > 0, ∀ (I : Type) [Fintype I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∀ T > 0, ∀ ρ > 0, 1 ≤ T * ρ → ∀ τ ≥ 0, (∀ m ∈ level 𝓛 T ρ, m ≠ 0 → ‖coef q z (freqOf T (m : V))‖ ≤ τ) →
      ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => bandU 𝓛 ν T q z θ (level 𝓛 T ρ) y - u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) ∧
        ‖iteratedFDeriv ℝ n (fun y => bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y - heat 1 u y) y‖ ≤
          n ! * (B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp (ρ + K) * τ)) := by
  obtain ⟨B, hB, h⟩ := exists_waveMass_low_le 𝓛 hν
  refine ⟨B, hB, fun I _ q z hq hq1 T hT ρ hρ hTρ τ hτ hco n y => ?_⟩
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
  · have h1 := h T hT ρ hρ hTρ (arrayFreq 𝓛 T) _ hS hmd τ hτ (ρ + K) hout fun m hm η hη =>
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
    have h1 := h T hT ρ hρ hTρ (arrayFreq 𝓛 T) _ hS hmdg τ hτ (ρ + K)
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

/-- the heat integral of `u` times the whole array differs from its band-limited part by `e^{-κ²ρ²/2}` -/
theorem exists_array_sub_bandH_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hK : 0 ≤ K) (hθ : Measurable θ)
    (hθ1 : ∀ x, ‖θ x‖ ≤ 1) {u : V → ℝ} (hu : ∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν)
    {κ : ℝ} (hκ : κ ^ 2 < 1) :
    ∃ B > 0, ∀ (I : Type) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] (q : I → ℝ) (z : I → V),
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∀ T ≥ 1, ∀ ρ > 0, 1 ≤ T * ρ → ∀ (n : ℕ) (y : V),
        ‖iteratedFDeriv ℝ n (fun y => gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y -
          bandH 𝓛 ν T q z θ (level 𝓛 T ρ) y) y‖ ≤
          n ! * (B * T ^ Module.finrank ℝ V * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2))) := by
  obtain ⟨B, hB, h⟩ := exists_waveMass_high_le 𝓛 hν hK hκ
  refine ⟨B, hB, fun I _ _ _ q z hq hq1 T hT ρ hρ hTρ n y => ?_⟩
  have hT0 : 0 < T := by linarith
  set A := level 𝓛 T ρ
  set C := arrayAmp 𝓛 T q z θ
  have hCm : Measurable C := measurable_arrayAmp 𝓛 T q z hθ
  have hC1 : ∀ p, ‖C p‖ ≤ 1 := norm_arrayAmp_le 𝓛 hθ1 hq hq1
  have hS := measurable_arrayFreq 𝓛 T
  have hmA := measurable_bandCut A hCm
  have hmc := measurable_bandCut Aᶜ hCm
  have hiA := integrable_band (z := z) 𝓛 hν hθ hθ1 hq hq1 hT0 hρ hTρ (subset_refl A)
  have h1 := h T hT ρ hρ.le _ hmc (fun p => (norm_bandCut_le _ _ _).trans (hC1 p)) fun m hm η =>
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
end SGF
