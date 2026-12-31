module
public import SinkhornGradientFlow.Background.ArrayFourier

/-! # The two Fourier estimates for a periodic array

Support for Proposition 5.5 (manuscript, Section 5.4, "Two Fourier estimates", from line 6340), with sharp cutoffs. The
frequencies above `ρ` contribute at most `C T^d e^{-κ²ρ²/2}` to the heat integral, for every `κ < 1` and uniformly in the
array. Finitely many frequencies below `ρ` with coefficients at most `τ` contribute at most `C (Tρ)^d e^σ τ`. These are
the forms of (eq:high) and (eq:low) used here; they are not the displays of the text. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- the exponential moment of the amplitudes; it bounds every derivative of the superposition -/
def waveMass {Ω : Type} [MeasurableSpace Ω] (M : Measure Ω) (S : Ω → V) (C : Ω → ℂ) : ℝ :=
  ∫ ω, Real.exp ‖S ω‖ * ‖C ω‖ ∂M

theorem norm_iteratedFDeriv_rwave_le_waveMass {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → V} {C : Ω → ℂ}
    (hS : AEStronglyMeasurable S M) (hC : AEStronglyMeasurable C M)
    (h : Integrable (fun ω => Real.exp ‖S ω‖ * ‖C ω‖) M) (n : ℕ) (y : V) :
    ‖iteratedFDeriv ℝ n (rwave M S C) y‖ ≤ n ! * waveMass M S C := by
  refine (norm_iteratedFDeriv_rwave_le hS hC h n y).trans ?_
  rw [waveMass, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) (h.const_mul _) (ae_of_all _ fun ω => ?_)
  have := Real.pow_div_factorial_le_exp ‖S ω‖ (norm_nonneg _) n
  rw [div_le_iff₀ (by positivity)] at this
  calc ‖S ω‖ ^ n * ‖C ω‖ ≤ Real.exp ‖S ω‖ * n ! * ‖C ω‖ := by gcongr
    _ = _ := by ring

/-- the frequencies of the array up to `ρ` -/
def level (𝓛 : Submodule ℤ V) (T ρ : ℝ) : Set (ZLattice.dual 𝓛) := {m | ‖freqOf T (m : V)‖ ≤ ρ}

/-- keep only the amplitudes with first index in `A` -/
def bandCut {Γ : Type} (A : Set Γ) (C : Γ × V → ℂ) : Γ × V → ℂ := (Prod.fst ⁻¹' A).indicator C

theorem bandCut_of_mem {Γ : Type} {A : Set Γ} (C : Γ × V → ℂ) {p : Γ × V} (h : p.1 ∈ A) : bandCut A C p = C p :=
  Set.indicator_of_mem (s := Prod.fst ⁻¹' A) h C

theorem bandCut_of_notMem {Γ : Type} {A : Set Γ} (C : Γ × V → ℂ) {p : Γ × V} (h : p.1 ∉ A) : bandCut A C p = 0 :=
  Set.indicator_of_notMem (s := Prod.fst ⁻¹' A) h C

theorem norm_bandCut_le {Γ : Type} (A : Set Γ) (C : Γ × V → ℂ) (p : Γ × V) : ‖bandCut A C p‖ ≤ ‖C p‖ :=
  _root_.norm_indicator_le_norm_self _ _

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem measurable_bandCut {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ] (A : Set Γ)
    {C : Γ × V → ℂ} (hC : Measurable C) : Measurable (bandCut A C) :=
  hC.indicator (measurable_fst A.to_countable.measurableSet)

variable (𝓛 : Submodule ℤ V) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {ν : Measure V} [IsFiniteMeasure ν] {K : ℝ}

/-- the part of the heat integral above the frequency `ρ` (the form of (eq:high) used here) -/
theorem exists_waveMass_high_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) (hK : 0 ≤ K) {κ : ℝ} (hκ : κ ^ 2 < 1) :
    ∃ B > 0, ∀ T ≥ (1 : ℝ), ∀ ρ ≥ (0 : ℝ), ∀ C : ZLattice.dual 𝓛 × V → ℂ, Measurable C → (∀ p, ‖C p‖ ≤ 1) →
      (∀ m ∈ level 𝓛 T ρ, ∀ η, C (m, η) = 0) →
      Integrable (fun p => Real.exp ‖arrayFreq 𝓛 T p‖ * ‖C p * gauss (arrayFreq 𝓛 T p)‖) (Measure.count.prod ν) ∧
      waveMass (Measure.count.prod ν) (arrayFreq 𝓛 T) (fun p => C p * gauss (arrayFreq 𝓛 T p)) ≤
        B * T ^ Module.finrank ℝ V * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2)) := by
  obtain ⟨B₁, hB₁, c, hc, h1⟩ := exists_exp_mul_gauss_shift_le (V := V) hκ hK
  obtain ⟨B₂, hB₂, h2⟩ := exists_tsum_scaled_le (ZLattice.dual 𝓛) hc
  refine ⟨B₁ * B₂ * (ν.real univ + 1), by positivity, fun T hT ρ hρ C hC hC1 hCρ => ?_⟩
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
  calc _ ≤ B₁ * Real.exp (-(κ ^ 2 * ρ ^ 2 / 2)) * (B₂ * T ^ Module.finrank ℝ V) * (ν.real univ + 1) := by
        gcongr
        · exact h2 T hT
        · linarith
    _ = _ := by ring

/-- finitely many low frequencies with small amplitudes (the form of (eq:low) used here) -/
theorem exists_waveMass_low_le (hν : ν (Metric.closedBall 0 K)ᶜ = 0) :
    ∃ B > 0, ∀ T > (0 : ℝ), ∀ ρ > (0 : ℝ), 1 ≤ T * ρ → ∀ (S : ZLattice.dual 𝓛 × V → V) (C : ZLattice.dual 𝓛 × V → ℂ),
      Measurable S → Measurable C → ∀ τ ≥ 0, ∀ σ,
      (∀ m ∉ level 𝓛 T ρ, ∀ η, ‖η‖ ≤ K → C (m, η) = 0) →
      (∀ m ∈ level 𝓛 T ρ, ∀ η, ‖η‖ ≤ K → ‖S (m, η)‖ ≤ σ ∧ ‖C (m, η)‖ ≤ τ) →
      Integrable (fun p => Real.exp ‖S p‖ * ‖C p‖) (Measure.count.prod ν) ∧
      waveMass (Measure.count.prod ν) S C ≤ B * (T * ρ) ^ Module.finrank ℝ V * (Real.exp σ * τ) := by
  obtain ⟨B₂, hB₂, h2⟩ := exists_tsum_scaled_le (ZLattice.dual 𝓛) (c := 1) one_pos
  refine ⟨Real.exp 1 * B₂ * (ν.real univ + 1), by positivity, fun T hT0 ρ hρ hTρ S C hS hC τ hτ σ hC0 hCτ => ?_⟩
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
  calc _ ≤ Real.exp 1 * (Real.exp σ * τ) * (B₂ * (T * ρ) ^ Module.finrank ℝ V) * (ν.real univ + 1) := by
        gcongr
        · exact h2 _ hTρ
        · linarith
    _ = _ := by ring
end SGF
