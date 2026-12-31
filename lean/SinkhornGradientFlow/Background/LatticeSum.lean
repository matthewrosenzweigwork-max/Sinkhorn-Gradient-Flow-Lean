module
public import SinkhornGradientFlow.Background.Kernel

/-! # Gaussian sums over lattices with explicit growth

Support for Proposition 5.5 (manuscript, Section 5.4, "Two Fourier estimates", from line 6340). Sums over the
frequencies `(2π/T) 𝓛^∨` grow at most like `T^d`, and the frequencies above a level `ρ` cost `e^{-κ²ρ²/2}` for every
`κ < 1`, also after a shift by a bounded vector. -/

@[expose] public section
open MeasureTheory Filter Topology Set TauCeti ZLattice
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Gaussian decay is not lost by a bounded shift, up to any factor below one in the exponent -/
theorem exists_exp_mul_gauss_shift_le {κ K : ℝ} (hκ : κ ^ 2 < 1) (hK : 0 ≤ K) : ∃ C > 0, ∃ c > 0, ∀ k η : V,
    ‖η‖ ≤ K → Real.exp ‖k + η‖ * gauss (k + η) ≤ C * Real.exp (-((κ ^ 2 / 2 + c) * ‖k‖ ^ 2)) := by
  set q := κ ^ 2 / 2 + (1 - κ ^ 2) / 4 with hq
  have hq0 : 0 < q := by nlinarith [sq_nonneg κ]
  have hq1 : 0 < 1 / 2 - q := by nlinarith
  refine ⟨Real.exp ((1 + 2 * q * K) ^ 2 / (4 * (1 / 2 - q)) + q * K ^ 2), Real.exp_pos _, (1 - κ ^ 2) / 4,
    by linarith, fun k η hη => ?_⟩
  unfold gauss
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x := ‖k + η‖
  have hx : 0 ≤ x := norm_nonneg _
  have h1 : ‖k‖ ≤ x + K := by
    have := norm_sub_le (k + η) η
    rw [add_sub_cancel_right] at this; linarith
  have h2 : ‖k‖ ^ 2 ≤ (x + K) ^ 2 := by gcongr
  have h3 : (1 + 2 * q * K) * x - (1 / 2 - q) * x ^ 2 ≤ (1 + 2 * q * K) ^ 2 / (4 * (1 / 2 - q)) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (1 + 2 * q * K - 2 * (1 / 2 - q) * x)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hq0.le]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem gaussianSum_eq_scaled {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (u : V) :
    gaussianSum Λ (T / √(4 * π * c)) u = ∑' m : Λ, Real.exp (-(c * ‖(2 * π / T) • (u + (m : V))‖ ^ 2)) := by
  rw [gaussianSum_def]
  refine tsum_congr fun m => ?_
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow, div_pow, Real.sq_sqrt (by positivity)]
  congr 1; field_simp; ring

theorem summable_scaled {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (u : V) :
    Summable fun m : Λ => Real.exp (-(c * ‖(2 * π / T) • (u + (m : V))‖ ^ 2)) := by
  have h := (hasSum_gaussianSum Λ (s := T / √(4 * π * c)) (by positivity) u).summable
  refine h.congr fun m => ?_
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow, div_pow, Real.sq_sqrt (by positivity)]
  congr 1; field_simp; ring

/-- the Gaussian sum over the frequencies `(2π/T) Λ` grows at most like `T^d` -/
theorem exists_tsum_scaled_le {c : ℝ} (hc : 0 < c) : ∃ C > 0, ∀ T ≥ (1 : ℝ),
    ∑' m : Λ, Real.exp (-(c * ‖(2 * π / T) • (m : V)‖ ^ 2)) ≤ C * T ^ Module.finrank ℝ V := by
  set s₁ := √(4 * π * c) with hs₁
  have hs : 0 < s₁ := by positivity
  have hcv := ZLattice.covolume_pos Λ
  have h1 : 0 < gaussianSum (ZLattice.dual Λ) s₁ 0 := zero_lt_one.trans_le (one_le_gaussianSum_zero _ hs.ne')
  refine ⟨(ZLattice.covolume Λ)⁻¹ * (1 / s₁) ^ Module.finrank ℝ V * gaussianSum (ZLattice.dual Λ) s₁ 0,
    by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have h2 := gaussianSum_eq_scaled Λ hc hT0 0
  simp only [zero_add] at h2
  rw [← h2, gaussianSum_zero_eq Λ (by positivity)]
  have h3 : gaussianSum (ZLattice.dual Λ) (T / s₁)⁻¹ 0 ≤ gaussianSum (ZLattice.dual Λ) s₁ 0 := by
    refine gaussianSum_mono _ (by positivity) ?_ 0
    rw [inv_div]; exact div_le_self hs.le hT
  calc _ ≤ (ZLattice.covolume Λ)⁻¹ * (T / s₁) ^ Module.finrank ℝ V * gaussianSum (ZLattice.dual Λ) s₁ 0 := by gcongr
    _ = _ := by rw [div_eq_mul_one_div T, mul_pow]; ring

/-- the Gaussian sum over a translate of `T Λ` is bounded uniformly in the translate and in `T ≥ 1` -/
theorem exists_tsum_translate_le {c : ℝ} (hc : 0 < c) : ∃ C > 0, ∀ T ≥ (1 : ℝ), ∀ z : V,
    (Summable fun l : Λ => Real.exp (-(c * ‖z + T • (l : V)‖ ^ 2))) ∧
    ∑' l : Λ, Real.exp (-(c * ‖z + T • (l : V)‖ ^ 2)) ≤ C := by
  have hs : 0 < √(π / c) := by positivity
  have h1 : 0 < gaussianSum Λ √(π / c) 0 := zero_lt_one.trans_le (one_le_gaussianSum_zero _ hs.ne')
  refine ⟨_, h1, fun T hT z => ?_⟩
  have hT0 : 0 < T := by linarith
  have h2 : ∀ l : Λ, Real.exp (-(π / (√(π / c) / T) ^ 2) * ‖T⁻¹ • z + (l : V)‖ ^ 2) =
      Real.exp (-(c * ‖z + T • (l : V)‖ ^ 2)) := by
    intro l
    have : z + T • (l : V) = T • (T⁻¹ • z + (l : V)) := by rw [smul_add, smul_inv_smul₀ hT0.ne']
    rw [this, norm_smul, mul_pow, Real.norm_of_nonneg hT0.le, div_pow, Real.sq_sqrt (by positivity)]
    congr 1; field_simp
  have hst : 0 < √(π / c) / T := by positivity
  constructor
  · exact (hasSum_gaussianSum Λ hst.ne' (T⁻¹ • z)).summable.congr h2
  · rw [← tsum_congr h2, ← gaussianSum_def]
    exact (gaussianSum_le_gaussianSum_zero Λ hst _).trans
      (gaussianSum_mono Λ hst (div_le_self hs.le hT) 0)
end SGF
