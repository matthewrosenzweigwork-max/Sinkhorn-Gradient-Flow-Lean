module
public import SinkhornGradientFlow.Background.CutScale
import SinkhornGradientFlow.Background.CutSmooth
import SinkhornGradientFlow.Background.CutFourier
import SinkhornGradientFlow.Strip.Nonzero

/-! # N153: the Fourier mass of the motions, and the bands of the factors of the array

Manuscript, l. 7829-7838. The filtered array `T_a μ_X` has frequencies in `|ξ| ≤ θ₂/a`, and its change by the motions has Fourier mass
at most a power of `a⁻¹` times `r_a`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

theorem Data.OK.us_pos (hD : D.OK) : 0 < D.us := by
  have h : 0 ≤ ⨅ i, D.α i := Real.iInf_nonneg fun i => (hD.α_mem i).1.le
  have := hD.δ_pos
  unfold Data.us; positivity

theorem Data.OK.θ₀_pos (hD : D.OK) : 0 < D.θ₀ := hD.us_pos.trans hD.us_lt
theorem Data.OK.θ₁_pos (hD : D.OK) : 0 < D.θ₁ := hD.θ₀_pos.trans hD.θ₀_lt
theorem Data.OK.θ₂_pos (hD : D.OK) : 0 < D.θ₂ := hD.θ₁_pos.trans hD.θ₁_lt

/-- the factor `u` of the array as a function with a band -/
theorem Data.OK.exists_band (hD : D.OK) : ∃ K m U : ℝ, 0 ≤ K ∧ 0 ≤ m ∧ HasBand K m D.u ∧ 0 < U ∧ ∀ x, |D.u x| ≤ U := by
  obtain ⟨-, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  obtain ⟨-, ν, θ, K, h2, h3, h4, h5, h6⟩ := hD.factor
  have hK : ν (Metric.closedBall 0 |K|)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall (le_abs_self K))) h5
  exact ⟨|K|, ν.real univ, |U| + 1, abs_nonneg K, measureReal_nonneg, FactorRep.hasBand ⟨h2, h3, h4, abs_nonneg K, hK, h6⟩, by positivity,
    fun x => (hU x).trans ((le_abs_self U).trans (by linarith))⟩

theorem Data.OK.tsum_ret (hD : D.OK) {a : ℝ} (ha : 0 < a) : (∑' j : D.ret a, D.mass a j.1) = ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j := by
  have h := hD.SR_eq_sum ha 0 fun _ => 1
  simpa only [Data.SR, mul_one] using h

/-- `T_a μ_X` has a band `θ₂/a`, for every motion -/
theorem Data.OK.exists_band_smooth (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∃ m, 0 ≤ m ∧ HasBand (D.θ₂ / a) m (D.Tμ ϑ a X) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨C, hC, h⟩ := Cut.hasBand_smooth (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W hϑ hD.θ₂_pos
  filter_upwards [hsc] with a ⟨ha, ha1, _, _, hw, hXa⟩ X hX
  have h1 := h a ha ha1 (D.wt (D.t a)) X (hD.finite_ret ha).toFinset hw fun j hj => hX.2 j fun h => hj ((hD.finite_ret ha).mem_toFinset.2 h)
  have h2 : 0 ≤ ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j := Finset.sum_nonneg fun j _ => hD.mass_nonneg ha.le j
  have h3 : 0 ≤ a⁻¹ ^ d * ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j := by positivity
  exact ⟨_, mul_nonneg hC.le (add_nonneg zero_le_one h3), h1⟩

theorem rpow_inv_mono {a κ κ' : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (h : κ ≤ κ') : a⁻¹ ^ κ ≤ a⁻¹ ^ κ' :=
  Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ ha).2 ha1) h

/-- **l. 7837–7838**: the Fourier mass of the change after the multiplier `T_a` -/
theorem motion_mass (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    HasBand (D.θ₂ / a) (C * a⁻¹ ^ C * D.r a) fun y => D.Tμ ϑ a X y - D.Tμ ϑ a 0 y := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨K, m, U, hK, hm, hu, -, -⟩ := hD.exists_band
  obtain ⟨ν, θ, hν, -⟩ := hu.exists_factorRep hK hm
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨C₁, hC₁, h⟩ := Cut.hasBand_motion (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W hϑ hD.θ₂_pos K
  obtain ⟨C₂, hC₂, hmass⟩ := hD.exists_ret_mass
  have hB := hD.B₀_pos
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = C₁ * C₂ * (D.B₀ + 1) ^ d + ((d + 1 + d : ℕ) : ℝ) := ⟨_, rfl⟩
  have hp : 0 ≤ C₁ * C₂ * (D.B₀ + 1) ^ d := by positivity
  have hCa : C₁ * C₂ * (D.B₀ + 1) ^ d ≤ C := hC ▸ le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨C, ?_⟩
  filter_upwards [hsc, hmass] with a ⟨ha, ha1, _, _, hw, hXa⟩ hma X hX
  rw [hD.tsum_ret ha] at hma
  have hr := (D.r_pos a).le
  have hia : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have h1 := (h a ha ha1 ν θ D.u hν (D.wt (D.t a)) 0 X (hD.finite_ret ha).toFinset (D.r a) hw (fun j => by simpa using ha.le) (hXa X hX) (fun _ _ => rfl)
    (fun j hj => hX.2 j fun h => hj ((hD.finite_ret ha).mem_toFinset.2 h)) fun j => by simpa using hX.1 j).1
  refine h1.mono le_rfl ?_
  have h2 : D.R a + 1 ≤ (D.B₀ + 1) * a⁻¹ := by rw [Data.R, div_eq_mul_inv]; nlinarith
  have hR : 0 ≤ D.R a + 1 := by rw [Data.R]; positivity
  have h3 : a⁻¹ ^ (d + 1 + d) ≤ a⁻¹ ^ C := by
    rw [← Real.rpow_natCast]; exact rpow_inv_mono ha ha1 (by rw [hC]; linarith)
  calc C₁ * a⁻¹ ^ (d + 1) * D.r a * ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j
      ≤ C₁ * a⁻¹ ^ (d + 1) * D.r a * (C₂ * ((D.B₀ + 1) * a⁻¹) ^ d) := by
        refine mul_le_mul_of_nonneg_left (hma.trans ?_) (by positivity); gcongr
    _ = C₁ * C₂ * (D.B₀ + 1) ^ d * a⁻¹ ^ (d + 1 + d) * D.r a := by rw [mul_pow, pow_add _ (d + 1) d]; ring
    _ ≤ C * a⁻¹ ^ C * D.r a := mul_le_mul_of_nonneg_right (mul_le_mul hCa h3 (by positivity) (hp.trans hCa)) hr

end SGF.Arr
