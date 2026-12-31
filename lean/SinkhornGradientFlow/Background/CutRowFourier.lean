module
public import SinkhornGradientFlow.Background.CutRowInverse
public import SinkhornGradientFlow.Background.CutHigh

/-! # The cutoff `Ψ_X` and the finite Fourier measures

Manuscript, l. 6425-6453 (N140): the cutoff of `ρ_X` is close to `ρ_X` with all derivatives; `T_a μ_X` and `Ψ_X` are Fourier transforms of finite
measures of compact support, with polynomial bounds and continuous in the motions; the total variation of the change of the array. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- **l. 6427–6432** -/
theorem cutoff_heat_array (hD : D.OK) (hχ : IsSymbol χ (D.δ / 2) D.δ) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => D.Ψ χ a X y - D.ρ a X y) y‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hδ := hD.δ_pos
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  obtain ⟨C, a₀, hC, ha₀, -, h⟩ := Cut.cutoff_frequency (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hχ (τ := 2 / 5 * D.δ) (by positivity) (by linarith) j
  refine ⟨C * ν.real univ, ?_⟩
  filter_upwards [hW, eventually_small ha₀] with a ⟨ha, ha1, _, hw, hXa⟩ ⟨_, h2⟩ X hX i hi y
  refine (h a ha h2 D.u (ν.real univ) (hu.hasBand.contDiff (n := 0)).continuous.measurable hu.abs_le (D.wt (D.t a)) X hw (hXa X hX) i hi y).trans ?_
  have h3 : Real.exp (-((2 / 5 * D.δ) ^ 2 / (2 * a ^ 2))) ≤ Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ D.δ ^ 2 * a ^ 2 by positivity]
  exact mul_le_mul (coeff_le (by positivity) le_rfl ha ha1) h3 (Real.exp_pos _).le (by positivity)

/-- **l. 6433–6446**: `T_a μ_X` and `Ψ_X` are Fourier transforms of finite measures of compact support, with polynomial bounds, and these depend
continuously in total variation on the motions -/
theorem finite_fourier_measures (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (hχ : IsSymbol χ (D.δ / 2) D.δ) :
    (∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → HasBand (D.θ₂ / a) (C * a⁻¹ ^ C) (D.Tμ ϑ a X) ∧ HasBand (D.δ / a) (C * a⁻¹ ^ C) (D.Ψ χ a X)) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ η : ℝ, 0 < η → ∃ ζ : ℝ, 0 < ζ ∧ ∀ X', D.IsMotion a X' → (∀ j, ‖X' j - X j‖ ≤ ζ) →
        HasBand (D.θ₂ / a) η (fun y => D.Tμ ϑ a X' y - D.Tμ ϑ a X y) ∧ HasBand (D.δ / a) η (fun y => D.Ψ χ a X' y - D.Ψ χ a X y) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  constructor
  · obtain ⟨C₁, hC₁, h1⟩ := Cut.hasBand_smooth (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hϑ hD.θ₂_pos
    obtain ⟨C₂, hC₂, h2⟩ := exists_band_Ψ hD hχ
    obtain ⟨M, hM, hm⟩ := hD.exists_ret_mass_pow
    have hM0 : 0 ≤ C₁ * M := by positivity
    have hdd : (0 : ℝ) ≤ ((d + d : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨C₁ * M + C₂ + ((d + d : ℕ) : ℝ), ?_⟩
    filter_upwards [hW, h2, hm] with a ⟨ha, ha1, _, hw, hXa⟩ ⟨_, _, h3⟩ h4 X hX
    have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
    have h5 := h4 ha
    set Q := ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => hD.mass_nonneg ha.le j
    refine ⟨(h1 a ha ha1 (D.wt (D.t a)) X (hD.finite_ret ha).toFinset hw (hD.isMotion_off ha hX)).mono le_rfl ?_, (h3 X hX).mono le_rfl ?_⟩
    · refine le_trans ?_ (coeff_exp_le_nat (n := d + d) hM0 (by linarith) (by linarith) ha ha1)
      have h6 : 1 + a⁻¹ ^ d * Q ≤ a⁻¹ ^ d * (M * a⁻¹ ^ d) := by
        have h7 : 1 ≤ a⁻¹ ^ d := one_le_pow₀ hai
        calc _ ≤ a⁻¹ ^ d * (1 + Q) := by rw [mul_add, mul_one]; linarith
          _ ≤ _ := by gcongr
      calc _ ≤ C₁ * (a⁻¹ ^ d * (M * a⁻¹ ^ d)) := mul_le_mul_of_nonneg_left h6 hC₁.le
        _ = _ := by rw [pow_add]; ring
    · refine coeff_exp_le_nat (n := d) hC₂.le (by linarith) ?_ ha ha1
      have : (d : ℝ) ≤ ((d + d : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
      linarith
  · obtain ⟨C₁, hC₁, h1⟩ := Cut.hasBand_motion (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hϑ hD.θ₂_pos K
    obtain ⟨C₂, hC₂, h2⟩ := Cut.hasBand_motion (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hχ hD.δ_pos K
    filter_upwards [hW] with a ⟨ha, ha1, _, hw, hXa⟩ X hX η hη
    set Q := ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => hD.mass_nonneg ha.le j
    set A := C₁ * a⁻¹ ^ (d + 1) * Q
    set B := C₂ * a⁻¹ * ν.real univ * Q
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hζ : 0 < η / (A + B + 1) := by positivity
    have h3 : (A + B) * (η / (A + B + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have h4 : 0 ≤ A * (η / (A + B + 1)) := by positivity
    have h5 : 0 ≤ B * (η / (A + B + 1)) := by positivity
    refine ⟨η / (A + B + 1), hζ, fun X' hX' hd => ⟨?_, ?_⟩⟩
    · refine (h1 a ha ha1 ν θ D.u hu (D.wt (D.t a)) X X' (hD.finite_ret ha).toFinset _ hw (hXa X hX) (hXa X' hX') (hD.isMotion_off ha hX)
        (hD.isMotion_off ha hX') hd).1.mono le_rfl ?_
      calc _ = A * (η / (A + B + 1)) := by simp only [A, hQ, D.mass_eq]; ring
        _ ≤ _ := by linarith
    · refine (h2 a ha ha1 ν θ D.u hu (D.wt (D.t a)) X X' (hD.finite_ret ha).toFinset _ hw (hXa X hX) (hXa X' hX') (hD.isMotion_off ha hX)
        (hD.isMotion_off ha hX') hd).2.mono le_rfl ?_
      calc _ = B * (η / (A + B + 1)) := by simp only [B, hQ, D.mass_eq]; ring
        _ ≤ _ := by linarith

/-- **N140, l. 6446–6453**: the total variation of `μ_X - μ⁰` and of `u(μ_X - μ⁰)`, tested with functions bounded by one; the sum is that of the
differences, and only the retained points contribute -/
theorem motion_total_variation (hD : D.OK) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ (U : ℝ), (∀ w, |D.u w| ≤ U) →
    ∀ f₁ f₂ : E d → ℝ, (∀ w, |f₁ w| ≤ 1) → (∀ w, |f₂ w| ≤ 1) →
      ∑' j, D.mass a j * (f₁ (D.pos a X j) - f₁ (D.pos a 0 j)) = D.SR a X f₁ - D.SR a 0 f₁ ∧
      (D.SR a X f₁ - D.SR a 0 f₁) + (D.SR a X (fun w => D.u w * f₂ w) - D.SR a 0 (fun w => D.u w * f₂ w)) ≤ 2 * (1 + U) * D.SR a 0 (fun _ => 1) ∧
      D.SR a 0 (fun _ => 1) ≤ C * (D.R a + 1) ^ d := by
  obtain ⟨C, -, h⟩ := hD.exists_ret_mass
  refine ⟨C, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with a h (ha : 0 < a) X hX U hU f₁ f₂ hf₁ hf₂
  refine ⟨?_, ?_, by simpa only [Data.SR, mul_one] using h⟩
  · rw [hD.SR_eq_sum ha, hD.SR_eq_sum ha, ← Finset.sum_sub_distrib, tsum_eq_sum (s := (hD.finite_ret ha).toFinset) fun j hj => ?_]
    · exact Finset.sum_congr rfl fun j _ => by ring
    · have h0 : D.pos a X j = D.pos a 0 j := by rw [Data.pos, Data.pos, hD.isMotion_off ha hX j hj]; rfl
      rw [h0]; ring
  · rw [hD.SR_eq_sum ha, hD.SR_eq_sum ha, hD.SR_eq_sum ha, hD.SR_eq_sum ha, hD.SR_eq_sum ha, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hm := hD.mass_nonneg ha.le j
    have h2 : ∀ w, |D.u w * f₂ w| ≤ U := fun w => by
      rw [abs_mul]; exact (mul_le_mul (hU w) (hf₂ w) (abs_nonneg _) ((abs_nonneg _).trans (hU w))).trans_eq (mul_one _)
    have h3 := (abs_le.1 (hf₁ (D.pos a X j))).2
    have h4 := (abs_le.1 (hf₁ (D.pos a 0 j))).1
    have h5 := (abs_le.1 (h2 (D.pos a X j))).2
    have h6 := (abs_le.1 (h2 (D.pos a 0 j))).1
    calc _ = D.mass a j * ((f₁ (D.pos a X j) - f₁ (D.pos a 0 j)) + (D.u (D.pos a X j) * f₂ (D.pos a X j) - D.u (D.pos a 0 j) * f₂ (D.pos a 0 j))) := by ring
      _ ≤ D.mass a j * (2 * (1 + U)) := by gcongr; linarith
      _ = _ := by ring
end SGF.Arr
