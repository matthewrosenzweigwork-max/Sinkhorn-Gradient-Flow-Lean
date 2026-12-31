module
public import SinkhornGradientFlow.Background.CutRowAux
public import SinkhornGradientFlow.Background.CutFourier

/-! # The inverse heat transform of the added term

Manuscript, l. 6453-6466 (N140): the bracket `Ψ_X P_t(A⁻¹ · / a)` has its frequencies in the ball of radius `u_* / a` and total variation at most
`C a^{-C} t^{-J}`, and it has exactly one inverse heat transform. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- `P_t(A⁻¹ · / a)` has its frequencies in the ball of radius `√n₀ / (α_- a)` -/
theorem hasBand_scaled_poly (hα : ∀ i, 0 < D.α i ∧ D.α i < 1) (hd : 0 < d) {S a : ℝ} (ha : 0 < a) {P : E d → ℝ} (hP : IsTrigPoly D.𝓛 D.n₀ S P) :
    HasBand (√D.n₀ / (⨅ i, D.α i) / a) S fun y => P (a⁻¹ • dg (fun i => (D.α i)⁻¹) y) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, h0⟩ := exists_eq_ciInf_of_finite (f := D.α)
  have hm : 0 < ⨅ i, D.α i := h0 ▸ (hα i₀).1
  refine Cut.hasBand_trigPoly hP (B' := fun l => a⁻¹ • dg (fun i => (D.α i)⁻¹) l) (fun l y => ?_) fun l hl => ?_
  · rw [real_inner_smul_right, real_inner_smul_left, inner_dg]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_dg_le (a := fun i => (D.α i)⁻¹) (M := (⨅ i, D.α i)⁻¹) (by positivity) (fun i => by
      rw [abs_of_pos (inv_pos.2 (hα i).1)]
      exact inv_anti₀ hm (ciInf_le (Finite.bddBelow_range _) i)) l
    have h2 : ‖l‖ ≤ √D.n₀ := Real.le_sqrt_of_sq_le hl
    calc _ ≤ a⁻¹ * ((⨅ i, D.α i)⁻¹ * √D.n₀) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- the cutoff `Ψ_X`, with one constant -/
theorem exists_band_Ψ (hD : D.OK) (hχ : IsSymbol χ (D.δ / 2) D.δ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ ∀ X, D.IsMotion a X →
    HasBand (D.δ / a) (C * a⁻¹ ^ d) (D.Ψ χ a X) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  obtain ⟨C, a₀, hC, ha₀, -, h⟩ := Cut.hasBand_cutoff (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hχ hD.δ_pos K
  obtain ⟨M, hM, hm⟩ := hD.exists_ret_mass_pow
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  refine ⟨C * (ν.real univ + 1) * M, by positivity, ?_⟩
  filter_upwards [hW, hm, eventually_small ha₀] with a ⟨ha, ha1, _, h2, h3⟩ h4 h5
  refine ⟨ha, ha1, fun X hX => ?_⟩
  refine (h a ha h5.2 ν θ D.u hu (D.wt (D.t a)) X (hD.finite_ret ha).toFinset h2 (h3 X hX) (hD.isMotion_off ha hX)).mono le_rfl ?_
  have h6 := h4 ha
  have h7 : 0 ≤ ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j := Finset.sum_nonneg fun j _ => hD.mass_nonneg ha.le j
  have h8 : 0 ≤ 1 + ∑ j ∈ (hD.finite_ret ha).toFinset, D.mass a j := add_nonneg zero_le_one h7
  calc _ ≤ C * (ν.real univ + 1) * (M * a⁻¹ ^ d) := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) h6 h8 (by positivity)
    _ = _ := by ring

/-- **N140, l. 6453–6466**: the Fourier bound of the bracket, and the existence, the bound and the uniqueness of the inverse heat transform of the
added term -/
theorem inverse_heat (hD : D.OK) (hd : 0 < d) (hχ : IsSymbol χ (D.δ / 2) D.δ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    HasBand (D.us / a) (C * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J) (D.bracket χ a X) ∧ ∃! e : E d → ℝ, D.IsInverse χ a X e ∧
      HasBand (D.us / a) (C * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) e := by
  obtain ⟨C, hC, h⟩ := exists_band_Ψ hD hχ
  have hC' := hD.C_pos
  refine ⟨C * D.C + d, ?_⟩
  filter_upwards [h, hD.interp_t] with a ⟨ha, ha1, h1⟩ h2 X hX
  have ht := D.t_pos a
  have h3 : HasBand (D.us / a) ((C * D.C + d) * a⁻¹ ^ (C * D.C + d) * (D.t a)⁻¹ ^ D.J) (D.bracket χ a X) := by
    refine ((h1 X hX).mul (hasBand_scaled_poly hD.α_mem hd ha h2.1) (by positivity) (by positivity)).mono ?_ ?_
    · rw [Data.us, add_div, add_comm]
    · have h4 : C * D.C * a⁻¹ ^ d ≤ (C * D.C + d) * a⁻¹ ^ (C * D.C + d) :=
        coeff_exp_le_nat (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith [mul_pos hC hC']) ha ha1
      calc _ = C * D.C * a⁻¹ ^ d * (D.t a)⁻¹ ^ D.J := by ring
        _ ≤ _ := by gcongr
  refine ⟨h3, ?_⟩
  obtain ⟨e, h5, h6, h7⟩ := h3.exists_inverse (by positivity)
  have e1 : (D.us / a) ^ 2 / 2 = D.us ^ 2 / (2 * a ^ 2) := by rw [div_pow, div_div, mul_comm]
  rw [e1] at h5
  exact ⟨e, ⟨⟨⟨_, _, h5⟩, h6⟩, h5⟩, fun e' he' => h7 e' he'.1.1 he'.1.2⟩
end SGF.Arr
