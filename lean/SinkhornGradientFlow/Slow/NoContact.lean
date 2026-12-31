module

public import SinkhornGradientFlow.Slow.Approach
public import SinkhornGradientFlow.Slow.LateMain

/-! # Proposition C.11: there is no first contact (l. 17573–17582, 18203–18215 and 18326) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

/-- the bounds for a position near `F` -/
theorem near_F_bounds (Λ : D.Space) {H : Λ.Ω → ℝ} (mH : Measurable H) {R₁ L : ℝ} (h1 : R₁ ≤ 1 / 2) (h : ∀ᵐ w ∂Λ.P, |H w - Λ.F w| < R₁) (hL : 2 * ((∑ ij, |nodeF D.h D.S D.S' ij|) + 1) ≤ L) :
    (∀ᵐ w ∂Λ.P, |H w| ≤ 3 / 2 * L) ∧ eLpNorm H 400 Λ.P < ENNReal.ofReal (1 + D.top400) := by
  constructor
  · filter_upwards [h] with w hw
    have h3 : |Λ.F w| ≤ ∑ ij, |nodeF D.h D.S D.S' ij| := D.abs_F_le _
    have h4 := abs_nonneg (Λ.F w)
    calc |H w| = |(H w - Λ.F w) + Λ.F w| := by rw [sub_add_cancel]
      _ ≤ R₁ + ∑ ij, |nodeF D.h D.S D.S' ij| := (abs_add_le _ _).trans (add_le_add hw.le h3)
      _ ≤ _ := by linarith
  · have mF := Λ.aemeas_F.aestronglyMeasurable
    have a1 : eLpNorm (fun w => H w - Λ.F w) 400 Λ.P ≤ ENNReal.ofReal (1 / 2) :=
      (eLpNorm_le_of_ae_bound (C := 1 / 2) (mH.aestronglyMeasurable.sub mF) (h.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw.le.trans h1)).trans (by simp)
    have a2 := norm_curve_le Λ (ρ := 1) ⟨zero_le_one, le_rfl⟩
    rw [Λ.curve_one] at a2
    have T0 := D.top400_nonneg
    have e : H = (fun w => H w - Λ.F w) + Λ.F := funext fun w => by rw [Pi.add_apply, sub_add_cancel]
    have a3 : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal D.top400 := by
      rw [e]; exact (eLpNorm_add_le (by norm_num)).trans (add_le_add a1 a2)
    refine a3.trans_lt ?_
    rw [← ENNReal.ofReal_add (by norm_num) T0]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

include hcs

/-- **l. 17573–17582, 18203–18215 and 18326**: all bounds that define the region hold with a margin along an evolution, so
there is no first contact -/
theorem no_contact : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), ∀ u ∈ Icc 0 T, (∀ᵐ w ∂Λ.P, ‖(R.st u).zeta w‖ ≤ 1 / 2 * t ^ (17 / 4 : ℝ)) ∧
      (∀ᵐ w ∂Λ.P, |(R.st u).H w| ≤ 3 / 2 * D.L Ccut t) ∧ eLpNorm (R.st u).H 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
      ∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (R.st u).H b w ^ 2 ∂Λ.P := by
  obtain ⟨R₀, C, R00, hD⟩ := damped_field s hcs
  have R₁0 : 0 < min R₀ (1 / 2) := lt_min R00 (by norm_num)
  obtain ⟨Cc₁, h1⟩ := block_confined s hcs
  obtain ⟨Cc₂, h2⟩ := approach s hcs
  obtain ⟨Cc₃, r, r0, h3⟩ := late_confinement s hcs R₁0
  obtain ⟨κ0, ⟨ρ, hρ⟩, -⟩ := rho_curve D
  refine ⟨max Cc₁ (max Cc₂ (max Cc₃ 1)), fun Ccut hC => ?_⟩
  have g1 : Cc₁ ≤ Ccut := (le_max_left _ _).trans hC
  have g' := (le_max_right _ _).trans hC
  have g2 : Cc₂ ≤ Ccut := (le_max_left _ _).trans g'
  have g'' := (le_max_right _ _).trans g'
  have g3 : Cc₃ ≤ Ccut := (le_max_left _ _).trans g''
  have Cp : 0 < Ccut := one_pos.trans_le ((le_max_right _ _).trans g'')
  obtain ⟨C₁, t₁, t10, h1⟩ := h1 Ccut g1
  obtain ⟨C₂, t₂, t20, h2⟩ := h2 Ccut g2
  obtain ⟨t₃, t30, h3⟩ := h3 Ccut g3
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ ij, |nodeF D.h D.S D.S' ij| := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨t₄, t40, h4⟩ := (Pl.self (Ccut := Ccut) C₂).small (s := 1 / 2) (by norm_num) (half_pos r0)
  obtain ⟨t₅, t50, t51, h5⟩ := cut_large Cp (max (2 * (A + 1)) (2 * (A + √2) / r))
  refine ⟨min (min t₁ t₂) (min t₃ (min t₄ t₅)), lt_min (lt_min t10 t20) (lt_min t30 (lt_min t40 t50)), fun t ht ht₁ Λ T R u hu => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨l1, l2⟩, l3, l4, l5⟩ := ht
  have hL := h5 t ⟨t0, l5⟩
  have hL1 := (le_max_left _ _).trans hL
  have hL2 := (le_max_right _ _).trans hL
  have L1 : 1 ≤ EndText.cutL Ccut t := by linarith
  have L0 : 0 < EndText.cutL Ccut t := by linarith
  have B := h1 t ⟨t0, l1⟩ ht₁ Λ T R
  refine ⟨(B.2 u hu).mono fun w hw => hw.trans B.1.le, ?_⟩
  have ap := h2 t ⟨t0, l2⟩ ht₁ Λ T R ρ hρ
  rcases le_total u (10 / D.kappa * Real.log (D.L Ccut t)) with hS | hS
  · exact ⟨(ap u hu hS).2.2.1, (ap u hu hS).2.2.2.1, (ap u hu hS).2.2.2.2.1⟩
  · have S0 : 0 ≤ 10 / D.kappa * Real.log (D.L Ccut t) := mul_nonneg (by positivity) (Real.log_nonneg L1)
    have hu₀ : 10 / D.kappa * Real.log (D.L Ccut t) ∈ Icc 0 T := ⟨S0, hS.trans hu.2⟩
    have fin := (ap _ hu₀ le_rfl).2.2.2.2.2 rfl
    have small : ∀ᵐ w ∂Λ.P, |(R.st (10 / D.kappa * Real.log (D.L Ccut t))).H w - Λ.F w| ≤ r := by
      filter_upwards [fin] with w hw
      refine hw.trans ?_
      have a1 := (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg t0.le _)).trans (h4 t ⟨t0, l4⟩ L0.le)
      have a2 : |D.F (Λ.lab w)| ≤ A := by rw [hA]; exact D.abs_F_le _
      have p : ∀ k : ℕ, k ≠ 0 → (EndText.cutL Ccut t ^ k)⁻¹ ≤ (EndText.cutL Ccut t)⁻¹ := fun k hk =>
        inv_anti₀ L0 (le_self_pow₀ L1 hk)
      have a3 : (EndText.cutL Ccut t ^ 10)⁻¹ * |D.F (Λ.lab w)| ≤ (EndText.cutL Ccut t)⁻¹ * A := mul_le_mul (p 10 (by norm_num)) a2 (abs_nonneg _) (by positivity)
      have a4 : √2 * (EndText.cutL Ccut t ^ 4)⁻¹ ≤ √2 * (EndText.cutL Ccut t)⁻¹ := mul_le_mul_of_nonneg_left (p 4 (by norm_num)) (Real.sqrt_nonneg _)
      have a5 : (EndText.cutL Ccut t)⁻¹ * (A + √2) ≤ r / 2 := by
        rw [inv_mul_le_iff₀ L0]
        rw [div_le_iff₀ r0] at hL2
        linarith
      change cP Ccut t C₂ * t ^ (1 / 2 : ℝ) + (EndText.cutL Ccut t ^ 10)⁻¹ * |D.F (Λ.lab w)| + √2 * (EndText.cutL Ccut t ^ 4)⁻¹ ≤ r
      linarith
    have late := h3 t ⟨t0, l3⟩ ht₁ Λ T R _ hu₀ small u ⟨hS, hu.2⟩
    have mH := (R.st u).last.meas
    have nr : ∀ᵐ w ∂Λ.P, |(R.st u).H w - Λ.F w| ≤ R₀ := late.mono fun w hw => hw.le.trans (min_le_left _ _)
    obtain ⟨b1, b2⟩ := near_F_bounds Λ (L := EndText.cutL Ccut t) mH (min_le_right _ _) late (by rw [← hA]; exact hL1)
    exact ⟨b1, b2, (hD Λ _ _ mH mH nr nr).1⟩

end SGF.SlowText.Data
