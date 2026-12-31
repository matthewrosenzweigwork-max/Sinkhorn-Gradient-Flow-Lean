module
public import SinkhornGradientFlow.Background.CutRowCore
public import SinkhornGradientFlow.Background.CutRowExponent

/-! # The residual of the relative difference

Manuscript, l. 6541-6580, (eq:residual) (N141): `(F-G)/G (Dz) = ℓ_a P_t(z/a) + R_a(z)` on the box, with `R_a = o(ℓ_a r_a²)` in `C²`, for `B₀` large. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- `(F-G)/G` after multiplication of both parts by `e^{-|Az|²/2}` -/
theorem hX_eq_div (hD : D.OK) (a : ℝ) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) (z : E d) :
    D.hX ϑ a X e z = Real.exp (-‖D.Az z‖ ^ 2 / 2) * (D.FD ϑ a X e z - D.GD a X z) / D.ρR a X (D.Az z) := by
  have h1 : Real.exp (‖D.Az z‖ ^ 2 / 2) * Real.exp (-‖D.Az z‖ ^ 2 / 2) = 1 := by rw [← Real.exp_add]; simp [neg_div]
  rw [Data.hX]
  nth_rewrite 2 [hD.GD_eq_ρR]
  rw [← mul_div_mul_left (Real.exp (-‖D.Az z‖ ^ 2 / 2) * (D.FD ϑ a X e z - D.GD a X z)) _ (Real.exp_pos (‖D.Az z‖ ^ 2 / 2)).ne', ← mul_assoc, h1, one_mul]

/-- the derivatives of `P_t(·/a)` -/
theorem exists_jets_Pa (hD : D.OK) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ContDiff ℝ ∞ (D.Pa a) ∧ ∀ z, JetLe 2 (D.Pa a) z (C * a⁻¹ ^ 2 * (D.t a)⁻¹ ^ D.J) := by
  have hC := hD.C_pos
  refine ⟨(1 + √D.n₀) ^ 2 * D.C, by positivity, ?_⟩
  filter_upwards [hD.interp_t, eventually_small one_pos] with a h ⟨ha, ha1⟩
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have ht : 0 < D.t a := D.t_pos a
  have h1 : HasBand (√D.n₀ / a) (D.C * (D.t a)⁻¹ ^ D.J) (D.Pa a) :=
    Cut.hasBand_trigPoly h.1 (B := fun z => a⁻¹ • z) (B' := fun l => a⁻¹ • l) (fun l y => by rw [real_inner_smul_right, real_inner_smul_left]) fun l hl => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      gcongr; exact Real.le_sqrt_of_sq_le hl
  refine ⟨h1.contDiff, fun z i hi => (h1.norm_iteratedFDeriv_le (by positivity) (by positivity) i z).trans ?_⟩
  have h2 : (√D.n₀ / a) ^ i ≤ (1 + √D.n₀) ^ 2 * a⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, mul_pow]
    have h3 : √D.n₀ ^ i ≤ (1 + √D.n₀) ^ 2 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg D.n₀]) hi)
    exact mul_le_mul h3 (pow_le_pow_right₀ hai hi) (by positivity) (by positivity)
  calc _ ≤ (1 + √D.n₀) ^ 2 * a⁻¹ ^ 2 * (D.C * (D.t a)⁻¹ ^ D.J) := by gcongr
    _ = _ := by ring

/-- the constant of a quotient by a function with jets `≤ C` and lower bound `m` -/
theorem exists_quotient (C m : ℝ) (hC : 1 ≤ C) (hm : 0 < m) (hm1 : m ≤ 1) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (f h : E d → ℝ) (z : E d) (s : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    (∀ z, 0 < h z) → m ≤ h z → JetLe 2 h z C → JetLe 2 f z s → JetLe 2 (fun z => f z / h z) z (Q * s) := by
  refine ⟨2 ^ 2 * (Nat.factorial 2 * (Nat.factorial 2 * m⁻¹ ^ 3) * C ^ 2), by positivity, fun f h z s hf hh h0 h1 h2 h3 => ?_⟩
  exact (h3.div h2 hf hh h0 hm hm1 h1 hC).mono (le_of_eq (by ring))

/-- **l. 6541–6560** -/
theorem oscillatory_difference (hF : Full D ϑ χ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → ∃ C m : ℝ, 0 < m ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e → ∀ z ∈ (D.withB B₀).box a, m ≤ (D.withB B₀).ρR a X (D.Az z) ∧ ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖D.Az z‖ ^ 2 / 2) * ((D.withB B₀).FD ϑ a X e z - (D.withB B₀).GD a X z) -
          D.l a * (D.withB B₀).Ψ χ a X (D.Az z) * D.Pa a z) z‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) ∧
      ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).ρR a X (D.Az z)) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ i (fun z => ((D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) -
          D.l a * D.Pa a z * (((D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) / (D.withB B₀).ρR a X (D.Az z))) z‖ ≤
        C * a⁻¹ ^ C * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) ∧
      ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) z‖ ≤ C * a⁻¹ ^ C * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))) := by
  obtain ⟨B₁, hB₁, h⟩ := exists_core hF
  refine ⟨B₁, hB₁, fun B₀ hB => ?_⟩
  obtain ⟨C, m, hC, hm, hm1, h⟩ := h B₀ hB
  obtain ⟨Q, hQ, hq⟩ := exists_quotient (d := d) C m hC hm hm1
  have hD' := hF.ok.withB (hB₁.trans_le hB)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hQC : 0 ≤ Q * C := by positivity
  refine ⟨C + Q * C + d, m, hm, h.mono ?_⟩
  rintro a ⟨ha, ha1, h⟩ X hX e he z hz
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  obtain ⟨h1, h2, h3, Er, h4, h5, h6⟩ := h X hX e he
  obtain ⟨k1, k2, k3, k4⟩ := h6 z hz
  rw [← div_div, ← div_div]
  refine ⟨k1, fun i hi => ⟨?_, ?_, ?_, ?_⟩⟩
  · have e1 : (fun z => Real.exp (-‖D.Az z‖ ^ 2 / 2) * ((D.withB B₀).FD ϑ a X e z - (D.withB B₀).GD a X z) - D.l a * (D.withB B₀).Ψ χ a X (D.Az z) * D.Pa a z) = Er :=
      funext fun z => by rw [h5]; ring
    rw [e1]
    refine (k3 i hi).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact coeff_exp_le_nat (by linarith) (by linarith) (by linarith) ha ha1
  · exact (k2 i hi).trans (by linarith)
  · have e2 : (fun z => ((D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) -
          D.l a * D.Pa a z * (((D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) / (D.withB B₀).ρR a X (D.Az z))) = fun z => Er z / (D.withB B₀).ρR a X (D.Az z) := by
      funext z
      have e3 : (D.withB B₀).hX ϑ a X e z = Real.exp (-‖D.Az z‖ ^ 2 / 2) * ((D.withB B₀).FD ϑ a X e z - (D.withB B₀).GD a X z) / (D.withB B₀).ρR a X (D.Az z) := hX_eq_div hD' a X e z
      rw [e3, h5]
      have := (h2 z).ne'
      field_simp; ring
    rw [e2]
    refine (hq Er _ z _ h4 h1 h2 k1 k2 k3 i hi).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact coeff_exp_le_nat hQC (by linarith) (by linarith) ha ha1
  · refine (k4 i hi).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact coeff_exp_le (by linarith) (by linarith) (by linarith) ha ha1

/-- **l. 6561–6580, (eq:residual)** -/
theorem residual (hF : Full D ϑ χ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → (∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (D.Pa a) z‖ ≤ C * a⁻¹ ^ 2 * (D.t a)⁻¹ ^ D.J) ∧
      ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e → ∀ z ∈ (D.withB B₀).box a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤
          C * a⁻¹ ^ C * (Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) + D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2))))) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e → ∀ z ∈ (D.withB B₀).box a, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤ η * (D.l a * D.r a ^ 2) := by
  have hD := hF.ok
  obtain ⟨B₁, hB₁, h⟩ := exists_core hF
  refine ⟨B₁, hB₁, fun B₀ hB => ?_⟩
  obtain ⟨C, m, hC, hm, hm1, h⟩ := h B₀ hB
  obtain ⟨Q, hQ, hq⟩ := exists_quotient (d := d) C m hC hm hm1
  obtain ⟨Cp, hCp, hP⟩ := exists_jets_Pa hD
  have hD' := hD.withB (hB₁.trans_le hB)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hQC : 0 ≤ Q * C := by positivity
  have hM : 0 ≤ 4 * Cp * (Q * C) := by positivity
  have main : ∃ C' : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (D.Pa a) z‖ ≤ C' * a⁻¹ ^ 2 * (D.t a)⁻¹ ^ D.J) ∧
      ∀ X, (D.withB B₀).IsMotion a X → ∀ e, (D.withB B₀).IsInverse χ a X e → ∀ z ∈ (D.withB B₀).box a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => (D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) z‖ ≤
          C' * a⁻¹ ^ C' * (Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) + D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (-(D.δ ^ 2 / (16 * a ^ 2)))) := by
    refine ⟨Cp + Q * C + 4 * Cp * (Q * C) + (C + 2) + d, ?_⟩
    set C' := Cp + Q * C + 4 * Cp * (Q * C) + (C + 2) + d with hC'
    filter_upwards [h, hP] with a ⟨ha, ha1, h⟩ ⟨cP, hP⟩
    have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
    have ht : 0 < D.t a := D.t_pos a
    have hl : 0 < D.l a := D.l_pos a
    refine ⟨fun i hi z => (hP z i hi).trans ?_, fun X hX e he z hz => ?_⟩
    · gcongr; linarith
    obtain ⟨h1, h2, h3, Er, h4, h5, h6⟩ := h X hX e he
    obtain ⟨k1, k2, k3, k4⟩ := h6 z hz
    have j1 := hq Er _ z _ h4 h1 h2 k1 k2 k3
    have j2 := hq _ _ z _ (h3.sub h1) h1 h2 k1 k2 k4
    have c2 : ContDiff ℝ ∞ fun z => ((D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) / (D.withB B₀).ρR a X (D.Az z) := (h3.sub h1).div h1 fun z => (h2 z).ne'
    have j3 := ((hP z).mul j2 cP c2).const_mul (D.l a) (cP.mul c2)
    have j4 := j1.add j3 (h4.div h1 fun z => (h2 z).ne') (contDiff_const.mul (cP.mul c2))
    have e1 : (fun z => (D.withB B₀).hX ϑ a X e z - D.l a * D.Pa a z) = fun z => Er z / (D.withB B₀).ρR a X (D.Az z) +
        D.l a * (D.Pa a z * (((D.withB B₀).Ψ χ a X (D.Az z) - (D.withB B₀).ρR a X (D.Az z)) / (D.withB B₀).ρR a X (D.Az z))) := by
      funext z
      have e3 : (D.withB B₀).hX ϑ a X e z = Real.exp (-‖D.Az z‖ ^ 2 / 2) * ((D.withB B₀).FD ϑ a X e z - (D.withB B₀).GD a X z) / (D.withB B₀).ρR a X (D.Az z) := hX_eq_div hD' a X e z
      rw [e3, h5]
      have := (h2 z).ne'
      field_simp; ring
    intro i hi
    rw [e1]
    refine (j4 i hi).trans ?_
    rw [← div_div, ← div_div, abs_of_pos hl, mul_add]
    have hx := (Real.exp_pos (-(D.θ₀ ^ 2 / 2 / a ^ 2))).le
    have hy := (Real.exp_pos (-(D.δ ^ 2 / 16 / a ^ 2))).le
    have b1 : Q * C * a⁻¹ ^ d ≤ C' * a⁻¹ ^ C' := coeff_exp_le_nat hQC (by linarith) (by linarith) ha ha1
    have b2 : 4 * Cp * (Q * C) * a⁻¹ ^ (C + 2) ≤ C' * a⁻¹ ^ C' := coeff_exp_le hM (by linarith) (by linarith) ha ha1
    refine add_le_add ?_ ?_
    · calc _ = Q * C * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / 2 / a ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right b1 hx
    · have e2 : a⁻¹ ^ (C + 2) = a⁻¹ ^ C * a⁻¹ ^ 2 := by
        rw [Real.rpow_add (by positivity)]; congr 1; exact_mod_cast Real.rpow_natCast a⁻¹ 2
      calc _ = 4 * Cp * (Q * C) * a⁻¹ ^ (C + 2) * (D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (-(D.δ ^ 2 / 16 / a ^ 2))) := by rw [e2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right b2 (by positivity)
  refine ⟨main, fun η hη => ?_⟩
  obtain ⟨C', hC'⟩ := main
  obtain ⟨hν₁, hν₂, hν⟩ := residual_exponents hD
  have hlim : Tendsto (fun a : ℝ => C' * (a⁻¹ ^ C' * Real.exp (0 / a) * Real.exp (-(((D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b) / a ^ 2))) +
      C' * (a⁻¹ ^ C' * Real.exp (0 / a) * Real.exp (-((D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b) / a ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_power_exp C' 0 hν₁).const_mul C').add ((tendsto_power_exp C' 0 hν₂).const_mul C')
  filter_upwards [hC', hlim.eventually_le_const hη, self_mem_nhdsWithin] with a h1 h2 (ha : 0 < a) X hX e he z hz i hi
  refine (h1.2 X hX e he z hz i hi).trans ?_
  have hp : 0 ≤ D.l a * D.r a ^ 2 := by have := D.l_pos a; positivity
  rw [(hν a ha).1, (hν a ha).2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 hp)
  rw [zero_div, Real.exp_zero]; ring

/-- the hypothesis `SmallResidual` of the later texts holds for all large `B₀` -/
theorem exists_smallResidual (hF : Full D ϑ χ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → SmallResidual (D.withB B₀) ϑ χ := by
  obtain ⟨B₁, hB₁, h⟩ := residual hF
  exact ⟨B₁, hB₁, fun B₀ hB => (h B₀ hB).2⟩
end SGF.Arr
