module
public import SinkhornGradientFlow.Background.CutRowInverse
public import SinkhornGradientFlow.Background.CutRowArray

/-! # The factor with the added term

Manuscript, l. 6466-6485 (N140): the factor `c_X = u T_a μ_X + ℓ_a e`. The added term is at most `C a^{-C} e^{-(B-J) b/a²}` with all derivatives, `c_X` is
analytic, bounded below by a positive constant, and tends to `u` with all derivatives; and the heat transform of `c_X`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- the derivatives of a product, with one bound for all orders up to `j` -/
theorem norm_iteratedFDeriv_mul_le_pow {f h : E d → ℝ} {j : ℕ} {A B : ℝ} (hf : ContDiff ℝ j f) (hh : ContDiff ℝ j h) (hA : 0 ≤ A) {w : E d}
    (h1 : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f w‖ ≤ A) (h2 : ∀ i ≤ j, ‖iteratedFDeriv ℝ i h w‖ ≤ B) {i : ℕ} (hi : i ≤ j) :
    ‖iteratedFDeriv ℝ i (fun w => f w * h w) w‖ ≤ 2 ^ j * A * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h2 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le hf hh w (n := i) (by exact_mod_cast hi)).trans ?_
  calc _ ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * A * B := Finset.sum_le_sum fun l hl => by
        have hl' : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        gcongr
        · exact h1 l (hl'.trans hi)
        · exact h2 _ ((Nat.sub_le _ _).trans hi)
    _ = 2 ^ i * A * B := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ _ := by gcongr; norm_num

/-- `T_a μ_X → 1` with all derivatives, uniformly in the motions -/
theorem eventually_Tμ_near (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ j, ∀ y,
    ‖iteratedFDeriv ℝ i (fun y => D.Tμ ϑ a X y - 1) y‖ ≤ η := by
  obtain ⟨C, h⟩ := low_frequency hD hϑ j
  have h1 : Tendsto (fun a => a⁻¹ ^ j * D.t a) (𝓝[>] 0) (𝓝 0) := by simpa using hD.tendsto_t_rpow j 0 one_pos
  have h2 : Tendsto (fun a => a⁻¹ ^ (j + 1) * D.r a) (𝓝[>] 0) (𝓝 0) :=
    (hD.tendsto_r ((j + 1 : ℕ) : ℝ)).congr fun a => by rw [Real.rpow_natCast]
  have h3 : Tendsto (fun a => C * (a⁻¹ ^ j * D.t a + a⁻¹ ^ (j + 1) * D.r a)) (𝓝[>] 0) (𝓝 0) := by simpa using (h1.add h2).const_mul C
  filter_upwards [h, h3.eventually_le_const hη] with a h h4 X hX i hi y
  exact (h X hX i hi y).trans h4

/-- the inverse transform `e` of the bracket has the bound of `inverse_heat` -/
theorem exists_band_inverse (hD : D.OK) (hd : 0 < d) (hχ : IsSymbol χ (D.δ / 2) D.δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → HasBand (D.us / a) (C * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2))) e := by
  obtain ⟨C, h⟩ := inverse_heat hD hd hχ
  refine ⟨|C|, abs_nonneg _, ?_⟩
  filter_upwards [h, eventually_small one_pos] with a h ⟨ha, ha1⟩
  refine ⟨ha, ha1, fun X hX e he => ?_⟩
  obtain ⟨h1, e₀, ⟨h2, h3⟩, -⟩ := h X hX
  have h4 : e = e₀ := by
    obtain ⟨⟨K, m, hb⟩, h5⟩ := he
    obtain ⟨⟨K', m', hb'⟩, h5'⟩ := h2
    exact Cut.heat_injective hb hb' fun y => (h5 y).trans (h5' y).symm
  have ht := D.t_pos a
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  rw [h4]; refine h3.mono le_rfl ?_
  have h6 : C * a⁻¹ ^ C ≤ |C| * a⁻¹ ^ |C| :=
    mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le hai (le_abs_self C)) (by positivity) (abs_nonneg _)
  gcongr

/-- the exponent of the added term -/
theorem l_mul_exp (a : ℝ) : D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) = Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by
  rw [← D.t_rpow, D.t_rpow_sub, Data.l]
  have h : Real.exp (-(D.us ^ 2 / (2 * a ^ 2))) * Real.exp (D.us ^ 2 / (2 * a ^ 2)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination D.t a ^ D.B * (D.t a)⁻¹ ^ D.J * h

/-- **l. 6469–6474**: the added term with its derivatives -/
theorem added_term_le (hD : D.OK) (hd : 0 < d) (hχ : IsSymbol χ (D.δ / 2) D.δ) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → ∀ i ≤ j, ∀ w,
      ‖iteratedFDeriv ℝ i (fun w => D.l a * e w) w‖ ≤ C * a⁻¹ ^ C * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) := by
  obtain ⟨C, hC, h⟩ := exists_band_inverse hD hd hχ
  have hu := hD.us_pos
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hM : 0 ≤ (1 + D.us) ^ j * C := by positivity
  refine ⟨(1 + D.us) ^ j * C + (C + j), by positivity, ?_⟩
  filter_upwards [h] with a ⟨ha, ha1, h⟩ X hX e he i hi w
  have h1 := h X hX e he
  have ht := D.t_pos a
  have hl := D.l_pos a
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have e1 : iteratedFDeriv ℝ i (fun w => D.l a * e w) w = D.l a • iteratedFDeriv ℝ i e w := iteratedFDeriv_const_smul_apply (a := D.l a) h1.contDiff.contDiffAt
  rw [e1, norm_smul, Real.norm_of_nonneg hl.le]
  have h2 : (D.us / a) ^ i ≤ (1 + D.us) ^ j * a⁻¹ ^ j := by
    rw [← mul_pow]
    calc _ ≤ ((1 + D.us) * a⁻¹) ^ i := by rw [div_eq_mul_inv]; gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hai) hi
  have h3 : (1 + D.us) ^ j * C * a⁻¹ ^ (C + j) ≤ ((1 + D.us) ^ j * C + (C + j)) * a⁻¹ ^ ((1 + D.us) ^ j * C + (C + j)) :=
    coeff_exp_le hM (by linarith) (by linarith) ha ha1
  have h4 : 0 ≤ (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) := by positivity
  calc _ ≤ D.l a * ((D.us / a) ^ i * (C * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)))) := by
        gcongr; exact h1.norm_iteratedFDeriv_le (by positivity) (by positivity) i w
    _ ≤ D.l a * ((1 + D.us) ^ j * a⁻¹ ^ j * (C * a⁻¹ ^ C * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)))) := by gcongr
    _ = (1 + D.us) ^ j * C * a⁻¹ ^ (C + j) * (D.l a * ((D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)))) := by
        rw [Real.rpow_add (by positivity), Real.rpow_natCast]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring)

theorem eventually_added_small (hD : D.OK) (hd : 0 < d) (hχ : IsSymbol χ (D.δ / 2) D.δ) (j : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → ∀ i ≤ j, ∀ w, ‖iteratedFDeriv ℝ i (fun w => D.l a * e w) w‖ ≤ η := by
  obtain ⟨C, hC, h⟩ := added_term_le hD hd hχ j
  have h1 : Tendsto (fun a => C * (a⁻¹ ^ C * D.t a ^ (D.B - D.J))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hD.tendsto_t_rpow C 0 (p := D.B - D.J) (by linarith [hD.B_gt])).const_mul C
  filter_upwards [h, h1.eventually_le_const hη] with a h h2 X hX e he i hi w
  refine ((h X hX e he i hi w).trans_eq ?_).trans h2
  rw [mul_assoc, mul_assoc, ← mul_assoc (D.l a), l_mul_exp, D.t_rpow]; ring

/-- **l. 6466–6482**: the factor with the added term: the bound of the added term, `c_X` is positive and analytic, and it converges to `u` in every `C_b^j` -/
theorem cutoff_factor (hD : D.OK) (hd : 0 < d) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (hχ : IsSymbol χ (D.δ / 2) D.δ) :
    (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ i ≤ j, ∀ w,
        ‖iteratedFDeriv ℝ i (fun w => D.l a * e w) w‖ ≤ C * a⁻¹ ^ C * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) ∧
        C * a⁻¹ ^ C * D.l a * (D.t a)⁻¹ ^ D.J * Real.exp (D.us ^ 2 / (2 * a ^ 2)) = C * a⁻¹ ^ C * Real.exp (-((D.B - D.J) * D.b / a ^ 2))) ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
        AnalyticOnNhd ℝ (D.cX ϑ a X e) univ ∧ ∃ m : ℝ, 0 < m ∧ ∀ w, m ≤ D.cX ϑ a X e w) ∧
      ∀ (j : ℕ) (η : ℝ), 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w,
        ‖iteratedFDeriv ℝ j (fun w => D.cX ϑ a X e w - D.u w) w‖ ≤ η := by
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hub := hu.hasBand
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  refine ⟨fun j => ?_, ?_, fun j η hη => ?_⟩
  · obtain ⟨C, -, h⟩ := added_term_le hD hd hχ j
    refine ⟨C, h.mono fun a h X hX e he i hi w => ⟨h X hX e he i hi w, ?_⟩⟩
    rw [mul_assoc, mul_assoc, ← mul_assoc (D.l a), l_mul_exp]
  · obtain ⟨⟨c, hc, h0⟩, -⟩ := hD.factor
    filter_upwards [eventually_Tμ_near hD hϑ 0 one_half_pos, eventually_added_small hD hd hχ 0 (show 0 < c / 4 by positivity), hD.exists_band_smooth hϑ] with a h1 h2 h3 X hX e he
    obtain ⟨m, -, hT⟩ := h3 X hX
    obtain ⟨⟨K', m', heb⟩, -⟩ := id he
    refine ⟨(hub.analytic.mul hT.analytic).add (analyticOnNhd_const.mul heb.analytic), c / 4, by positivity, fun w => ?_⟩
    have h4 := h1 X hX 0 le_rfl w
    have h5 := h2 X hX e he 0 le_rfl w
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h4 h5
    have h6 := (abs_le.1 h4).1
    have h7 := (abs_le.1 h5).1
    have h8 := h0 w
    rw [Data.cX]
    nlinarith
  · set A := (1 + K) ^ j * ν.real univ with hA
    have hK := hu.K_nonneg
    have hA0 : 0 ≤ A := by positivity
    filter_upwards [eventually_Tμ_near hD hϑ j (show 0 < η / 2 / (2 ^ j * (A + 1)) by positivity), eventually_added_small hD hd hχ j (half_pos hη),
      hD.exists_band_smooth hϑ] with a h1 h2 h3 X hX e he w
    obtain ⟨m, -, hT⟩ := h3 X hX
    obtain ⟨⟨K', m', heb⟩, -⟩ := id he
    have hcu : ContDiff ℝ j D.u := hub.contDiff
    have hcT : ContDiff ℝ j fun y => D.Tμ ϑ a X y - 1 := hT.contDiff.sub contDiff_const
    have hce : ContDiff ℝ j fun w => D.l a * e w := contDiff_const.mul heb.contDiff
    have e1 : (fun w => D.cX ϑ a X e w - D.u w) = (fun w => D.u w * (D.Tμ ϑ a X w - 1)) + fun w => D.l a * e w := by
      funext w; simp only [Data.cX, Pi.add_apply]; ring
    rw [e1, iteratedFDeriv_add_apply (hcu.mul hcT).contDiffAt hce.contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_iteratedFDeriv_mul_le_pow hcu hcT hA0 (w := w) (fun i hi => (hub.norm_iteratedFDeriv_le hK hν i w).trans (by
      rw [hA]; gcongr
      calc K ^ i ≤ (1 + K) ^ i := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hi)) (fun i hi => h1 X hX i hi w) le_rfl
    have h5 : 2 ^ j * A * (η / 2 / (2 ^ j * (A + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [show 0 < (2 : ℝ) ^ j * η by positivity]
    linarith [h2 X hX e he j le_rfl w]

/-- **l. 6483–6484** -/
theorem heat_cutoff_factor (hD : D.OK) (hd : 0 < d) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (hχ : IsSymbol χ (D.δ / 2) D.δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w, heat 1 (D.cX ϑ a X e) w - D.ρ a X w =
      (heat 1 (fun w => D.u w * D.Tμ ϑ a X w) w - D.ρ a X w) + D.l a * D.bracket χ a X w := by
  have _ := hd
  have _ := hχ
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hint : ∀ {K m : ℝ} {f : E d → ℝ}, HasBand K m f → ∀ w, Integrable (fun x => f (w + √1 • x)) (stdGaussian (E d)) := fun {K m f} h w => by
    have hc : Continuous f := (h.contDiff (n := 0)).continuous
    have h' := h.nonneg_mass.mono (le_max_left K 0) le_rfl
    exact (integrable_const (max m 0)).mono' (hc.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => h'.abs_le (le_max_right _ _) (le_max_right _ _) _)
  filter_upwards [hD.exists_band_smooth hϑ] with a h3 X hX e he w
  obtain ⟨m, hm, hT⟩ := h3 X hX
  obtain ⟨⟨K', m', heb⟩, he2⟩ := he
  have h1 := hint (hu.hasBand.mul hT measureReal_nonneg hm) w
  have h2 := (hint heb w).const_mul (D.l a)
  have h4 : heat 1 (D.cX ϑ a X e) w = heat 1 (fun w => D.u w * D.Tμ ϑ a X w) w + D.l a * heat 1 e w := by
    unfold heat
    rw [← integral_const_mul, ← integral_add h1 h2]; rfl
  rw [h4, he2]; ring
end SGF.Arr
