module
public import SinkhornGradientFlow.Background.CutPoint

/-! # The error at one site is exponentially small, with decay

Support for the second Fourier estimate (manuscript, l. 6382-6425 and l. 10064-10069). The exponential bound from the
frequencies, the polynomial bound from the kernels, and their combination
`C |ν| e^{-τ²/(2a²)} (1 + |y - z|)^{-(d+1)}` for every `τ < s`; see the header of `CutPoint` for the replaced step. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {φ : E d → ℝ} {s s' : ℝ}

/-- the weight in the exponential bound -/
theorem integrable_exp_pow {b : ℝ} (hb : 0 < b) (k : ℕ) : Integrable fun x : E d => Real.exp ‖x‖ * (1 + ‖x‖) ^ k * Real.exp (-(b * ‖x‖ ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (V := E d) (c := b / 2) (by positivity)).const_mul (k.factorial * Real.exp (1 + 2 / b))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖x‖) ^ k ≤ k.factorial * Real.exp (1 + ‖x‖) := by
    have := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) k
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : 2 * ‖x‖ ≤ b / 2 * ‖x‖ ^ 2 + 2 / b := by
    have : b / 2 * ‖x‖ ^ 2 + 2 / b - 2 * ‖x‖ = b / 2 * (‖x‖ - 2 / b) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg (half_pos hb).le (sq_nonneg (‖x‖ - 2 / b))]
  calc _ ≤ Real.exp ‖x‖ * (k.factorial * Real.exp (1 + ‖x‖)) * Real.exp (-(b * ‖x‖ ^ 2)) := by gcongr
    _ = k.factorial * Real.exp (‖x‖ + (1 + ‖x‖) + -(b * ‖x‖ ^ 2)) := by rw [Real.exp_add (‖x‖ + (1 + ‖x‖)), Real.exp_add ‖x‖]; ring
    _ ≤ k.factorial * Real.exp (1 + 2 / b + -(b / 2 * ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- the exponential bound at one site -/
theorem siteErr_exp_le (hφ : IsSymbol φ s s') {τ : ℝ} (hτ : 0 < τ) (hs : τ < s) (K : ℝ) (k : ℕ) : ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ →
    ∀ (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ), FactorRep ν θ K u → ∀ i ≤ k, ∀ z y,
      ‖iteratedFDeriv ℝ i (siteErr φ u a z) y‖ ≤ C * ν.real univ * Real.exp (-(τ ^ 2 / (2 * a ^ 2))) := by
  obtain ⟨U, hU1, hU⟩ := hφ.exists_bound
  set τ₁ := (τ + s) / 2 with hτ₁
  have h1 : τ < τ₁ := by rw [hτ₁]; linarith
  have h2 : τ₁ < s := by rw [hτ₁]; linarith
  have hτ₁0 : 0 < τ₁ := hτ.trans h1
  set q := (τ / τ₁) ^ 2 with hq
  have hq1 : q < 1 := by rw [hq, sq_lt_one_iff₀ (by positivity), div_lt_one hτ₁0]; exact h1
  set b := (1 - q) / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  let H : E d → ℝ := fun x => Real.exp ‖x‖ * (1 + ‖x‖) ^ k * Real.exp (-(b * ‖x‖ ^ 2))
  have hHi : Integrable H := integrable_exp_pow hb0 k
  have hHc : Continuous H := by fun_prop
  have hH0 : 0 ≤ ∫ x, H x := integral_nonneg fun x => by positivity
  set π' : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) with hπ'
  have hπ0 : 0 ≤ π' := by positivity
  refine ⟨π' * (U + 1) * (∫ x, H x) + 1, min 1 ((s - τ₁) / (|K| + 1)), by positivity, lt_min one_pos (div_pos (by linarith) (by positivity)), min_le_left _ _,
    fun a ha haa ν θ u hu i hi z y => ?_⟩
  have := hu.finite
  have haK : a * K ≤ s - τ₁ := by
    have h3 := haa.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith [le_abs_self K, abs_nonneg K]
  set X := Real.exp (-(τ ^ 2 / (2 * a ^ 2))) with hX
  have hS : Measurable fun p : E d × E d => p.1 + p.2 := measurable_fst.add measurable_snd
  have hAm : Measurable (errAmp φ θ a z) := by
    have h3 : Measurable φ := hφ.smooth.continuous.measurable
    have h4 : Measurable (gauss : E d → ℝ) := continuous_gauss.measurable
    have h5 := hu.meas
    unfold errAmp; fun_prop
  have hK : ∀ᵐ p ∂((volume : Measure (E d)).prod ν), ‖p.2‖ ≤ K := by
    have h8 : ∀ᵐ ξ ∂ν, ξ ∈ Metric.closedBall (0 : E d) K := mem_ae_iff.2 hu.band
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E d))) (ν := ν)).ae (h8.mono fun x (hx : x ∈ _) => mem_closedBall_zero_iff.1 hx)
  have hle : ∀ p : E d × E d, ‖p.2‖ ≤ K → Real.exp ‖p.1 + p.2‖ * (1 + ‖p.1 + p.2‖) ^ k * ‖errAmp φ θ a z p‖ ≤ π' * (U + 1) * X * H (p.1 + p.2) := fun p hp => by
    have hg := gauss_pos (p.1 + p.2)
    have h3 : ‖errAmp φ θ a z p‖ ≤ π' * |φ (a • p.1) - 1| * gauss (p.1 + p.2) := by
      rw [errAmp, norm_mul, norm_mul, norm_mul, norm_mul, norm_plane_neg, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hπ0,
        Real.norm_of_nonneg hg.le, Real.norm_eq_abs]
      have := hu.phase p.2
      calc _ ≤ π' * (|φ (a • p.1) - 1| * 1) * gauss (p.1 + p.2) := by gcongr
        _ = _ := by rw [mul_one]
    by_cases h4 : ‖a • p.1‖ ≤ s
    · rw [hφ.one _ h4, sub_self, abs_zero, mul_zero, zero_mul] at h3
      have h5 : ‖errAmp φ θ a z p‖ = 0 := le_antisymm h3 (norm_nonneg _)
      rw [h5, mul_zero]; positivity
    · have h5 : τ₁ / a ≤ ‖p.1 + p.2‖ := by
        rw [div_le_iff₀' ha]
        rw [norm_smul, Real.norm_of_nonneg ha.le, not_le] at h4
        have h6 := norm_sub_le (p.1 + p.2) p.2
        rw [add_sub_cancel_right] at h6
        nlinarith [mul_le_mul_of_nonneg_left h6 ha.le, mul_le_mul_of_nonneg_left hp ha.le]
      have h6 : gauss (p.1 + p.2) ≤ X * Real.exp (-(b * ‖p.1 + p.2‖ ^ 2)) := by
        rw [hX, ← Real.exp_add, gauss]
        refine Real.exp_le_exp.2 ?_
        have h7 : (τ₁ / a) ^ 2 ≤ ‖p.1 + p.2‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
        have h8 : q * (τ₁ / a) ^ 2 = τ ^ 2 / a ^ 2 := by rw [hq]; field_simp
        have h9 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (τ / τ₁))
        rw [← hq, h8] at h9
        have h10 : τ ^ 2 / (2 * a ^ 2) = τ ^ 2 / a ^ 2 / 2 := by field_simp
        rw [h10, hb]; linarith
      have h7 : |φ (a • p.1) - 1| ≤ U + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hU (a • p.1)])
      calc _ ≤ Real.exp ‖p.1 + p.2‖ * (1 + ‖p.1 + p.2‖) ^ k * (π' * (U + 1) * (X * Real.exp (-(b * ‖p.1 + p.2‖ ^ 2)))) := by
            gcongr; exact h3.trans (by gcongr)
        _ = _ := by simp only [H]; ring
  obtain ⟨hHp, hHe⟩ := integrable_add_prod (ν := ν) hHi hHc
  have hI1 : Integrable (fun p : E d × E d => Real.exp ‖p.1 + p.2‖ * ‖errAmp φ θ a z p‖) (volume.prod ν) := by
    refine (hHp.const_mul (π' * (U + 1) * X)).mono' (((Real.continuous_exp.comp continuous_norm).measurable.comp hS).mul hAm.norm).aestronglyMeasurable (hK.mono fun p hp => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (hle p hp)
    gcongr; exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith [norm_nonneg (p.1 + p.2)]))
  have hS' := hS.aestronglyMeasurable (μ := (volume : Measure (E d)).prod ν)
  have hA' := hAm.aestronglyMeasurable (μ := (volume : Measure (E d)).prod ν)
  rw [siteErr_eq_rwave hφ ha hu]
  refine (norm_iteratedFDeriv_rwave_le hS' hA' hI1 i y).trans ?_
  have h3 : ∫ p, ‖p.1 + p.2‖ ^ i * ‖errAmp φ θ a z p‖ ∂((volume : Measure (E d)).prod ν) ≤ ∫ p, π' * (U + 1) * X * H (p.1 + p.2) ∂((volume : Measure (E d)).prod ν) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) (hHp.const_mul _) (hK.mono fun p hp => ?_)
    refine le_trans ?_ (hle p hp)
    have h4 : (1 : ℝ) ≤ Real.exp ‖p.1 + p.2‖ := Real.one_le_exp (norm_nonneg _)
    have h5 : ‖p.1 + p.2‖ ^ i ≤ (1 + ‖p.1 + p.2‖) ^ k := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖p.1 + p.2‖ ≤ 1 + ‖p.1 + p.2‖) i).trans (pow_le_pow_right₀ (by linarith [norm_nonneg (p.1 + p.2)]) hi)
    simp only
    gcongr
    exact h5.trans (le_mul_of_one_le_left (by positivity) h4)
  refine h3.trans ?_
  rw [integral_const_mul, hHe]
  have h6 : 0 ≤ ν.real univ * X := by positivity
  nlinarith

theorem hasTail_of_bounded {w : E d → ℝ} {M : ℝ} (hw : Continuous w) (hM : ∀ x, |w x| ≤ M) : HasTail (volume : Measure (E d)) (fun x => x) w := by
  refine ⟨aestronglyMeasurable_id, hw.aestronglyMeasurable, fun r => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ((integrable_exp_neg_mul_sq (V := E d) (c := 1 / 4) (by norm_num)).const_mul (Real.exp (r ^ 2) * M)).mono' ?_ (ae_of_all _ fun x => ?_)
  · have := continuous_gauss (V := E d)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · have hg := gauss_pos x
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : Real.exp (r * ‖x‖) * gauss x ≤ Real.exp (r ^ 2) * Real.exp (-(1 / 4 * ‖x‖ ^ 2)) := by
      rw [gauss, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r - ‖x‖ / 2)])
    calc _ = Real.exp (r * ‖x‖) * gauss x * |w x| := by rw [Real.norm_eq_abs]; ring
      _ ≤ Real.exp (r ^ 2) * Real.exp (-(1 / 4 * ‖x‖ ^ 2)) * M := by gcongr; exact hM x
      _ = _ := by ring

/-- the polynomial bound at one site, for every power -/
theorem siteErr_poly_le (hφ : IsSymbol φ s s') (k n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → a ≤ 1 → ∀ (u : E d → ℝ) (U : ℝ), Continuous u → (∀ z, |u z| ≤ U) →
    ∀ i ≤ k, ∀ z y, ContDiff ℝ ∞ (siteErr φ u a z) ∧ ‖iteratedFDeriv ℝ i (siteErr φ u a z) y‖ ≤ C * U * a⁻¹ ^ d * (1 + ‖y - z‖)⁻¹ ^ n := by
  obtain ⟨C₁, hC₁, hk⟩ := ker_abs_le hφ n
  obtain ⟨C₂, hC₂, hw⟩ := exists_gauss_weight (d := d) k n
  obtain ⟨C₃, hC₃, hg⟩ := exists_g_decay (d := d) k n
  have hc := gaussConst_pos (V := E d)
  refine ⟨2 ^ k * k.factorial * (gaussConst (E d) * (C₁ * C₂)) + C₃, by positivity, fun a ha ha1 u U hu hU i hi z y => ?_⟩
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have hk' : ∀ x, |ker φ a x| ≤ C₁ * a⁻¹ ^ d * (1 + ‖x‖)⁻¹ ^ n := fun x => (hk a ha x).trans (by gcongr; exact le_div_self (norm_nonneg _) ha ha1)
  let w : E d → ℝ := fun x => gaussConst (E d) * (u x * ker φ a (x - z))
  have hwc : Continuous w := continuous_const.mul (hu.mul ((contDiff_ker hφ ha).continuous.comp (by fun_prop)))
  have hwb : ∀ x, |w x| ≤ gaussConst (E d) * (U * (C₁ * a⁻¹ ^ d * (1 + ‖x - z‖)⁻¹ ^ n)) := fun x => by
    simp only [w]; rw [abs_mul, abs_mul, abs_of_pos hc]; gcongr; exacts [hU x, hk' _]
  have hT : HasTail (volume : Measure (E d)) (fun x => x) w := hasTail_of_bounded (M := gaussConst (E d) * (U * (C₁ * a⁻¹ ^ d * 1))) hwc fun x =>
    (hwb x).trans (by gcongr; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg (x - z)])))
  have e : siteErr φ u a z = gconv (volume : Measure (E d)) (fun x => x) w - fun y => u z * g (y - z) := by
    funext y; rw [Pi.sub_apply, siteErr, heat_eq_gconv]
  obtain ⟨hs1, hs2⟩ := norm_site_le hU (fun z : E d => z) i z y
  refine ⟨by rw [e]; exact (contDiff_gconv hT).sub hs1, ?_⟩
  rw [e, iteratedFDeriv_sub_apply (contDiff_gconv hT).contDiffAt (hs1.of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖iteratedFDeriv ℝ i (gconv (volume : Measure (E d)) (fun x => x) w) y‖ ≤ 2 ^ k * k.factorial * (gaussConst (E d) * (C₁ * C₂)) * (U * a⁻¹ ^ d * (1 + ‖y - z‖)⁻¹ ^ n) := by
    refine (norm_iteratedFDeriv_gconv_le hT i y).trans ?_
    have h2 : ∫ x, (1 + ‖x - y‖) ^ i * (gauss (y - x) * ‖w x‖) ≤ gaussConst (E d) * (U * (C₁ * a⁻¹ ^ d)) * (C₂ * (1 + ‖y - z‖)⁻¹ ^ n) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((hw y z).1.const_mul (gaussConst (E d) * (U * (C₁ * a⁻¹ ^ d)))) (ae_of_all _ fun x => ?_)).trans ?_
      · have := gauss_pos (y - x)
        change 0 ≤ (1 + ‖x - y‖) ^ i * (gauss (y - x) * ‖w x‖); positivity
      · have h3 := gauss_pos (y - x)
        simp only [Real.norm_eq_abs]
        calc _ ≤ (1 + ‖x - y‖) ^ k * (gauss (y - x) * (gaussConst (E d) * (U * (C₁ * a⁻¹ ^ d * (1 + ‖x - z‖)⁻¹ ^ n)))) := by
              gcongr
              · linarith [norm_nonneg (x - y)]
              · exact hwb x
          _ = _ := by ring
      · rw [integral_const_mul]; gcongr; exact (hw y z).2
    have h3 : (2 : ℝ) ^ i * i.factorial ≤ 2 ^ k * k.factorial := by
      gcongr
      · exact one_le_two
    calc _ ≤ 2 ^ k * k.factorial * (gaussConst (E d) * (U * (C₁ * a⁻¹ ^ d)) * (C₂ * (1 + ‖y - z‖)⁻¹ ^ n)) := by
          refine mul_le_mul h3 h2 (integral_nonneg fun x => ?_) (by positivity)
          have := gauss_pos (y - x); positivity
      _ = _ := by ring
  have h4 : ‖iteratedFDeriv ℝ i (fun y => u z * g (y - z)) y‖ ≤ C₃ * (U * a⁻¹ ^ d * (1 + ‖y - z‖)⁻¹ ^ n) := by
    refine hs2.trans ?_
    have h5 := hg i hi (y - z) 0 le_rfl (norm_nonneg _)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Real.exp_zero, mul_one] at h5
    calc _ ≤ U * (C₃ * (1 + ‖y - z‖)⁻¹ ^ n) := by gcongr
      _ = C₃ * (U * 1 * (1 + ‖y - z‖)⁻¹ ^ n) := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hai
  calc _ ≤ _ := add_le_add h1 h4
    _ = _ := by ring

/-- the two bounds combined -/
theorem siteErr_le (hφ : IsSymbol φ s s') {τ : ℝ} (hτ : 0 < τ) (hs : τ < s) (K : ℝ) (k : ℕ) : ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ →
    ∀ (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ), FactorRep ν θ K u → ∀ i ≤ k, ∀ z y,
      ‖iteratedFDeriv ℝ i (siteErr φ u a z) y‖ ≤ C * ν.real univ * Real.exp (-(τ ^ 2 / (2 * a ^ 2))) * (1 + ‖y - z‖)⁻¹ ^ (d + 1) := by
  set τ₁ := (τ + s) / 2 with hτ₁
  have h1 : τ < τ₁ := by rw [hτ₁]; linarith
  have h2 : τ₁ < s := by rw [hτ₁]; linarith
  set δ := (τ₁ ^ 2 - τ ^ 2) / (2 * (d + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (by nlinarith) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge ((τ ^ 2 / 2 + 1) / δ)
  rw [div_le_iff₀ hδ0] at hm
  obtain ⟨C₁, a₁, hC₁, ha₁, ha₁1, hA⟩ := siteErr_exp_le hφ (hτ.trans h1) h2 K k
  obtain ⟨C₂, hC₂, hB⟩ := siteErr_poly_le hφ k (d + 1 + m)
  refine ⟨C₁ + C₂ * d.factorial, a₁, by positivity, ha₁, ha₁1, fun a ha haa ν θ u hu i hi z y => ?_⟩
  have ha1 := haa.trans ha₁1
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  set X := Real.exp (-(τ ^ 2 / (2 * a ^ 2))) with hX
  set T := 1 + ‖y - z‖ with hT
  have hT0 : 0 < T := by positivity
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  rcases le_total T (Real.exp (δ / a ^ 2)) with h | h
  · have h3 : 1 ≤ Real.exp (δ / a ^ 2) ^ (d + 1) * T⁻¹ ^ (d + 1) := by
      rw [← mul_pow]; exact one_le_pow₀ (by rw [← div_eq_mul_inv, one_le_div hT0]; exact h)
    have h4 : Real.exp (-(τ₁ ^ 2 / (2 * a ^ 2))) * Real.exp (δ / a ^ 2) ^ (d + 1) = X := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, hX]; congr 1; rw [hδ]; push_cast; field_simp; ring
    calc _ ≤ C₁ * ν.real univ * Real.exp (-(τ₁ ^ 2 / (2 * a ^ 2))) := hA a ha haa ν θ u hu i hi z y
      _ ≤ C₁ * ν.real univ * Real.exp (-(τ₁ ^ 2 / (2 * a ^ 2))) * (Real.exp (δ / a ^ 2) ^ (d + 1) * T⁻¹ ^ (d + 1)) := le_mul_of_one_le_right (by positivity) h3
      _ = C₁ * ν.real univ * X * T⁻¹ ^ (d + 1) := by rw [← h4]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h3 : T⁻¹ ^ m ≤ X * Real.exp (-(1 / a ^ 2)) := by
      have h4 : T⁻¹ ≤ Real.exp (-(δ / a ^ 2)) := by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) h
      refine (pow_le_pow_left₀ (by positivity) h4 m).trans ?_
      rw [← Real.exp_natCast_mul, hX, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 : (m : ℝ) * -(δ / a ^ 2) = -(m * δ / a ^ 2) := by ring
      have h6 : -(τ ^ 2 / (2 * a ^ 2)) + -(1 / a ^ 2) = -((τ ^ 2 / 2 + 1) / a ^ 2) := by field_simp; ring
      rw [h5, h6]; exact neg_le_neg (by gcongr)
    have h4 : a⁻¹ ^ d * Real.exp (-(1 / a ^ 2)) ≤ d.factorial := by
      have h5 : a⁻¹ ^ d ≤ (1 / a ^ 2) ^ d := by
        rw [one_div, ← inv_pow]; gcongr; exact le_self_pow₀ hai two_ne_zero
      have h6 := Real.pow_div_factorial_le_exp (1 / a ^ 2) (by positivity) d
      rw [div_le_iff₀ (by positivity)] at h6
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact h5.trans h6
    have hcu : Continuous u := (hu.hasBand.contDiff (n := 0)).continuous
    calc _ ≤ C₂ * ν.real univ * a⁻¹ ^ d * T⁻¹ ^ (d + 1 + m) := (hB a ha ha1 u _ hcu hu.abs_le i hi z y).2
      _ = C₂ * ν.real univ * a⁻¹ ^ d * T⁻¹ ^ (d + 1) * T⁻¹ ^ m := by rw [pow_add]; ring
      _ ≤ C₂ * ν.real univ * a⁻¹ ^ d * T⁻¹ ^ (d + 1) * (X * Real.exp (-(1 / a ^ 2))) := by gcongr
      _ = C₂ * ν.real univ * X * T⁻¹ ^ (d + 1) * (a⁻¹ ^ d * Real.exp (-(1 / a ^ 2))) := by ring
      _ ≤ C₂ * ν.real univ * X * T⁻¹ ^ (d + 1) * d.factorial := by gcongr
      _ = C₂ * d.factorial * ν.real univ * X * T⁻¹ ^ (d + 1) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC₁.le
end SGF.Cut
