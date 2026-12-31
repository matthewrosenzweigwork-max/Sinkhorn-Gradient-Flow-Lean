module
public import SinkhornGradientFlow.Background.CutRowTrunc
public import SinkhornGradientFlow.Background.Residual
import SinkhornGradientFlow.Background.CutSitesC

/-! # The error of the truncated heat integral

Support for N141 (manuscript, l. 6500-6540): the difference of the truncated and the full heat integral as one Gaussian superposition, its
derivatives, the moment of `β`, and the distance of exterior points. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d : ℕ}

/-- a weight whose product with the Gaussian decays like a Gaussian has all moments relative to the Gaussian -/
theorem hasTail_of_decay {χ : E d → ℝ} (hχ : Measurable χ) {B b : ℝ} (hb : 0 < b) (h : ∀ w, gauss w * |χ w| ≤ B * Real.exp (-(b * ‖w‖ ^ 2))) :
    HasTail (volume : Measure (E d)) (fun w => w) χ := by
  refine ⟨measurable_id.aestronglyMeasurable, hχ.aestronglyMeasurable, fun r => ?_⟩
  refine ((integrable_exp_neg_mul_sq (V := E d) (half_pos hb)).const_mul (Real.exp (r ^ 2 / (2 * b)) * B)).mono'
    (Measurable.aestronglyMeasurable (by have := (continuous_gauss (V := E d)).measurable; fun_prop)) (ae_of_all _ fun w => ?_)
  have hB : 0 ≤ B * Real.exp (-(b * ‖w‖ ^ 2)) := le_trans (mul_nonneg (gauss_pos w).le (abs_nonneg _)) (h w)
  rw [Real.norm_of_nonneg (by have := (gauss_pos w).le; positivity), Real.norm_eq_abs]
  have h1 : r * ‖w‖ ≤ r ^ 2 / (2 * b) + b / 2 * ‖w‖ ^ 2 := by
    have : r ^ 2 / (2 * b) + b / 2 * ‖w‖ ^ 2 - r * ‖w‖ = (r - b * ‖w‖) ^ 2 / (2 * b) := by field_simp; ring
    linarith [show 0 ≤ (r - b * ‖w‖) ^ 2 / (2 * b) by positivity]
  calc _ ≤ Real.exp (r ^ 2 / (2 * b) + b / 2 * ‖w‖ ^ 2) * (B * Real.exp (-(b * ‖w‖ ^ 2))) :=
        mul_le_mul (Real.exp_le_exp.2 h1) (h w) (mul_nonneg (gauss_pos w).le (abs_nonneg _)) (Real.exp_pos _).le
    _ = Real.exp (r ^ 2 / (2 * b)) * B * (Real.exp (b / 2 * ‖w‖ ^ 2) * Real.exp (-(b * ‖w‖ ^ 2))) := by rw [Real.exp_add]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- the derivatives at one point, from a bound of the weighted Gaussian around that point -/
theorem exists_jets_gconv (k : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ I : ℝ, 0 ≤ I ∧ ∀ χ : E d → ℝ, HasTail (volume : Measure (E d)) (fun w => w) χ → ∀ (M : ℝ) (y : E d),
    (∀ w, gauss (y - w) * |χ w| ≤ M * Real.exp (-(κ * ‖w - y‖ ^ 2))) → ∀ i ≤ k, ‖iteratedFDeriv ℝ i (gconv volume (fun w => w) χ) y‖ ≤ I * M := by
  set H : E d → ℝ := fun x => (1 + ‖x‖) ^ k * Real.exp (-(κ * ‖x‖ ^ 2)) with hH
  have hHi : Integrable H := by
    refine ((integrable_exp_neg_mul_sq (V := E d) (half_pos hκ)).const_mul (Real.exp (k ^ 2 / (4 * (κ / 2))))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ Real.exp (k ^ 2 / (4 * (κ / 2))) * Real.exp (κ / 2 * ‖x‖ ^ 2) * Real.exp (-(κ * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (one_add_pow_le_exp k (half_pos hκ) (norm_nonneg _)) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hI : 0 ≤ ∫ x, H x := integral_nonneg fun x => by positivity
  refine ⟨2 ^ k * k.factorial * ∫ x, H x, by positivity, fun χ hχ M y h i hi => (norm_iteratedFDeriv_gconv_le hχ i y).trans ?_⟩
  have hM : 0 ≤ M := by
    have := (mul_nonneg (gauss_pos (y - y)).le (abs_nonneg _)).trans (h y)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have h1 : ∫ w, (1 + ‖w - y‖) ^ i * (gauss (y - w) * ‖χ w‖) ≤ M * ∫ x, H x := by
    rw [← integral_const_mul, ← integral_sub_right_eq_self (fun x => M * H x) y]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => by have := (gauss_pos (y - w)).le; positivity) ((hHi.const_mul M).comp_sub_right y) (ae_of_all _ fun w => ?_)
    have h2 : (1 + ‖w - y‖) ^ i ≤ (1 + ‖w - y‖) ^ k := pow_le_pow_right₀ (by linarith [norm_nonneg (w - y)]) hi
    calc _ ≤ (1 + ‖w - y‖) ^ k * (M * Real.exp (-(κ * ‖w - y‖ ^ 2))) :=
          mul_le_mul h2 (h w) (mul_nonneg (gauss_pos _).le (abs_nonneg _)) (by positivity)
      _ = _ := by rw [hH]; ring
  have h3 : (2 : ℝ) ^ i * i.factorial ≤ 2 ^ k * k.factorial :=
    mul_le_mul (pow_le_pow_right₀ one_le_two hi) (by exact_mod_cast Nat.factorial_le hi) (by positivity) (by positivity)
  calc _ ≤ 2 ^ k * k.factorial * (M * ∫ x, H x) := mul_le_mul h3 h1 (integral_nonneg fun w => by have := (gauss_pos (y - w)).le; positivity) (by positivity)
    _ = _ := by ring
end SGF.Cut

namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- the truncation error as one Gaussian superposition; and the moment of `β` -/
theorem heat_difference (hF : Full D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∃ b : ℝ, 0 < b ∧ Integrable fun w => D.βd ϑ a X e w * Real.exp (b * ‖w‖ ^ 2)) ∧
      HasTail (volume : Measure (E d)) (fun w => w) (truncError (dgL D.α) (D.cX ϑ a X e) (D.ρ a X) (D.ρR a X)) ∧
      ∀ z, Real.exp (-‖D.Az z‖ ^ 2 / 2) * D.FD ϑ a X e z - heat 1 (D.cX ϑ a X e) (D.Az z) =
        gconv volume (fun w => w) (truncError (dgL D.α) (D.cX ϑ a X e) (D.ρ a X) (D.ρR a X)) (D.Az z) := by
  have hD := hF.ok
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  obtain ⟨b, hb, hB⟩ := hD.density_bound ϑ
  obtain ⟨C', hC'⟩ := hD.sums_facts
  filter_upwards [hB, cX_facts hF hU, hD.density_analytic ϑ, truncated_transforms hF ⟨1, one_pos⟩, hC'] with a ⟨C, hC, h1⟩ h2 h3 h4 ⟨_, m, R, hm, _, h5⟩ X hX e he
  obtain ⟨k1, k2, k3⟩ := h2 X hX e he
  obtain ⟨k4, k5⟩ := h3 X hX e k1 k2
  obtain ⟨r1, r2, r3, -, -⟩ := h5 X hX
  have k6 := h1 X hX e _ k3
  have hρ : ∀ y, 0 < D.ρR a X y := fun y => (mul_pos hm (Real.exp_pos _)).trans_le (r3 y)
  have hc := gaussConst_pos (V := E d)
  have hA : Continuous D.Az := (dgL D.α).continuous
  have hcc : Continuous (D.cX ϑ a X e) := k1.continuous
  have c1 : Continuous fun w => D.ρ a X (D.Az w) := r1.continuous.comp hA
  have c2 : Continuous fun w => D.ρR a X (D.Az w) := r2.continuous.comp hA
  have cT : Continuous (truncFactor (dgL D.α) (D.cX ϑ a X e) (D.ρ a X) (D.ρR a X)) := hcc.mul (c1.div₀ c2 fun w => (hρ _).ne')
  have t1 : HasTail (volume : Measure (E d)) (fun w => w) fun w => gaussConst (E d) * truncFactor (dgL D.α) (D.cX ϑ a X e) (D.ρ a X) (D.ρR a X) w := by
    refine Cut.hasTail_of_decay (cT.const_mul _).measurable hb fun w => (le_of_eq ?_).trans (k6 w)
    have e1 : D.βd ϑ a X e w = gauss w * (gaussConst (E d) * truncFactor (dgL D.α) (D.cX ϑ a X e) (D.ρ a X) (D.ρR a X) w) := by
      rw [Data.βd, truncFactor, Cut.g_eq_gaussConst]; simp only [dgL_apply, Data.Az]; ring
    rw [e1, abs_mul (gauss w), abs_of_pos (gauss_pos w)]
  have t2 : HasTail (volume : Measure (E d)) (fun w => w) fun w => gaussConst (E d) * D.cX ϑ a X e w := by
    refine Cut.hasTail_of_decay (hcc.const_mul _).measurable (b := 1 / 2) (by norm_num) (B := gaussConst (E d) * (U + 1)) fun w => ?_
    rw [abs_mul, abs_of_pos hc, mul_comm (gauss w)]
    have e2 : gauss w = Real.exp (-(1 / 2 * ‖w‖ ^ 2)) := by rw [gauss]; congr 1; ring
    rw [e2]
    gcongr; exact k3 w
  have hi : ∀ f : E d → ℝ, HasTail (volume : Measure (E d)) (fun w => w) f → ∀ y, Integrable fun w => gauss (y - w) * f w := fun f h y => by
    have h1 := h.integrable y 0
    simp only [zero_mul, Real.exp_zero, one_mul] at h1
    refine h1.mono' ((continuous_gauss.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub h.1)).mul h.2.1) (ae_of_all _ fun j => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gauss_pos _).le]
  have et : truncError (dgL D.α) (D.cX ϑ a X e) (D.ρ a X) (D.ρR a X) = fun w =>
      gaussConst (E d) * truncFactor (dgL D.α) (D.cX ϑ a X e) (D.ρ a X) (D.ρR a X) w - gaussConst (E d) * D.cX ϑ a X e w := by
    funext w
    have := (hρ (dgL D.α w)).ne'
    rw [truncError, truncFactor]; field_simp
  refine ⟨⟨b / 2, half_pos hb, ?_⟩, ?_, fun z => ?_⟩
  · refine ((integrable_exp_neg_mul_sq (V := E d) (half_pos hb)).const_mul (C * (U + 1))).mono' (by have := k4.continuous; fun_prop) (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    calc _ ≤ C * (U + 1) * Real.exp (-(b * ‖w‖ ^ 2)) * Real.exp (b / 2 * ‖w‖ ^ 2) := by gcongr; exact k6 w
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [et]
    refine ⟨t1.1, t1.2.1.sub t2.2.1, fun r => ?_⟩
    refine ((t1.2.2 r).add (t2.2.2 r)).mono' ?_ (ae_of_all _ fun w => ?_)
    · exact ((Measurable.aestronglyMeasurable (by fun_prop)).mul (continuous_gauss.aestronglyMeasurable.mul (t1.2.1.sub t2.2.1).norm))
    · have := (gauss_pos w).le
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add, ← mul_add]
      gcongr; exact norm_sub_le _ _
  · rw [((h4 X hX e he).2 z).2.2.2, heat_eq_gconv, gconv, gconv, et]
    simp only [mul_sub]
    rw [integral_sub (hi _ t1 _) (hi _ t2 _)]
    congr 2; funext w
    have e3 : g (w - D.Az z) = gaussConst (E d) * gauss (D.Az z - w) := by rw [Cut.g_eq_gaussConst, gauss_sub_comm]
    rw [e3, truncFactor]; simp only [dgL_apply, Data.Az]; ring

/-- a point outside of the box of size `v R` is far from `A z` for `z` in the box -/
theorem exterior_far (hF : Full D ϑ χ) {v : ℝ} (hv : 1 < v) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z ∈ D.box a, ∀ w : E d, (∃ i, v * D.R a < |w i|) →
    (v - 1) / 2 * D.R a ≤ ‖w - D.Az z‖ := by
  have hD := hF.ok
  obtain ⟨W, hW⟩ := hD.exists_node
  have hB := hD.B₀_pos
  filter_upwards [hW, eventually_small (show 0 < (v - 1) * D.B₀ / 4 by have : 0 < v - 1 := sub_pos.2 hv; positivity)] with a ⟨ha, ha1, hr, _, _⟩ h1 z hz w ⟨i, hi⟩
  have h2 : 4 * D.r a ≤ (v - 1) * D.R a := by
    have h3 : 4 ≤ (v - 1) * D.R a := by
      rw [Data.R, ← mul_div_assoc, le_div_iff₀ ha]; linarith [h1.2]
    linarith
  have h4 : |D.α i * z i| ≤ D.R a + 2 * D.r a := by
    rw [abs_mul, abs_of_pos (hD.α_mem i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hD.α_mem i).2.le).trans (hz i)
  have h5 := abs_apply_le_norm (w - D.Az z) i
  have h6 : (w - D.Az z) i = w i - D.α i * z i := rfl
  rw [h6] at h5
  have h7 := abs_sub_abs_le_abs_sub (w i) (D.α i * z i)
  linarith
end SGF.Arr
