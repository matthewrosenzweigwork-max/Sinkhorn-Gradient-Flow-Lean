module
public import SinkhornGradientFlow.Background.CutSmooth
public import SinkhornGradientFlow.Background.CutInverse
public import SinkhornGradientFlow.Background.CutOmit
public import SinkhornGradientFlow.Background.Residual

/-! # Gaussian convolution of the kernels

Support for the second Fourier estimate and for the cutoff `Ψ` (manuscript, l. 6382-6425, l. 6489-6500, l. 10064-10103).
Gaussian averages keep polynomial decay, the convolution of a kernel with the Gaussian density has the symbol
`φ(aξ) e^{-|ξ|²/2}`, and the convolution of the kernel with `ρ_X` is taken site by site. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {φ : E d → ℝ} {s s' : ℝ}

/-- a Gaussian average of polynomial weights has the same decay -/
theorem exists_gauss_weight (p n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ y z : E d, Integrable (fun x => (1 + ‖x - y‖) ^ p * gauss (y - x) * (1 + ‖x - z‖)⁻¹ ^ n) ∧
    ∫ x, (1 + ‖x - y‖) ^ p * gauss (y - x) * (1 + ‖x - z‖)⁻¹ ^ n ≤ C * (1 + ‖y - z‖)⁻¹ ^ n := by
  obtain ⟨C, hC, h⟩ := exists_pow_mul_gauss_le (d := d) (p + n)
  have hi : Integrable fun x : E d => Real.exp (-(1 / 4 * ‖x‖ ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
  set I := ∫ x : E d, Real.exp (-(1 / 4 * ‖x‖ ^ 2)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => (Real.exp_pos _).le
  refine ⟨C * I + 1, by positivity, fun y z => ?_⟩
  have hle : ∀ x, (1 + ‖x - y‖) ^ p * gauss (y - x) * (1 + ‖x - z‖)⁻¹ ^ n ≤ C * (1 + ‖y - z‖)⁻¹ ^ n * Real.exp (-(1 / 4 * ‖x - y‖ ^ 2)) := fun x => by
    have hg := gauss_pos (y - x)
    have h1 : (1 + ‖x - z‖)⁻¹ ≤ (1 + ‖x - y‖) * (1 + ‖y - z‖)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      have := norm_add_le (y - x) (x - z)
      rw [sub_add_sub_cancel, norm_sub_rev y x] at this
      nlinarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg (x - z))]
    have h2 := h (x - y)
    rw [gauss_sub_comm x y] at h2
    calc _ ≤ (1 + ‖x - y‖) ^ p * gauss (y - x) * ((1 + ‖x - y‖) * (1 + ‖y - z‖)⁻¹) ^ n := by gcongr
      _ = (1 + ‖y - z‖)⁻¹ ^ n * ((1 + ‖x - y‖) ^ (p + n) * gauss (y - x)) := by rw [mul_pow, pow_add]; ring
      _ ≤ (1 + ‖y - z‖)⁻¹ ^ n * (C * Real.exp (-(1 / 4 * ‖x - y‖ ^ 2))) := by gcongr
      _ = _ := by ring
  have hi2 : Integrable fun x : E d => C * (1 + ‖y - z‖)⁻¹ ^ n * Real.exp (-(1 / 4 * ‖x - y‖ ^ 2)) := (hi.comp_sub_right y).const_mul _
  have h0 : ∀ x, 0 ≤ (1 + ‖x - y‖) ^ p * gauss (y - x) * (1 + ‖x - z‖)⁻¹ ^ n := fun x => by have := gauss_pos (y - x); positivity
  have hc : Continuous fun x : E d => (1 + ‖x - y‖) ^ p * gauss (y - x) * (1 + ‖x - z‖)⁻¹ ^ n := by
    have : Continuous fun x : E d => gauss (y - x) := continuous_gauss.comp (by fun_prop)
    have h3 : Continuous fun x : E d => (1 + ‖x - z‖)⁻¹ := Continuous.inv₀ (by fun_prop) fun x => by positivity
    fun_prop
  have hi3 := hi2.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  refine ⟨hi3, (integral_mono hi3 hi2 hle).trans ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : E d => Real.exp (-(1 / 4 * ‖x‖ ^ 2))) y]
  have : 0 ≤ (1 + ‖y - z‖)⁻¹ ^ n := by positivity
  nlinarith

theorem integrable_gauss_vol : Integrable fun x : E d => gauss x := by
  refine (integrable_exp_neg_mul_sq (V := E d) (c := 1 / 2) (by norm_num)).congr (ae_of_all _ fun x => ?_)
  simp only [gauss]; congr 1; ring

theorem _root_.SGF.FactorRep.abs_le {ν : Measure (E d)} {θ : E d → ℂ} {K : ℝ} {u : E d → ℝ} (h : FactorRep ν θ K u) (z : E d) : |u z| ≤ ν.real univ :=
  h.hasBand.abs_le h.K_nonneg measureReal_nonneg z

theorem gaussConst_eq (d : ℕ) : gaussConst (E d) = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by rw [gaussConst, finrank_euclideanSpace_fin]

/-- the symbol of the kernel after a Gaussian convolution -/
@[expose] def gsym (φ : E d → ℝ) (a : ℝ) (ξ : E d) : ℂ := (φ (a • ξ) : ℂ) * gauss ξ

theorem contDiff_gsym (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (gsym φ a) :=
  (hφ.contDiff_coe ha).mul (Complex.ofRealCLM.contDiff.comp contDiff_gauss)

theorem hasCompactSupport_gsym (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) : HasCompactSupport (gsym φ a) := (hφ.hasCompactSupport_coe ha).mul_right

/-- the heat transform of a shifted kernel -/
theorem heat_ker (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (y z : E d) : heat 1 (fun x => ker φ a (x - z)) y = kwave (gsym φ a) (y - z) := by
  set π' : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) with hπ'
  have hψi : Integrable fun ξ : E d => (φ (a • ξ) : ℂ) := (hφ.contDiff_coe ha).continuous.integrable_of_hasCompactSupport (hφ.hasCompactSupport_coe ha)
  have e : ker φ a = rwave volume (fun ξ : E d => ξ) (fun ξ => (π' : ℂ) * φ (a • ξ)) := by
    funext x
    rw [ker_eq_re hφ ha, rwave, wave, ← Complex.re_ofReal_mul, ← integral_const_mul]
    congr 2; funext ξ; ring
  have h1 := heat_rwave (M := (volume : Measure (E d))) (S := fun ξ : E d => ξ) (C := fun ξ => (π' : ℂ) * φ (a • ξ)) measurable_id (hψi.const_mul _) (y - z)
  have h2 : heat 1 (fun x => ker φ a (x - z)) y = heat 1 (ker φ a) (y - z) := by
    unfold heat; congr 1; funext x; rw [sub_add_eq_add_sub]
  rw [h2, e, h1, rwave, wave, kwave, ← Complex.re_ofReal_mul, ← integral_const_mul]
  congr 2; funext ξ
  rw [gsym]; ring

/-- the convolution of the kernel with the Gaussian density -/
theorem ker_conv_g (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (y z : E d) : ∫ x, ker φ a (y - x) * g (x - z) = kwave (gsym φ a) (y - z) := by
  rw [← heat_ker hφ ha, heat_eq_gconv, gconv, ← integral_sub_left_eq_self (fun x => gauss (y - x) * (gaussConst (E d) * ker φ a (x - z))) volume (y + z)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [g_eq_gauss, gaussConst_eq, show y - (y + z - x) = x - z by abel, show y + z - x - z = y - x by abel]; ring

variable {ι : Type*} [Countable ι] {m : ι → ℝ} {z : ι → E d} {B : ℝ}

/-- the convolution of the kernel with `ρ_X`, site by site -/
theorem Spread.cutoff (h : Spread m z B) (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {u : E d → ℝ} {U : ℝ} (hu : ∀ z, |u z| ≤ U) (y : E d) :
    HasSum (fun j => m j * (u (z j) * kwave (gsym φ a) (y - z j))) (∫ x, ker φ a (y - x) * ∑' j, m j * (u (z j) * g (x - z j))) := by
  obtain ⟨C, hC, hk⟩ := ker_abs_le hφ (d + 1)
  obtain ⟨C₂, hC₂, hw⟩ := exists_gauss_weight (d := d) 0 (d + 1)
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hle : ∀ j x, ‖ker φ a (y - x) * g (x - z j)‖ ≤ C * a⁻¹ ^ d * c * ((1 + ‖x - z j‖) ^ 0 * gauss (z j - x) * (1 + ‖x - y‖)⁻¹ ^ (d + 1)) := fun j x => by
    have hg := gauss_pos (z j - x)
    rw [norm_mul, Real.norm_of_nonneg (g_pos _).le, g_eq_gauss, gauss_sub_comm x, Real.norm_eq_abs, pow_zero, one_mul]
    have h1 : (1 + ‖y - x‖ / a)⁻¹ ^ (d + 1) ≤ (1 + ‖x - y‖)⁻¹ ^ (d + 1) := by
      rw [norm_sub_rev y x]; gcongr; exact le_div_self (norm_nonneg _) ha ha1
    calc _ ≤ C * a⁻¹ ^ d * (1 + ‖x - y‖)⁻¹ ^ (d + 1) * (c * gauss (z j - x)) := by gcongr; exact (hk a ha _).trans (by gcongr)
      _ = _ := by ring
  have hcont : ∀ j, Continuous fun x => ker φ a (y - x) * g (x - z j) := fun j =>
    ((contDiff_ker hφ ha).continuous.comp (by fun_prop)).mul ((contDiff_g (n := 0)).continuous.comp (by fun_prop))
  have hi : ∀ j, Integrable fun x => ker φ a (y - x) * g (x - z j) := fun j =>
    ((hw (z j) y).1.const_mul _).mono' (hcont j).aestronglyMeasurable (ae_of_all _ (hle j))
  have hn : ∀ j, ∫ x, ‖ker φ a (y - x) * g (x - z j)‖ ≤ C * a⁻¹ ^ d * c * (C₂ * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) := fun j => by
    refine (integral_mono (hi j).norm ((hw (z j) y).1.const_mul _) (hle j)).trans ?_
    rw [integral_const_mul, norm_sub_rev y]
    gcongr; exact (hw (z j) y).2
  have h1 := hasSum_integral_of_summable_integral_norm (F := fun j x => m j * u (z j) * (ker φ a (y - x) * g (x - z j))) (μ := volume) (fun j => (hi j).const_mul _) (by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => ?_) ((h.weight y).1.mul_left (U * (C * a⁻¹ ^ d * c * C₂)))
    have hm := h.mass_nonneg j
    simp_rw [norm_mul (m j * u (z j))]
    rw [integral_const_mul, norm_mul, Real.norm_of_nonneg hm, Real.norm_eq_abs]
    calc _ ≤ m j * U * (C * a⁻¹ ^ d * c * (C₂ * (1 + ‖y - z j‖)⁻¹ ^ (d + 1))) := by gcongr; exacts [hu _, hn j]
      _ = _ := by ring)
  have e1 : ∀ j, ∫ x, m j * u (z j) * (ker φ a (y - x) * g (x - z j)) = m j * (u (z j) * kwave (gsym φ a) (y - z j)) := fun j => by
    rw [integral_const_mul, ker_conv_g hφ ha]; ring
  have e2 : ∫ x, ∑' j, m j * u (z j) * (ker φ a (y - x) * g (x - z j)) = ∫ x, ker φ a (y - x) * ∑' j, m j * (u (z j) * g (x - z j)) := by
    congr 1; funext x
    rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
  rw [← e2]
  exact h1.congr_fun fun j => (e1 j).symm
end SGF.Cut
