module
public import SinkhornGradientFlow.Background.CutDefs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion

/-! # The kernels of the smooth cutoffs

Support for the two Fourier estimates (manuscript, l. 6382-6385 and l. 10064-10069). The kernel of the multiplier
`φ(aξ)` is `a^{-d} K(x/a)` with a Schwartz function `K`, so all its derivatives decay faster than any power. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr SchwartzMap
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff FourierTransform
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {φ : E d → ℝ} {s s' : ℝ}

/-- the plane wave integral of a smooth function with compact support is a Schwartz function, with the Fourier transform known -/
theorem exists_schwartz_wave {ψ : E d → ℂ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) : ∃ k : 𝓢(E d, ℂ),
    ∀ x, k x = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ := by
  let f : 𝓢(E d, ℂ) := h2.toSchwartzMap h1
  have hπ : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by positivity
  let A : E d ≃L[ℝ] E d := ContinuousLinearEquiv.smulLeft (Units.mk0 _ hπ)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕⁻ f), fun x => ?_⟩
  have h3 : (𝓕⁻ f) ((2 * Real.pi)⁻¹ • x) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [smul_eq_mul, real_inner_smul_right, f, HasCompactSupport.toSchwartzMap_toFun]
    congr 2
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  exact h3

theorem _root_.SGF.Arr.IsSymbol.hasCompactSupport (hφ : IsSymbol φ s s') : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E d) s') fun x hx => hφ.zero x (by
    simp only [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

theorem _root_.SGF.Arr.IsSymbol.exists_bound (hφ : IsSymbol φ s s') : ∃ U : ℝ, 1 ≤ U ∧ ∀ ξ, |φ ξ| ≤ U := by
  obtain ⟨U, hU⟩ := hφ.smooth.continuous.bounded_above_of_compact_support hφ.hasCompactSupport
  exact ⟨max U 1, le_max_right _ _, fun ξ => (hU ξ).trans (le_max_left _ _)⟩

/-- the amplitude of the kernel at scale `a` -/
theorem _root_.SGF.Arr.IsSymbol.scaled (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) : IsSymbol (fun ξ => φ (a • ξ)) (s / a) (s' / a) := by
  have hn : ∀ ξ : E d, ‖a • ξ‖ = a * ‖ξ‖ := fun ξ => by rw [norm_smul, Real.norm_of_nonneg ha.le]
  refine ⟨hφ.smooth.comp (contDiff_const_smul a), fun ξ ξ' h => hφ.radial _ _ (by rw [hn, hn, h]), fun ξ h => hφ.one _ ?_, fun ξ h => hφ.zero _ ?_⟩
  · rw [hn, mul_comm]; exact (le_div_iff₀ ha).1 h
  · rw [hn, mul_comm]; exact (div_le_iff₀ ha).1 h

theorem _root_.SGF.Arr.IsSymbol.integrable_mul (hφ : IsSymbol φ s s') {c : E d → ℂ} (hc : Continuous c) : Integrable (fun ξ => c ξ * φ ξ) :=
  (hc.mul (Complex.continuous_ofReal.comp hφ.smooth.continuous)).integrable_of_hasCompactSupport
    ((hφ.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_left)

/-- the kernel as the real part of a plane wave integral -/
theorem ker_eq_re (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (x : E d) :
    ker φ a x = (2 * Real.pi) ^ (-(d : ℝ)) * (∫ ξ : E d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * φ (a • ξ)).re := by
  rw [ker]; congr 1
  have hi := (hφ.scaled ha).integrable_mul (c := fun ξ => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ))) (by fun_prop)
  have h := integral_re hi
  simp only [RCLike.re_eq_complex_re] at h
  rw [← h]; congr 1; funext ξ
  rw [Complex.re_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, mul_comm]

/-- the kernel is even in the symbol: the imaginary part of the plane wave integral vanishes -/
theorem ker_eq_integral (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (x : E d) :
    (ker φ a x : ℂ) = ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) * ∫ ξ : E d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * φ (a • ξ) := by
  rw [ker_eq_re hφ ha, Complex.ofReal_mul]; congr 1
  set F := ∫ ξ : E d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * φ (a • ξ) with hF
  have h : (starRingEnd ℂ) F = F := by
    rw [hF, ← integral_conj, ← integral_neg_eq_self]
    congr 1; funext ξ
    have h1 : φ (a • -ξ) = φ (a • ξ) := hφ.radial _ _ (by rw [smul_neg, norm_neg])
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, h1, inner_neg_left]
    push_cast; congr 2; ring
  exact Complex.conj_eq_iff_re.1 h

theorem ker_scale (φ : E d → ℝ) {a : ℝ} (ha : 0 < a) (x : E d) : ker φ a x = a⁻¹ ^ d * ker φ 1 (a⁻¹ • x) := by
  rw [ker, ker, ← mul_assoc, mul_comm (a⁻¹ ^ d), mul_assoc]; congr 1
  have h := Measure.integral_comp_smul (volume : Measure (E d)) (fun ξ => φ ξ * Real.cos ⟪ξ, a⁻¹ • x⟫) a
  have h1 : ∀ ξ : E d, ⟪a • ξ, a⁻¹ • x⟫ = ⟪ξ, x⟫ := fun ξ => by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  simp only [h1] at h
  simp only [one_smul]
  rw [h, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, inv_pow]

private theorem ker_one (hφ : IsSymbol φ s s') : ∃ k : 𝓢(E d, ℂ), ∀ x, ker φ 1 x = (2 * Real.pi) ^ (-(d : ℝ)) * (k x).re := by
  obtain ⟨k, hk⟩ := exists_schwartz_wave (ψ := fun ξ => (φ ξ : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ.smooth)
    (hφ.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero)
  exact ⟨k, fun x => by rw [ker_eq_re hφ one_pos, hk]; simp only [one_smul]⟩

theorem contDiff_ker (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (ker φ a) := by
  obtain ⟨k, hk⟩ := ker_one hφ
  have h : ker φ a = fun x => a⁻¹ ^ d * ((2 * Real.pi) ^ (-(d : ℝ)) * Complex.reCLM (k (a⁻¹ • x))) := by
    funext x; rw [ker_scale φ ha, hk]; rfl
  rw [h]
  exact contDiff_const.mul (contDiff_const.mul (Complex.reCLM.contDiff.comp ((k.smooth ⊤).comp (contDiff_const_smul _))))

/-- **l. 6382-6385**, all powers of decay -/
theorem ker_decay (hφ : IsSymbol φ s s') (n j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ x : E d,
    ‖iteratedFDeriv ℝ j (ker φ a) x‖ ≤ C * a⁻¹ ^ (d + j) * (1 + ‖x‖ / a)⁻¹ ^ n := by
  obtain ⟨k, hk⟩ := ker_one hφ
  set S := 2 ^ n * (Finset.Iic (n, j)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) k with hS
  have hS0 : 0 ≤ S := by positivity
  have h1 : ∀ x, ‖iteratedFDeriv ℝ j (ker φ 1) x‖ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * S * (1 + ‖x‖)⁻¹ ^ n := fun x => by
    have e : ker φ 1 = (2 * Real.pi) ^ (-(d : ℝ)) • (Complex.reCLM ∘ k) := by funext x; rw [hk]; rfl
    have h2 : ContDiffAt ℝ j (Complex.reCLM ∘ k) x := (Complex.reCLM.contDiff.comp (k.smooth j)).contDiffAt
    rw [e, iteratedFDeriv_const_smul_apply h2, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    gcongr
    have h3 := Complex.reCLM.norm_iteratedFDeriv_comp_left (n := j) (N := j) (x := x) (k.smooth j).contDiffAt le_rfl
    rw [Complex.reCLM_norm, one_mul] at h3
    refine h3.trans ?_
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, j)) le_rfl le_rfl k x
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ)) * S + 1, by positivity, fun a ha x => ?_⟩
  let A : E d →L[ℝ] E d := a⁻¹ • ContinuousLinearMap.id ℝ (E d)
  have hA : ‖A‖ ≤ a⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans_eq (mul_one _)
  have e : ker φ a = a⁻¹ ^ d • (ker φ 1 ∘ A) := by funext x; rw [ker_scale φ ha]; rfl
  have h2 : ContDiff ℝ j (ker φ 1 ∘ A) := ((contDiff_ker hφ one_pos).of_le (by exact_mod_cast le_top)).comp A.contDiff
  rw [e, iteratedFDeriv_const_smul_apply h2.contDiffAt, norm_smul, Real.norm_of_nonneg (by positivity),
    A.iteratedFDeriv_comp_right (contDiff_ker hφ one_pos) x (by exact_mod_cast le_top)]
  have h3 := (iteratedFDeriv ℝ j (ker φ 1) (A x)).norm_compContinuousLinearMap_le fun _ => A
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  have h4 : ‖A x‖ = ‖x‖ / a := by
    change ‖a⁻¹ • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  have h5 := h1 (A x)
  rw [h4] at h5
  have hP : (0 : ℝ) ≤ (1 + ‖x‖ / a)⁻¹ ^ n := by positivity
  calc _ ≤ a⁻¹ ^ d * (((2 * Real.pi) ^ (-(d : ℝ)) * S * (1 + ‖x‖ / a)⁻¹ ^ n) * a⁻¹ ^ j) := by
        gcongr
        exact h3.trans (mul_le_mul h5 (pow_le_pow_left₀ (norm_nonneg _) hA _) (by positivity) (by positivity))
    _ = (2 * Real.pi) ^ (-(d : ℝ)) * S * a⁻¹ ^ (d + j) * (1 + ‖x‖ / a)⁻¹ ^ n := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; linarith

theorem ker_abs_le (hφ : IsSymbol φ s s') (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ x : E d, |ker φ a x| ≤ C * a⁻¹ ^ d * (1 + ‖x‖ / a)⁻¹ ^ n := by
  obtain ⟨C, hC, h⟩ := ker_decay hφ n 0
  exact ⟨C, hC, fun a ha x => by simpa using h a ha x⟩
end SGF.Cut
