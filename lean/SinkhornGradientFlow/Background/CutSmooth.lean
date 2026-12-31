module
public import SinkhornGradientFlow.Background.CutLattice

/-! # The band of the smooth cutoff

Support for the finite Fourier measures (manuscript, l. 6489-6500 and l. 10064-10103). The motion of finitely many sites
changes a sum of kernels by a finite sum of differences of two kernels, whose frequency amplitudes are explicit. Hence
`T_a μ_X` has a band `|ξ| ≤ s'/a`, with total variation at most `C (1 + a^{-d} ∑ mass)` over the moved sites. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d N : ℕ}

theorem norm_plane_neg (s y : E d) : ‖Complex.exp (-(Complex.I * (⟪s, y⟫ : ℝ)))‖ = 1 := by
  have := norm_plane (-s) y
  rwa [inner_neg_left, Complex.ofReal_neg, mul_neg] at this

/-- the difference of two shifted kernels with weights -/
theorem hasBand_kwave_sub {ψ : E d → ℂ} (hψ : Integrable ψ) {R D c c' : ℝ} {z z' : E d} (hR : ∀ ξ, ψ ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hD : ∀ ξ, ψ ξ ≠ 0 → ‖(c' : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, z'⟫ : ℝ))) - c * Complex.exp (-(Complex.I * (⟪ξ, z⟫ : ℝ)))‖ ≤ D) :
    HasBand R ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ ξ, ‖ψ ξ‖) * D) (fun y => c' * kwave ψ (y - z') - c * kwave ψ (y - z)) := by
  set π' : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) with hπ'
  have hπ0 : 0 ≤ π' := by positivity
  let q : E d → ℂ := fun ξ => (c' : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, z'⟫ : ℝ))) - c * Complex.exp (-(Complex.I * (⟪ξ, z⟫ : ℝ)))
  have hq : Continuous q := by fun_prop
  have hle : ∀ ξ, ‖(π' : ℂ) * (q ξ * ψ ξ)‖ ≤ π' * D * ‖ψ ξ‖ := fun ξ => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hπ0
    rcases eq_or_ne (ψ ξ) 0 with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hD ξ h) (norm_nonneg _)
  have hC : Integrable fun ξ => (π' : ℂ) * (q ξ * ψ ξ) :=
    (hψ.norm.const_mul (π' * D)).mono' ((hq.aestronglyMeasurable.mul hψ.1).const_mul _) (ae_of_all _ hle)
  have h := hasBand_re (S := fun ξ : E d => ξ) measurable_id hC (ae_of_all _ fun ξ h => hR ξ fun h0 => h (by rw [h0]; ring))
    ((integral_mono hC.norm (hψ.norm.const_mul _) hle).trans_eq (integral_const_mul _ _))
  have e : rwave volume (fun ξ : E d => ξ) (fun ξ => (π' : ℂ) * (q ξ * ψ ξ)) = fun y => c' * kwave ψ (y - z') - c * kwave ψ (y - z) := by
    funext y
    have h1 : ∀ x : E d, Integrable fun ξ => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ := fun x =>
      integrable_wave_integrand (S := fun ξ : E d => ξ) measurable_id.aestronglyMeasurable hψ x
    have h2 : wave volume (fun ξ : E d => ξ) (fun ξ => (π' : ℂ) * (q ξ * ψ ξ)) y =
        ((c' * π' : ℝ) : ℂ) * (∫ ξ, Complex.exp (Complex.I * (⟪ξ, y - z'⟫ : ℝ)) * ψ ξ) - ((c * π' : ℝ) : ℂ) * ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y - z⟫ : ℝ)) * ψ ξ := by
      rw [wave, ← integral_const_mul, ← integral_const_mul, ← integral_sub ((h1 _).const_mul _) ((h1 _).const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      have h3 : ∀ z : E d, Complex.exp (Complex.I * (⟪ξ, y - z⟫ : ℝ)) = Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * Complex.exp (-(Complex.I * (⟪ξ, z⟫ : ℝ))) := fun z => by
        rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
      simp only [h3, q]; push_cast; ring
    rw [rwave, h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, kwave, kwave]; ring
  rw [← e, mul_right_comm]; exact h

/-- the motion of finitely many sites in a sum of kernels -/
theorem tsum_moved {ι : Type*} {f f' : ι → ℝ} (F : Finset ι) (hf : Summable f) (h : ∀ j ∉ F, f' j = f j) :
    ∑' j, f' j = ∑' j, f j + ∑ j ∈ F, (f' j - f j) := by
  have h1 : HasSum (fun j => f' j - f j) (∑ j ∈ F, (f' j - f j)) := hasSum_sum_of_ne_finset_zero fun j hj => by rw [h j hj, sub_self]
  have h2 := hf.hasSum.add h1
  simp only [add_sub_cancel] at h2
  exact h2.tsum_eq

theorem norm_coe_symbol {φ : E d → ℝ} (ξ : E d) : ‖(φ ξ : ℂ)‖ = |φ ξ| := by rw [Complex.norm_real, Real.norm_eq_abs]

theorem _root_.SGF.Arr.IsSymbol.pos_outer {φ : E d → ℝ} {s s' : ℝ} (hφ : IsSymbol φ s s') (hs : 0 < s) : 0 < s' := by
  by_contra h
  have h1 := hφ.zero 0 (by simpa using h)
  rw [hφ.one 0 (by simpa using hs.le)] at h1
  exact one_ne_zero h1

theorem _root_.SGF.Arr.IsSymbol.contDiff_coe {φ : E d → ℝ} {s s' : ℝ} (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ fun ξ => (φ (a • ξ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (hφ.scaled ha).smooth

theorem _root_.SGF.Arr.IsSymbol.hasCompactSupport_coe {φ : E d → ℝ} {s s' : ℝ} (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) :
    HasCompactSupport fun ξ => (φ (a • ξ) : ℂ) :=
  (hφ.scaled ha).hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero

theorem _root_.SGF.Arr.IsSymbol.norm_le_of_ne {φ : E d → ℝ} {s s' : ℝ} (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) {ξ : E d} (h : φ (a • ξ) ≠ 0) :
    ‖ξ‖ ≤ s' / a := by
  by_contra h1
  exact h ((hφ.scaled ha).zero ξ (not_le.1 h1).le)

/-- the mass of the symbol at scale `a` -/
theorem integral_symbol (φ : E d → ℝ) {a : ℝ} (ha : 0 < a) : ∫ ξ : E d, ‖(φ (a • ξ) : ℂ)‖ = a⁻¹ ^ d * ∫ ξ, |φ ξ| := by
  simp_rw [norm_coe_symbol]
  rw [Measure.integral_comp_smul volume (fun ξ => |φ ξ|) a, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, inv_pow]

/-- the summands of `T_a μ_X` are summable -/
theorem summable_smooth {ι : Type*} {m : ι → ℝ} {z : ι → E d} {B : ℝ} (h : Spread m z B) {φ : E d → ℝ} {s s' : ℝ} (hφ : IsSymbol φ s s') {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (y : E d) : Summable fun j => m j * ker φ a (y - z j) := by
  obtain ⟨C, hC, hk⟩ := ker_abs_le hφ (d + 1)
  refine .of_norm_bounded ((h.weight y).1.mul_left (C * a⁻¹ ^ d)) fun j => ?_
  rw [norm_mul, Real.norm_of_nonneg (h.mass_nonneg j), Real.norm_eq_abs]
  have h1 : (1 + ‖y - z j‖ / a)⁻¹ ^ (d + 1) ≤ (1 + ‖y - z j‖)⁻¹ ^ (d + 1) := by
    gcongr; exact le_div_self (norm_nonneg _) ha ha1
  calc _ ≤ m j * (C * a⁻¹ ^ d * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) := by
        have := h.mass_nonneg j
        gcongr; exact (hk a ha _).trans (by gcongr)
    _ = _ := by ring

variable {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ} (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1)
  (W : ℝ) {s s' : ℝ} {φ : E d → ℝ}
include hom h1

theorem hasBand_smooth (hφ : IsSymbol φ s s') (hs' : 0 < s') : ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → a ≤ 1 → ∀ (w : Fin N → E d) (X : Fin N × 𝓛 → E d) (F : Finset (Fin N × 𝓛)),
    (∀ k, ‖w k‖ ≤ W) → (∀ j ∉ F, X j = 0) → HasBand (s' / a) (C * (1 + a⁻¹ ^ d * ∑ j ∈ F, mass 𝓛 om a j)) (smooth φ om w a X) := by
  obtain ⟨C₁, hC₁, hL⟩ := hasBand_lattice (𝓛 := 𝓛) hom h1 s' 0
  obtain ⟨U, hU1, hU⟩ := hφ.exists_bound
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 W
  set P := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ, |φ ξ| with hP
  have hP0 : 0 ≤ P := by have : 0 ≤ ∫ ξ, |φ ξ| := integral_nonneg fun _ => abs_nonneg _; positivity
  refine ⟨C₁ * U + 2 * P, by positivity, fun a ha ha1 w X F hw hX => ?_⟩
  have hm := mass_nonneg (𝓛 := 𝓛) hom ha.le
  set ψ : E d → ℂ := fun ξ => (φ (a • ξ) : ℂ) with hψ
  have hR : ∀ ξ, ψ ξ ≠ 0 → ‖ξ‖ ≤ s' / a := fun ξ h => hφ.norm_le_of_ne ha (by simpa [hψ] using h)
  have hu : FactorRep (Measure.dirac (0 : E d)) (fun _ => 1) 0 (fun _ => 1) :=
    ⟨inferInstance, measurable_const, by simp, le_rfl, by simp, fun y => by rw [integral_dirac]; simp⟩
  have hk := ker_eq_kwave hφ ha
  have hψi : Integrable ψ := (hφ.contDiff_coe ha).continuous.integrable_of_hasCompactSupport (hφ.hasCompactSupport_coe ha)
  have h2 := hL a ha ha1 ψ U (hφ.contDiff_coe ha) (hφ.hasCompactSupport_coe ha) hR (fun ξ => by rw [hψ, norm_coe_symbol]; exact hU _) _ _ _ hu w
  have h3 := hasBand_sum (K := s' / a) F (f := fun j y => mass 𝓛 om a j * ker φ a (y - (pos 𝓛 w a j + X j)) - mass 𝓛 om a j * ker φ a (y - pos 𝓛 w a j))
    (m := fun j => P * a⁻¹ ^ d * (2 * mass 𝓛 om a j)) (fun j _ => by have := hm j; positivity) fun j _ => by
      rw [hk]
      refine (hasBand_kwave_sub (D := 2 * mass 𝓛 om a j) hψi hR fun ξ _ => ?_).mono le_rfl (le_of_eq ?_)
      · refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_plane_neg, norm_plane_neg, Complex.norm_real, Real.norm_of_nonneg (hm j)]; ring
      · rw [hψ, integral_symbol φ ha, hP]; ring
  have h4 := h2.add h3 (by positivity) (Finset.sum_nonneg fun j _ => by have := hm j; positivity)
  have hS := hS w a (fun _ => 0) hw ha ha1 (fun _ => by simp [ha.le])
  simp only [add_zero] at hS
  have e : smooth φ om w a X = fun y => (∑' j, mass 𝓛 om a j * ((fun _ => 1) (pos 𝓛 w a j) * kwave ψ (y - pos 𝓛 w a j))) +
      ∑ j ∈ F, (mass 𝓛 om a j * ker φ a (y - (pos 𝓛 w a j + X j)) - mass 𝓛 om a j * ker φ a (y - pos 𝓛 w a j)) := by
    funext y
    rw [smooth, tsum_moved F (summable_smooth hS hφ ha ha1 y) fun j hj => by rw [hX j hj, add_zero], hk]
    simp only [one_mul]; rfl
  rw [e]
  refine h4.mono le_rfl ?_
  have h5 : 0 ≤ ∑ j ∈ F, mass 𝓛 om a j := Finset.sum_nonneg fun j _ => hm j
  rw [← Finset.mul_sum, ← Finset.mul_sum, probReal_univ]
  have h6 : 0 ≤ C₁ * U * (a⁻¹ ^ d * ∑ j ∈ F, mass 𝓛 om a j) := by positivity
  nlinarith
end SGF.Cut
