module
public import SinkhornGradientFlow.Background.CutConv
public import SinkhornGradientFlow.Background.CutLow

/-! # The bands of the cutoff `Ψ` and of its changes under motions

Support for the finite Fourier measures (manuscript, l. 6489-6500 and l. 10064-10103). `Ψ_X` is the convolution of the
kernel with `ρ_X = H(u μ_X)`. Its band has total variation at most `C |ν| (1 + ∑ mass)` over the moved sites, without a
power of `a⁻¹`, since the symbol is integrable against the Gaussian; under a change `ζ` of the motions the bands change
by `C a^{-(d+1)} ζ ∑ mass` for `T_a μ_X` and by `C a^{-1} |ν| ζ ∑ mass` for `Ψ_X`. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d N : ℕ} {φ : E d → ℝ} {s s' : ℝ}

theorem norm_gsym_le {U : ℝ} (hU : ∀ ξ, |φ ξ| ≤ U) (a : ℝ) (ξ : E d) : ‖gsym φ a ξ‖ ≤ U * gauss ξ := by
  rw [gsym, norm_mul, norm_coe_symbol, Complex.norm_real, Real.norm_of_nonneg (gauss_pos ξ).le]
  exact mul_le_mul_of_nonneg_right (hU _) (gauss_pos ξ).le

/-- the mass of the symbol of `Ψ`, uniformly in `a` -/
theorem exists_gsym_mass (hφ : IsSymbol φ s s') : ∃ P : ℝ, 0 < P ∧ ∀ a, 0 < a → (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ, ‖gsym φ a ξ‖ ≤ P := by
  obtain ⟨U, hU1, hU⟩ := hφ.exists_bound
  have h0 : 0 ≤ ∫ x : E d, gauss x := integral_nonneg fun x => (gauss_pos x).le
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ)) * (U * ∫ x : E d, gauss x) + 1, by positivity, fun a ha => ?_⟩
  have h1 : ∫ ξ, ‖gsym φ a ξ‖ ≤ U * ∫ x : E d, gauss x := by
    rw [← integral_const_mul]
    exact integral_mono (((contDiff_gsym hφ ha).continuous.integrable_of_hasCompactSupport (hasCompactSupport_gsym hφ ha)).norm) (integrable_gauss_vol.const_mul U)
      fun ξ => norm_gsym_le hU a ξ
  have : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) := by positivity
  nlinarith

theorem gsym_ne (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) {ξ : E d} (h : gsym φ a ξ ≠ 0) : ‖ξ‖ ≤ s' / a :=
  hφ.norm_le_of_ne ha fun h0 => h (by rw [gsym, h0, Complex.ofReal_zero, zero_mul])

theorem _root_.SGF.FactorRep.abs_sub_le {ν : Measure (E d)} {θ : E d → ℂ} {K : ℝ} {u : E d → ℝ} (h : FactorRep ν θ K u) (z z' : E d) :
    |u z' - u z| ≤ K * ν.real univ * ‖z' - z‖ := by
  have hd : Differentiable ℝ u := (h.hasBand.contDiff (n := 1)).differentiable one_ne_zero
  refine (convex_univ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => hd x) (fun x _ => ?_) (mem_univ z) (mem_univ z')
  have := h.hasBand.norm_iteratedFDeriv_le h.K_nonneg measureReal_nonneg 1 x
  rwa [norm_iteratedFDeriv_one, pow_one] at this

/-- the change of the amplitude at one frequency -/
theorem amplitude_sub_le {c c' R L ζ : ℝ} {ξ z z' : E d} (hξ : ‖ξ‖ ≤ R) (hz : ‖z' - z‖ ≤ ζ) (hc : |c' - c| ≤ L * ζ) :
    ‖(c' : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, z'⟫ : ℝ))) - c * Complex.exp (-(Complex.I * (⟪ξ, z⟫ : ℝ)))‖ ≤ (L + |c| * R) * ζ := by
  have e : (c' : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, z'⟫ : ℝ))) - c * Complex.exp (-(Complex.I * (⟪ξ, z⟫ : ℝ))) =
      ((c' - c : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, z'⟫ : ℝ))) +
        (c : ℂ) * (Complex.exp (-(Complex.I * (⟪ξ, z'⟫ : ℝ))) - Complex.exp (-(Complex.I * (⟪ξ, z⟫ : ℝ)))) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_plane_neg, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_assoc |c|]
  have hR : 0 ≤ R := (norm_nonneg _).trans hξ
  refine add_le_add hc (mul_le_mul_of_nonneg_left ((exp_neg_sub_le _ _ _).trans ?_) (abs_nonneg _))
  exact mul_le_mul hξ hz (norm_nonneg _) hR

variable {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ} (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1)
  (W : ℝ)
include hom h1

/-- `Ψ_X` as a sum of kernels -/
theorem cutoff_eq_tsum (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {u : E d → ℝ} {U : ℝ} (hu : ∀ z, |u z| ≤ U) {w : Fin N → E d}
    {X : Fin N × 𝓛 → E d} (hX : ∀ j, ‖X j‖ ≤ a) (y : E d) :
    HasSum (fun j => mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * kwave (gsym φ a) (y - (pos 𝓛 w a j + X j)))) (∫ x, ker φ a (y - x) * heatSum u om w a X x) := by
  have : Module.Finite ℤ 𝓛 := ZLattice.module_finite ℝ 𝓛
  have : Countable 𝓛 := inferInstance
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 (∑ k, ‖w k‖)
  exact (hS w a X (fun k => Finset.single_le_sum (f := fun k => ‖w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) ha ha1 hX).cutoff hφ ha ha1 hu y

/-- two motions that differ at finitely many sites -/
theorem hasBand_cutoff_sub (hφ : IsSymbol φ s s') : ∃ P : ℝ, 0 < P ∧ ∀ a, 0 < a → a ≤ 1 → ∀ (u : E d → ℝ) (U : ℝ), (∀ z, |u z| ≤ U) →
    ∀ (w : Fin N → E d) (X X' : Fin N × 𝓛 → E d) (F : Finset (Fin N × 𝓛)) (D : ℝ), (∀ j, ‖X j‖ ≤ a) → (∀ j, ‖X' j‖ ≤ a) → (∀ j ∉ F, X' j = X j) →
      (∀ j ∈ F, 0 ≤ D ∧ ∀ ξ : E d, ‖ξ‖ ≤ s' / a → ‖(u (pos 𝓛 w a j + X' j) : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, pos 𝓛 w a j + X' j⟫ : ℝ))) -
        u (pos 𝓛 w a j + X j) * Complex.exp (-(Complex.I * (⟪ξ, pos 𝓛 w a j + X j⟫ : ℝ)))‖ ≤ D) →
      HasBand (s' / a) (P * (D * ∑ j ∈ F, mass 𝓛 om a j))
        (fun y => (∫ x, ker φ a (y - x) * heatSum u om w a X' x) - ∫ x, ker φ a (y - x) * heatSum u om w a X x) := by
  obtain ⟨P, hP, hPm⟩ := exists_gsym_mass hφ
  refine ⟨P, hP, fun a ha ha1 u U hu w X X' F D hX hX' hF hD => ?_⟩
  have hm := mass_nonneg (𝓛 := 𝓛) hom ha.le
  have hψi : Integrable (gsym φ a) := (contDiff_gsym hφ ha).continuous.integrable_of_hasCompactSupport (hasCompactSupport_gsym hφ ha)
  have h3 := hasBand_sum (K := s' / a) F (m := fun j => P * (D * mass 𝓛 om a j))
    (f := fun j y => mass 𝓛 om a j * u (pos 𝓛 w a j + X' j) * kwave (gsym φ a) (y - (pos 𝓛 w a j + X' j)) -
      mass 𝓛 om a j * u (pos 𝓛 w a j + X j) * kwave (gsym φ a) (y - (pos 𝓛 w a j + X j))) (fun j hj => by have := hm j; have := (hD j hj).1; positivity) fun j hj => by
      have hmj := hm j
      have hD0 := (hD j hj).1
      refine (hasBand_kwave_sub (D := D * mass 𝓛 om a j) hψi (fun ξ => gsym_ne hφ ha) fun ξ h => ?_).mono le_rfl (mul_le_mul_of_nonneg_right (hPm a ha) (by positivity))
      push_cast
      rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmj, mul_comm D]
      exact mul_le_mul_of_nonneg_left ((hD j hj).2 ξ (gsym_ne hφ ha h)) hmj
  have e : (fun y => (∫ x, ker φ a (y - x) * heatSum u om w a X' x) - ∫ x, ker φ a (y - x) * heatSum u om w a X x) = fun y => ∑ j ∈ F,
      (mass 𝓛 om a j * u (pos 𝓛 w a j + X' j) * kwave (gsym φ a) (y - (pos 𝓛 w a j + X' j)) -
        mass 𝓛 om a j * u (pos 𝓛 w a j + X j) * kwave (gsym φ a) (y - (pos 𝓛 w a j + X j))) := by
    funext y
    have h4 := cutoff_eq_tsum hom h1 hφ ha ha1 hu (w := w) hX y
    rw [← (cutoff_eq_tsum hom h1 hφ ha ha1 hu (w := w) hX' y).tsum_eq, ← h4.tsum_eq, tsum_moved F h4.summable fun j hj => by rw [hF j hj], add_sub_cancel_left]
    simp only [mul_assoc]
  rw [e]
  refine h3.mono le_rfl (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]

theorem hasBand_cutoff (hφ : IsSymbol φ s s') (hs' : 0 < s') (K : ℝ) : ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ),
    FactorRep ν θ K u → ∀ (w : Fin N → E d) (X : Fin N × 𝓛 → E d) (F : Finset (Fin N × 𝓛)), (∀ k, ‖w k‖ ≤ W) → (∀ j, ‖X j‖ ≤ a) → (∀ j ∉ F, X j = 0) →
      HasBand (s' / a) (C * ν.real univ * (1 + ∑ j ∈ F, mass 𝓛 om a j)) (fun y => ∫ x, ker φ a (y - x) * heatSum u om w a X x) := by
  obtain ⟨C₁, hC₁, hL⟩ := hasBand_lattice (𝓛 := 𝓛) hom h1 s' K
  obtain ⟨U, hU1, hU⟩ := hφ.exists_bound
  obtain ⟨P, hP, hb⟩ := hasBand_cutoff_sub (𝓛 := 𝓛) hom h1 hφ
  refine ⟨C₁ * U + 2 * P, 1, by positivity, one_pos, le_rfl, fun a ha ha1 ν θ u hu w X F hw hXa hX => ?_⟩
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have h0 : ∀ j : Fin N × 𝓛, ‖(fun _ => (0 : E d)) j‖ ≤ a := fun j => by simp [ha.le]
  have h2 := hL a ha ha1 (gsym φ a) U (contDiff_gsym hφ ha) (hasCompactSupport_gsym hφ ha) (fun ξ => gsym_ne hφ ha)
    (fun ξ => (norm_gsym_le hU a ξ).trans (by have := gauss_le_one ξ; nlinarith)) ν θ u hu w
  have h3 := hb a ha ha1 u _ hu.abs_le w (fun _ => 0) X F (2 * ν.real univ) h0 hXa hX fun j _ => ⟨by positivity, fun ξ _ => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_plane_neg, norm_plane_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h5 := hu.abs_le (pos 𝓛 w a j + X j)
    have h6 := hu.abs_le (pos 𝓛 w a j + 0)
    linarith⟩
  have h5 : 0 ≤ ∑ j ∈ F, mass 𝓛 om a j := Finset.sum_nonneg fun j _ => mass_nonneg hom ha.le j
  have h4 := h2.add h3 (by positivity) (by positivity)
  have e : (fun y => ∫ x, ker φ a (y - x) * heatSum u om w a X x) = fun y => (∑' j, mass 𝓛 om a j * (u (pos 𝓛 w a j) * kwave (gsym φ a) (y - pos 𝓛 w a j))) +
      ((∫ x, ker φ a (y - x) * heatSum u om w a X x) - ∫ x, ker φ a (y - x) * heatSum u om w a (fun _ : Fin N × 𝓛 => 0) x) := by
    funext y
    have h6 := (cutoff_eq_tsum hom h1 hφ ha ha1 hu.abs_le (w := w) h0 y).tsum_eq
    simp only [add_zero] at h6
    rw [h6]; ring
  rw [e]
  refine h4.mono le_rfl ?_
  have h7 : 0 ≤ C₁ * U * ν.real univ * ∑ j ∈ F, mass 𝓛 om a j := by positivity
  nlinarith

/-- the dependence on the motions -/
theorem hasBand_motion (hφ : IsSymbol φ s s') (hs' : 0 < s') (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → a ≤ 1 → ∀ (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ),
    FactorRep ν θ K u → ∀ (w : Fin N → E d) (X X' : Fin N × 𝓛 → E d) (F : Finset (Fin N × 𝓛)) (ζ : ℝ), (∀ k, ‖w k‖ ≤ W) → (∀ j, ‖X j‖ ≤ a) → (∀ j, ‖X' j‖ ≤ a) →
      (∀ j ∉ F, X j = 0) → (∀ j ∉ F, X' j = 0) → (∀ j, ‖X' j - X j‖ ≤ ζ) →
      HasBand (s' / a) (C * a⁻¹ ^ (d + 1) * ζ * ∑ j ∈ F, mass 𝓛 om a j) (fun y => smooth φ om w a X' y - smooth φ om w a X y) ∧
      HasBand (s' / a) (C * a⁻¹ * ν.real univ * ζ * ∑ j ∈ F, mass 𝓛 om a j)
        (fun y => (∫ x, ker φ a (y - x) * heatSum u om w a X' x) - ∫ x, ker φ a (y - x) * heatSum u om w a X x) := by
  obtain ⟨P, hP, hb⟩ := hasBand_cutoff_sub (𝓛 := 𝓛) hom h1 hφ
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 W
  set Q := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ξ, |φ ξ| with hQ
  have hQ0 : 0 ≤ Q := by have : 0 ≤ ∫ ξ, |φ ξ| := integral_nonneg fun _ => abs_nonneg _; positivity
  refine ⟨Q * s' + P * (|K| + s'), by positivity, fun a ha ha1 ν θ u hu w X X' F ζ hw hX hX' hF hF' hζ => ?_⟩
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hm := mass_nonneg (𝓛 := 𝓛) hom ha.le
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have h5 : 0 ≤ ∑ j ∈ F, mass 𝓛 om a j := Finset.sum_nonneg fun j _ => hm j
  have hζS : 0 ≤ ζ * ∑ j ∈ F, mass 𝓛 om a j := by
    rw [Finset.mul_sum]; exact Finset.sum_nonneg fun j _ => mul_nonneg ((norm_nonneg _).trans (hζ j)) (hm j)
  have hd : ∀ j, ‖pos 𝓛 w a j + X' j - (pos 𝓛 w a j + X j)‖ ≤ ζ := fun j => by rw [add_sub_add_left_eq_sub]; exact hζ j
  constructor
  · set ψ : E d → ℂ := fun ξ => (φ (a • ξ) : ℂ) with hψ
    have hR : ∀ ξ, ψ ξ ≠ 0 → ‖ξ‖ ≤ s' / a := fun ξ h => hφ.norm_le_of_ne ha (by simpa [hψ] using h)
    have hψi : Integrable ψ := (hφ.contDiff_coe ha).continuous.integrable_of_hasCompactSupport (hφ.hasCompactSupport_coe ha)
    have hk := ker_eq_kwave hφ ha
    have h3 := hasBand_sum (K := s' / a) F (m := fun j => Q * a⁻¹ ^ d * (s' / a * ζ * mass 𝓛 om a j))
      (f := fun j y => mass 𝓛 om a j * ker φ a (y - (pos 𝓛 w a j + X' j)) - mass 𝓛 om a j * ker φ a (y - (pos 𝓛 w a j + X j)))
      (fun j _ => by have := hm j; have := (norm_nonneg _).trans (hζ j); positivity) fun j _ => by
        rw [hk]
        refine (hasBand_kwave_sub (D := s' / a * ζ * mass 𝓛 om a j) hψi hR fun ξ h => ?_).mono le_rfl (le_of_eq ?_)
        · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm j), mul_comm]
          exact mul_le_mul_of_nonneg_right ((exp_neg_sub_le _ _ _).trans (mul_le_mul (hR ξ h) (hd j) (norm_nonneg _) (by positivity))) (hm j)
        · rw [hψ, integral_symbol φ ha, hQ]; ring
    have e : (fun y => smooth φ om w a X' y - smooth φ om w a X y) = fun y => ∑ j ∈ F,
        (mass 𝓛 om a j * ker φ a (y - (pos 𝓛 w a j + X' j)) - mass 𝓛 om a j * ker φ a (y - (pos 𝓛 w a j + X j))) := by
      funext y
      rw [smooth, smooth, tsum_moved F (summable_smooth (hS w a X hw ha ha1 hX) hφ ha ha1 y) fun j hj => by rw [hF j hj, hF' j hj], add_sub_cancel_left]
    rw [e]
    refine h3.mono le_rfl ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h6 : 0 ≤ P * (|K| + s') * a⁻¹ ^ (d + 1) * (ζ * ∑ j ∈ F, mass 𝓛 om a j) := by positivity
    calc _ = Q * s' * a⁻¹ ^ (d + 1) * (ζ * ∑ j ∈ F, mass 𝓛 om a j) := by rw [pow_succ]; ring
      _ ≤ _ := by nlinarith
  · have hsa : 0 ≤ s' / a := by positivity
    have h3 := hb a ha ha1 u _ hu.abs_le w X X' F ((K * ν.real univ + ν.real univ * (s' / a)) * ζ) hX hX' (fun j hj => by rw [hF j hj, hF' j hj]) fun j _ => by
      have hζ0 := (norm_nonneg _).trans (hζ j)
      have hK := hu.K_nonneg
      refine ⟨by positivity, fun ξ hξ => (amplitude_sub_le hξ (hd j) ((hu.abs_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hd j) (by positivity)))).trans ?_⟩
      gcongr; exact hu.abs_le _
    refine h3.mono le_rfl ?_
    have h7 : K * ν.real univ + ν.real univ * (s' / a) ≤ (|K| + s') * a⁻¹ * ν.real univ := by
      have h8 : K ≤ |K| * a⁻¹ := (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg K) hai)
      rw [div_eq_mul_inv]; nlinarith
    have h9 : 0 ≤ Q * s' * a⁻¹ * ν.real univ * (ζ * ∑ j ∈ F, mass 𝓛 om a j) := by positivity
    calc _ = P * (K * ν.real univ + ν.real univ * (s' / a)) * (ζ * ∑ j ∈ F, mass 𝓛 om a j) := by ring
      _ ≤ P * ((|K| + s') * a⁻¹ * ν.real univ) * (ζ * ∑ j ∈ F, mass 𝓛 om a j) := by gcongr
      _ ≤ _ := by nlinarith
end SGF.Cut
