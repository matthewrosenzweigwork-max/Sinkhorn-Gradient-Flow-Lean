module
public import SinkhornGradientFlow.Background.CutSite

/-! # The high frequencies

Support for the second Fourier estimate (manuscript, l. 6382-6425 and l. 10064-10069): the heat transform of
`u T_a μ_X` agrees with `ρ_X = H(u μ_X)` up to `C |ν| e^{-τ²/(2a²)}` for every `τ < s`, with all derivatives, and so does the
cutoff `Ψ_X` of `ρ_X`. The errors of the sites from `CutSite` are summed with the counting of the sites. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d N : ℕ} {φ : E d → ℝ} {s s' : ℝ}

section series
variable {ι : Type*} [Countable ι] {m : ι → ℝ} {z : ι → E d} {B : ℝ}

/-- the heat transform of the product with the kernels, site by site -/
theorem Spread.heat_kernels (h : Spread m z B) (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {u : E d → ℝ} {U : ℝ} (huc : Continuous u)
    (hu : ∀ z, |u z| ≤ U) (y : E d) :
    HasSum (fun j => m j * heat 1 (fun x => u x * ker φ a (x - z j)) y) (heat 1 (fun x => u x * ∑' j, m j * ker φ a (x - z j)) y) := by
  obtain ⟨C, hC, hk⟩ := ker_abs_le hφ (d + 1)
  obtain ⟨C₂, hC₂, hw⟩ := exists_gauss_weight (d := d) 0 (d + 1)
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  have hc0 := gaussConst_pos (V := E d)
  have hkc := (contDiff_ker hφ ha).continuous
  let f : ι → E d → ℝ := fun j x => u x * ker φ a (x - z j)
  have hfc : ∀ j, Continuous (f j) := fun j => huc.mul (hkc.comp (by fun_prop))
  have hfb : ∀ j x, |f j x| ≤ U * (C * a⁻¹ ^ d) * (1 + ‖x - z j‖)⁻¹ ^ (d + 1) := fun j x => by
    simp only [f]; rw [abs_mul, mul_assoc]
    gcongr
    · exact hu x
    · exact (hk a ha _).trans (by gcongr; exact le_div_self (norm_nonneg _) ha ha1)
  have hw1 : ∀ x z : E d, (1 + ‖x - z‖)⁻¹ ^ (d + 1) ≤ 1 := fun x z => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg (x - z)]))
  have hwc : ∀ z : E d, Continuous fun x : E d => (1 + ‖x - z‖)⁻¹ ^ (d + 1) := fun z => (Continuous.inv₀ (by fun_prop) fun x => by positivity).pow _
  have hsh : Continuous fun x : E d => y + √1 • x := by fun_prop
  have hi1 : ∀ z, Integrable (fun x => (1 + ‖y + √1 • x - z‖)⁻¹ ^ (d + 1)) (stdGaussian (E d)) := fun z =>
    (integrable_const (1 : ℝ)).mono' ((hwc z).comp hsh).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hw1 _ z)
  have hle : ∀ j, ∀ᵐ x ∂stdGaussian (E d), ‖f j (y + √1 • x)‖ ≤ U * (C * a⁻¹ ^ d) * (1 + ‖y + √1 • x - z j‖)⁻¹ ^ (d + 1) := fun j => ae_of_all _ fun x => hfb j _
  have hi : ∀ j, Integrable (fun x => f j (y + √1 • x)) (stdGaussian (E d)) := fun j =>
    ((hi1 (z j)).const_mul _).mono' ((hfc j).comp hsh).aestronglyMeasurable (hle j)
  have hw2 : ∀ z, ∫ x, (1 + ‖y + √1 • x - z‖)⁻¹ ^ (d + 1) ∂stdGaussian (E d) ≤ gaussConst (E d) * (C₂ * (1 + ‖y - z‖)⁻¹ ^ (d + 1)) := fun z => by
    have h1 : ∫ x, (1 + ‖y + √1 • x - z‖)⁻¹ ^ (d + 1) ∂stdGaussian (E d) = heat 1 (fun x => (1 + ‖x - z‖)⁻¹ ^ (d + 1)) y := rfl
    have h2 : heat 1 (fun x => (1 + ‖x - z‖)⁻¹ ^ (d + 1)) y = gaussConst (E d) * ∫ x, (1 + ‖x - y‖) ^ 0 * gauss (y - x) * (1 + ‖x - z‖)⁻¹ ^ (d + 1) := by
      rw [heat_eq_gconv, gconv, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    rw [h1, h2]; gcongr; exact (hw y z).2
  have h1 := hasSum_integral_of_summable_integral_norm (F := fun j x => m j * f j (y + √1 • x)) (μ := stdGaussian (E d)) (fun j => (hi j).const_mul _) (by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => ?_)
      ((h.weight y).1.mul_left (U * (C * a⁻¹ ^ d) * (gaussConst (E d) * C₂)))
    have hm := h.mass_nonneg j
    simp_rw [norm_mul (m j)]
    rw [integral_const_mul, Real.norm_of_nonneg hm]
    calc _ ≤ m j * (U * (C * a⁻¹ ^ d) * (gaussConst (E d) * (C₂ * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)))) := by
          gcongr
          refine (integral_mono_ae (hi j).norm ((hi1 (z j)).const_mul _) (hle j)).trans ?_
          rw [integral_const_mul]; gcongr; exact hw2 _
      _ = _ := by ring)
  have e1 : ∀ j, ∫ x, m j * f j (y + √1 • x) ∂stdGaussian (E d) = m j * heat 1 (fun x => u x * ker φ a (x - z j)) y := fun j => integral_const_mul _ _
  have e2 : ∫ x, ∑' j, m j * f j (y + √1 • x) ∂stdGaussian (E d) = heat 1 (fun x => u x * ∑' j, m j * ker φ a (x - z j)) y := by
    unfold heat
    congr 1; funext x
    simp only [← tsum_mul_left]; exact tsum_congr fun j => by simp only [f]; ring
  rw [← e2]
  exact h1.congr_fun fun j => (e1 j).symm

omit [Countable ι] in
/-- the sum of the errors of the sites, with bounded weights -/
theorem Spread.sum_siteErr (h : Spread m z B) (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {u : E d → ℝ} {U : ℝ} (huc : Continuous u) (hu : ∀ z, |u z| ≤ U)
    {c : E d → ℝ} {V : ℝ} (hc : ∀ z, |c z| ≤ V) {i : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h1 : ∀ z y, ‖iteratedFDeriv ℝ i (siteErr φ u a z) y‖ ≤ D * (1 + ‖y - z‖)⁻¹ ^ (d + 1)) (y : E d) :
    ‖iteratedFDeriv ℝ i (fun y => ∑' j, m j * (c (z j) * siteErr φ u a (z j) y)) y‖ ≤ V * D * B := by
  have hV : 0 ≤ V := (abs_nonneg _).trans (hc 0)
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  have hsm : ∀ z, ContDiff ℝ ∞ (siteErr φ u a z) := fun z => by
    obtain ⟨C, -, h2⟩ := siteErr_poly_le hφ 0 0
    exact (h2 a ha ha1 u U huc hu 0 le_rfl z 0).1
  have hb : ∀ (n : ℕ) (z y : E d), ‖iteratedFDeriv ℝ n (fun y => c z * siteErr φ u a z y) y‖ ≤ V * ‖iteratedFDeriv ℝ n (siteErr φ u a z) y‖ := fun n z y => by
    have e : iteratedFDeriv ℝ n (fun y => c z * siteErr φ u a z y) y = c z • iteratedFDeriv ℝ n (siteErr φ u a z) y :=
      iteratedFDeriv_const_smul_apply (a := c z) ((hsm z).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [e, norm_smul]; exact mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _)
  refine h.norm_series_le' (G := fun j y => c (z j) * siteErr φ u a (z j) y) (fun j => contDiff_const.mul (hsm _)) (fun n => ?_) (by positivity) fun j => ?_
  · obtain ⟨C, hC, h2⟩ := siteErr_poly_le hφ n (d + 1)
    refine ⟨V * (C * U * a⁻¹ ^ d), by positivity, fun j y => (hb n _ y).trans ?_⟩
    rw [mul_assoc V]; exact mul_le_mul_of_nonneg_left (h2 a ha ha1 u U huc hu n le_rfl (z j) y).2 hV
  · refine (hb i _ y).trans ?_
    rw [mul_assoc V]; exact mul_le_mul_of_nonneg_left (h1 _ _) hV
end series

variable {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ} (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1)
  (W : ℝ)
include hom h1

theorem high_frequency (hφ : IsSymbol φ s s') {τ : ℝ} (hτ : 0 < τ) (hs : τ < s) (K : ℝ) (k : ℕ) : ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ →
    ∀ (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ), FactorRep ν θ K u → ∀ (w : Fin N → E d) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → (∀ j, ‖X j‖ ≤ a) →
      ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (fun y => heat 1 (fun z => u z * smooth φ om w a X z) y - heatSum u om w a X y) y‖ ≤
        C * ν.real univ * Real.exp (-(τ ^ 2 / (2 * a ^ 2))) := by
  have : Module.Finite ℤ 𝓛 := ZLattice.module_finite ℝ 𝓛
  have : Countable 𝓛 := inferInstance
  obtain ⟨C, a₀, hC, ha₀, ha₀1, hE⟩ := siteErr_le hφ hτ hs K k
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 W
  refine ⟨C * B, a₀, by positivity, ha₀, ha₀1, fun a ha haa ν θ u hu w X hw hX i hi y => ?_⟩
  have ha1 := haa.trans ha₀1
  have hS := hS w a X hw ha ha1 hX
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hcu : Continuous u := (hu.hasBand.contDiff (n := 0)).continuous
  have e : (fun y => heat 1 (fun z => u z * smooth φ om w a X z) y - heatSum u om w a X y) =
      fun y => ∑' j, mass 𝓛 om a j * ((fun _ => 1) (pos 𝓛 w a j + X j) * siteErr φ u a (pos 𝓛 w a j + X j) y) := by
    funext y
    obtain ⟨C', -, hg⟩ := Spread.gauss_sum (d := d) 0
    have h2 := hS.heat_kernels hφ ha ha1 hcu hu.abs_le y
    have h3 : Summable fun j => mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j))) := by
      have h4 := (hg hS u _ 0 y hu.abs_le le_rfl (fun j => norm_nonneg _) 0 le_rfl).1
      refine .of_norm_bounded (h4.mul_left (ν.real univ)) fun j => ?_
      rw [norm_iteratedFDeriv_zero, norm_mul, norm_mul, Real.norm_of_nonneg (hS.mass_nonneg j)]
      have := hS.mass_nonneg j
      calc _ ≤ mass 𝓛 om a j * (ν.real univ * ‖g (y - (pos 𝓛 w a j + X j))‖) := by gcongr; exact hu.abs_le _
        _ = _ := by ring
    have h5 : heat 1 (fun z => u z * smooth φ om w a X z) y = ∑' j, mass 𝓛 om a j * heat 1 (fun x => u x * ker φ a (x - (pos 𝓛 w a j + X j))) y := h2.tsum_eq.symm
    rw [h5, heatSum, ← h2.summable.tsum_sub h3]
    refine tsum_congr fun j => ?_
    rw [siteErr, one_mul, mul_sub]
  rw [e]
  refine (hS.sum_siteErr hφ ha ha1 hcu hu.abs_le (c := fun _ => 1) (V := 1) (by simp) (D := C * ν.real univ * Real.exp (-(τ ^ 2 / (2 * a ^ 2)))) (by positivity)
    (fun z y => hE a ha haa ν θ u hu i hi z y) y).trans_eq ?_
  ring

/-- the cutoff of `ρ_X`: `Ψ_X - ρ_X`; here `|u| ≤ U` is enough -/
theorem cutoff_frequency (hφ : IsSymbol φ s s') {τ : ℝ} (hτ : 0 < τ) (hs : τ < s) (k : ℕ) : ∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a, 0 < a → a ≤ a₀ →
    ∀ (u : E d → ℝ) (U : ℝ), Measurable u → (∀ z, |u z| ≤ U) → ∀ (w : Fin N → E d) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → (∀ j, ‖X j‖ ≤ a) →
      ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (fun y => (∫ x, ker φ a (y - x) * heatSum u om w a X x) - heatSum u om w a X y) y‖ ≤
        C * U * Real.exp (-(τ ^ 2 / (2 * a ^ 2))) := by
  have : Module.Finite ℤ 𝓛 := ZLattice.module_finite ℝ 𝓛
  have : Countable 𝓛 := inferInstance
  obtain ⟨C, a₀, hC, ha₀, ha₀1, hE⟩ := siteErr_le hφ hτ hs 0 k
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 W
  refine ⟨C * B, a₀, by positivity, ha₀, ha₀1, fun a ha haa u U _ hu w X hw hX i hi y => ?_⟩
  have ha1 := haa.trans ha₀1
  have hS := hS w a X hw ha ha1 hX
  have h0 : FactorRep (Measure.dirac (0 : E d)) (fun _ => 1) 0 (fun _ => 1) :=
    ⟨inferInstance, measurable_const, by simp, le_rfl, by simp, fun y => by rw [integral_dirac]; simp⟩
  have e : (fun y => (∫ x, ker φ a (y - x) * heatSum u om w a X x) - heatSum u om w a X y) =
      fun y => ∑' j, mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * siteErr φ (fun _ => 1) a (pos 𝓛 w a j + X j) y) := by
    funext y
    obtain ⟨C', -, hg⟩ := Spread.gauss_sum (d := d) 0
    have h2 := hS.cutoff hφ ha ha1 hu y
    have h3 : Summable fun j => mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j))) := by
      have h4 := (hg hS u _ 0 y hu le_rfl (fun j => norm_nonneg _) 0 le_rfl).1
      refine .of_norm_bounded (h4.mul_left U) fun j => ?_
      rw [norm_iteratedFDeriv_zero, norm_mul, norm_mul, Real.norm_of_nonneg (hS.mass_nonneg j)]
      have := hS.mass_nonneg j
      calc _ ≤ mass 𝓛 om a j * (U * ‖g (y - (pos 𝓛 w a j + X j))‖) := by gcongr; exact hu _
        _ = _ := by ring
    have h5 : ∫ x, ker φ a (y - x) * heatSum u om w a X x = ∑' j, mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * kwave (gsym φ a) (y - (pos 𝓛 w a j + X j))) := h2.tsum_eq.symm
    rw [h5, heatSum, ← h2.summable.tsum_sub h3]
    refine tsum_congr fun j => ?_
    simp only [siteErr, one_mul]
    rw [heat_ker hφ ha]; ring
  rw [e]
  refine (hS.sum_siteErr hφ ha ha1 continuous_const (U := 1) (by simp) hu (D := C * 1 * Real.exp (-(τ ^ 2 / (2 * a ^ 2)))) (by positivity) (fun z y => ?_) y).trans_eq ?_
  · have := hE a ha haa _ _ _ h0 i hi z y
    rwa [probReal_univ] at this
  · ring
end SGF.Cut
