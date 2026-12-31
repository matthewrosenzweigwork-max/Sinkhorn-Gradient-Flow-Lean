module
public import TauCeti.Analysis.Fourier.Poisson.Lattice
public import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Mass
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.FourierCharDeriv

/-! # Poisson summation for a modulated Gaussian

Support for Proposition 5.5 (manuscript, Section 5.4, "Two Fourier estimates", from line 6340). The sum over a
translate of the lattice `T 𝓛` of a Gaussian times a plane wave is a sum over the frequencies `(2π/T) 𝓛^∨`. -/

@[expose] public section
open MeasureTheory Filter Topology Set Complex SchwartzMap Submodule
open scoped InnerProductSpace RealInnerProductSpace FourierTransform Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the mass per period cell of `T 𝓛` divided by the normalisation of the standard Gaussian density -/
def latticeMass (𝓛 : Submodule ℤ V) (T : ℝ) : ℝ :=
  ZLattice.covolume 𝓛 * (T / √(2 * π)) ^ Module.finrank ℝ V

/-- the Gaussian without its normalising constant -/
def gauss (x : V) : ℝ := Real.exp (-(‖x‖ ^ 2 / 2))

variable (𝓛 : Submodule ℤ V) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

theorem latticeMass_pos {T : ℝ} (hT : 0 < T) : 0 < latticeMass 𝓛 T :=
  mul_pos (ZLattice.covolume_pos 𝓛) (by positivity)

private theorem fourier_const {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ((π : ℂ) / ((T ^ 2 / 2 : ℝ) : ℂ)) ^ ((n : ℂ) / 2) = (((T / √(2 * π)) ^ n : ℝ) : ℂ)⁻¹ := by
  have h1 : (π : ℂ) / ((T ^ 2 / 2 : ℝ) : ℂ) = (((√(2 * π) / T) ^ 2 : ℝ) : ℂ) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; push_cast; field_simp
  have h2 : (((√(2 * π) / T) ^ 2 : ℝ)) ^ ((n : ℝ) / 2) = (√(2 * π) / T) ^ n := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by norm_num), Real.rpow_natCast]
  rw [h1, ← ofReal_inv, ← inv_pow, inv_div, ← h2, ofReal_cpow (by positivity)]
  push_cast; rfl

/-- Poisson summation for the Gaussian times a plane wave, over a translate of `T 𝓛` -/
theorem poisson_modulated {T : ℝ} (hT : 0 < T) (y z η : V) :
    (Summable fun l : 𝓛 => (gauss (y - (z + T • (l : V))) : ℂ) * cexp (I * ⟪η, z + T • (l : V)⟫)) ∧
    (Summable fun m : ZLattice.dual 𝓛 => cexp (-(I * ⟪(2 * π / T) • (m : V), z⟫)) *
        (cexp (I * ⟪η + (2 * π / T) • (m : V), y⟫) * gauss (η + (2 * π / T) • (m : V)))) ∧
    (latticeMass 𝓛 T : ℂ) * ∑' l : 𝓛, (gauss (y - (z + T • (l : V))) : ℂ) * cexp (I * ⟪η, z + T • (l : V)⟫) =
      ∑' m : ZLattice.dual 𝓛, cexp (-(I * ⟪(2 * π / T) • (m : V), z⟫)) *
        (cexp (I * ⟪η + (2 * π / T) • (m : V), y⟫) * gauss (η + (2 * π / T) • (m : V))) := by
  have hb : 0 < ((T ^ 2 / 2 : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  have hTC : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  let x₀ : V := (T / (2 * π)) • η
  let f : 𝓢(V, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x ↦ (𝐞 ⟪x, x₀⟫ : ℂ)) (SchwartzMap.gaussian hb)
  have hf : (f : V → ℂ) = fun x ↦ cexp (-((T ^ 2 / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 + 2 * π * I * ⟪x₀, x⟫) := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (Real.hasTemperateGrowth_fourierChar_inner _),
      SchwartzMap.gaussian_apply, Real.fourierChar_apply, smul_eq_mul, ← Complex.exp_add, real_inner_comm]
    congr 1; push_cast; ring
  -- the lattice side
  have hL : ∀ l : 𝓛, (gauss (y - (z + T • (l : V))) : ℂ) * cexp (I * ⟪η, z + T • (l : V)⟫) =
      cexp (I * ⟪η, y⟫) * f (T⁻¹ • (z - y) + (l : V)) := by
    intro l
    have h1 : z + T • (l : V) = y + T • (T⁻¹ • (z - y) + (l : V)) := by
      rw [smul_add, smul_inv_smul₀ hT.ne']; abel
    rw [h1, sub_add_cancel_left, hf]
    generalize T⁻¹ • (z - y) + (l : V) = w
    beta_reduce
    rw [gauss, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, norm_neg, norm_smul, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, Real.norm_of_nonneg hT.le]
    congr 1; push_cast; field_simp; ring
  -- the frequency side
  have hR : ∀ m : ZLattice.dual 𝓛, cexp (-(I * ⟪(2 * π / T) • (m : V), z⟫)) *
      (cexp (I * ⟪η + (2 * π / T) • (m : V), y⟫) * gauss (η + (2 * π / T) • (m : V))) =
      (cexp (I * ⟪η, y⟫) * (((T / √(2 * π)) ^ Module.finrank ℝ V : ℝ) : ℂ)) *
        (𝓕 (f : V → ℂ) (-m : V) * cexp (2 * π * I * ⟪T⁻¹ • (z - y), (-m : V)⟫)) := by
    intro m
    have hc : (((T / √(2 * π)) ^ Module.finrank ℝ V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have h2 : ‖x₀ - (-m : V)‖ ^ 2 = (T / (2 * π)) ^ 2 * ‖η + (2 * π / T) • (m : V)‖ ^ 2 := by
      have : x₀ - (-m : V) = (T / (2 * π)) • (η + (2 * π / T) • (m : V)) := by
        rw [smul_add, smul_smul]; field_simp; simp [x₀]
      rw [this, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    rw [hf, fourier_gaussian_innerProductSpace' hb, fourier_const hT, ← ofReal_pow ‖x₀ - (-m : V)‖, h2, gauss, ofReal_exp]
    rw [show ∀ a b c d : ℂ, a * b * (b⁻¹ * c * d) = (b * b⁻¹) * (a * (c * d)) from fun a b c d => by ring,
      mul_inv_cancel₀ hc, one_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [show ⟪T⁻¹ • (z - y), (-m : V)⟫ = -(T⁻¹ * (⟪(m : V), z⟫ - ⟪(m : V), y⟫)) by
      rw [inner_neg_right, real_inner_smul_left, real_inner_comm, inner_sub_right]]
    simp only [real_inner_smul_left, inner_add_left]
    push_cast; field_simp; ring
  have hsL := ZLattice.summable_poisson_left (L := 𝓛) f (T⁻¹ • (z - y))
  have hsR := (Equiv.neg (ZLattice.dual 𝓛)).summable_iff.2 (ZLattice.summable_poisson_right (L := 𝓛) f (T⁻¹ • (z - y)))
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hL]; exact hsL.mul_left _
  · simp_rw [hR]; refine Summable.mul_left _ (hsR.congr fun m => ?_); simp
  · have hP := SchwartzMap.tsum_eq_tsum_dual_fourier f 𝓛 (T⁻¹ • (z - y))
    have hV : (ZLattice.covolume 𝓛 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ZLattice.covolume_pos 𝓛).ne'
    simp_rw [hL, hR]
    rw [tsum_mul_left, tsum_mul_left, hP, ← (Equiv.neg (ZLattice.dual 𝓛)).tsum_eq, latticeMass]
    simp only [Equiv.neg_apply, NegMemClass.coe_neg]
    push_cast; field_simp
end SGF
