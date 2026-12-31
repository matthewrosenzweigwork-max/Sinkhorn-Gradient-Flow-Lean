module
public import SinkhornGradientFlow.Background.CutCount
public import SinkhornGradientFlow.Background.Kernel

/-! # Gaussian sums over the sites

Support for the truncations (manuscript, l. 6489-6500 and l. 10104-10112): the derivatives of the Gaussian density decay
from the sites, so the sums of all sites are bounded, and the sites at distance at least `s` from `y` contribute at most a
constant times `e^{-s²/8}`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Nat
noncomputable section
namespace SGF.Cut
variable {d N : ℕ}

theorem contDiff_g {n : WithTop ℕ∞} : ContDiff ℝ n (g : E d → ℝ) := by
  have h : (g : E d → ℝ) = fun x => (2 * Real.pi) ^ (-(d : ℝ) / 2) * gauss x := funext g_eq_gauss
  rw [h]; exact contDiff_const.mul contDiff_gauss

theorem norm_iteratedFDeriv_g_le (i : ℕ) (x : E d) :
    ‖iteratedFDeriv ℝ i (g : E d → ℝ) x‖ ≤ 2 ^ i * i ! * (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 + ‖x‖) ^ i * gauss x) := by
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have h : (g : E d → ℝ) = gconv (Measure.dirac (0 : E d)) (fun x => x) (fun _ => c) := by
    funext x; rw [gconv, integral_dirac, sub_zero, g_eq_gauss, mul_comm]
  have hT : HasTail (Measure.dirac (0 : E d)) (fun x => x) (fun _ => c) :=
    ⟨aestronglyMeasurable_id, aestronglyMeasurable_const, fun r => integrable_dirac eNorm_lt_top⟩
  have h2 := norm_iteratedFDeriv_gconv_le hT i x
  rw [← h, integral_dirac, zero_sub, sub_zero, norm_neg, Real.norm_of_nonneg hc0] at h2
  exact h2.trans_eq (by ring)

/-- polynomials are small against half of the Gaussian exponent -/
theorem exists_pow_mul_gauss_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : E d, (1 + ‖x‖) ^ n * gauss x ≤ C * Real.exp (-(1 / 4 * ‖x‖ ^ 2)) := by
  refine ⟨n ! * Real.exp 2, by positivity, fun x => ?_⟩
  have h1 : (1 + ‖x‖) ^ n ≤ n ! * Real.exp (1 + ‖x‖) := by
    have := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  calc _ ≤ n ! * Real.exp (1 + ‖x‖) * gauss x := by have := gauss_pos x; gcongr
    _ = n ! * Real.exp (1 + ‖x‖ - ‖x‖ ^ 2 / 2) := by rw [gauss, mul_assoc, ← Real.exp_add]; congr 2
    _ ≤ n ! * Real.exp (2 + -(1 / 4 * ‖x‖ ^ 2)) := by gcongr; nlinarith [sq_nonneg (‖x‖ - 2)]
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-- the derivatives of the Gaussian density, with a decaying weight and an exponential factor -/
theorem exists_g_decay (k n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ k, ∀ (x : E d) (s : ℝ), 0 ≤ s → s ≤ ‖x‖ →
    ‖iteratedFDeriv ℝ i (g : E d → ℝ) x‖ ≤ C * Real.exp (-(1 / 4 * s ^ 2)) * (1 + ‖x‖)⁻¹ ^ n := by
  obtain ⟨C, hC, h⟩ := exists_pow_mul_gauss_le (d := d) (k + n)
  refine ⟨2 ^ k * k ! * (2 * Real.pi) ^ (-(d : ℝ) / 2) * C, by positivity, fun i hi x s hs hx => (norm_iteratedFDeriv_g_le i x).trans ?_⟩
  have hg := gauss_pos x
  have h1 : (1 + ‖x‖) ^ i * gauss x ≤ C * Real.exp (-(1 / 4 * s ^ 2)) * (1 + ‖x‖)⁻¹ ^ n := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = (1 + ‖x‖) ^ (i + n) * gauss x := by rw [pow_add]; ring
      _ ≤ (1 + ‖x‖) ^ (k + n) * gauss x := by
        gcongr
        linarith [norm_nonneg x]
      _ ≤ C * Real.exp (-(1 / 4 * ‖x‖ ^ 2)) := h x
      _ ≤ _ := by gcongr
  have h2 : (i ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hi
  have h3 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hi
  calc _ ≤ 2 ^ k * k ! * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (C * Real.exp (-(1 / 4 * s ^ 2)) * (1 + ‖x‖)⁻¹ ^ n) := by gcongr
    _ = _ := by ring

theorem iteratedFDeriv_shift (f : E d → ℝ) (i : ℕ) (z y : E d) : iteratedFDeriv ℝ i (fun y => f (y - z)) y = iteratedFDeriv ℝ i f (y - z) := by
  simpa [sub_eq_add_neg] using iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) i (-z) y

/-- the terms `u(z) g(y - z)` -/
theorem norm_site_le {ι : Type*} {u : E d → ℝ} {U : ℝ} (hu : ∀ z, |u z| ≤ U) (z : ι → E d) (i : ℕ) (j : ι) (y : E d) :
    ContDiff ℝ ∞ (fun y => u (z j) * g (y - z j)) ∧
      ‖iteratedFDeriv ℝ i (fun y => u (z j) * g (y - z j)) y‖ ≤ U * ‖iteratedFDeriv ℝ i g (y - z j)‖ := by
  have h1 : ContDiff ℝ ∞ fun y => g (y - z j) := contDiff_g.comp (contDiff_id.sub contDiff_const)
  refine ⟨contDiff_const.mul h1, ?_⟩
  have e : iteratedFDeriv ℝ i (fun y => u (z j) * g (y - z j)) y = u (z j) • iteratedFDeriv ℝ i (fun y => g (y - z j)) y :=
    iteratedFDeriv_const_smul_apply (a := u (z j)) (h1.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e, norm_smul, iteratedFDeriv_shift]
  exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)

/-- sums of Gaussians over spread sites at distance at least `s` from `y` -/
theorem Spread.gauss_sum (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {m : ι → ℝ} {z : ι → E d} {B : ℝ}, Spread m z B →
    ∀ (u : E d → ℝ) (U s : ℝ) (y : E d), (∀ z, |u z| ≤ U) → 0 ≤ s → (∀ j, s ≤ ‖y - z j‖) → ∀ i ≤ k,
      (Summable fun j => m j * ‖iteratedFDeriv ℝ i g (y - z j)‖) ∧
      ∑' j, m j * ‖iteratedFDeriv ℝ i g (y - z j)‖ ≤ C * Real.exp (-(1 / 4 * s ^ 2)) * B ∧
      ContDiff ℝ ∞ (fun y => ∑' j, m j * (u (z j) * g (y - z j))) ∧
      ‖iteratedFDeriv ℝ i (fun y => ∑' j, m j * (u (z j) * g (y - z j))) y‖ ≤ U * (C * Real.exp (-(1 / 4 * s ^ 2)) * B) := by
  obtain ⟨C, hC, h⟩ := exists_g_decay (d := d) k (d + 1)
  refine ⟨C, hC, fun {ι m z B} hS u U s y hu hs hy i hi => ?_⟩
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  have hw := hS.weight y
  have e : ∀ j, C * Real.exp (-(1 / 4 * s ^ 2)) * (m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) =
      m j * (C * Real.exp (-(1 / 4 * s ^ 2)) * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) := fun j => by ring
  have hle : ∀ j, m j * ‖iteratedFDeriv ℝ i g (y - z j)‖ ≤ C * Real.exp (-(1 / 4 * s ^ 2)) * (m j * (1 + ‖y - z j‖)⁻¹ ^ (d + 1)) := fun j => by
    rw [e]; exact mul_le_mul_of_nonneg_left (h i hi _ s hs (hy j)) (hS.mass_nonneg j)
  have h1 : Summable fun j => m j * ‖iteratedFDeriv ℝ i g (y - z j)‖ :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hS.mass_nonneg j) (norm_nonneg _)) hle (hw.1.mul_left _)
  have h2 : ∑' j, m j * ‖iteratedFDeriv ℝ i g (y - z j)‖ ≤ C * Real.exp (-(1 / 4 * s ^ 2)) * B :=
    (h1.tsum_le_tsum hle (hw.1.mul_left _)).trans (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hw.2 (by positivity))
  have hG : ∀ j, ContDiff ℝ ∞ fun y => u (z j) * g (y - z j) := fun j => (norm_site_le hu z 0 j y).1
  have hb : ∀ n : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j y, ‖iteratedFDeriv ℝ n (fun y => u (z j) * g (y - z j)) y‖ ≤ C' * (1 + ‖y - z j‖)⁻¹ ^ (d + 1) := fun n => by
    obtain ⟨C', hC', h'⟩ := exists_g_decay (d := d) n (d + 1)
    refine ⟨U * C', by positivity, fun j y => (norm_site_le hu z n j y).2.trans ?_⟩
    have := h' n le_rfl (y - z j) 0 le_rfl (norm_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (this.trans_eq ?_) hU
    simp
  refine ⟨h1, h2, (hS.series hG hb).1, ?_⟩
  refine (hS.norm_series_le hG hb (b := fun j => U * ‖iteratedFDeriv ℝ i g (y - z j)‖) ?_ fun j => (norm_site_le hu z i j y).2).trans ?_
  · exact (h1.mul_left U).congr fun j => by ring
  · have e2 : ∀ j, m j * (U * ‖iteratedFDeriv ℝ i g (y - z j)‖) = U * (m j * ‖iteratedFDeriv ℝ i g (y - z j)‖) := fun j => by ring
    simp_rw [e2]; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left h2 hU

section
variable {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ} (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1) (W : ℝ)
include hom h1

/-- omitted sites at distance at least `s` -/
theorem omitted_sites (k : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → 0 < a → a ≤ 1 → (∀ j, ‖X j‖ ≤ a) →
    ∀ (O : Set (Fin N × 𝓛)) (u : E d → ℝ) (U s : ℝ) (y : E d), (∀ z, |u z| ≤ U) → 0 ≤ s → (∀ j ∈ O, s ≤ ‖y - (pos 𝓛 w a j + X j)‖) → ∀ i ≤ k,
      (Summable fun j : O => mass 𝓛 om a j.1 * ‖iteratedFDeriv ℝ i g (y - (pos 𝓛 w a j.1 + X j.1))‖) ∧
      ∑' j : O, mass 𝓛 om a j.1 * ‖iteratedFDeriv ℝ i g (y - (pos 𝓛 w a j.1 + X j.1))‖ ≤ C * Real.exp (-(c * s ^ 2)) ∧
      ‖iteratedFDeriv ℝ i (fun y => ∑' j : O, mass 𝓛 om a j.1 * (u (pos 𝓛 w a j.1 + X j.1) * g (y - (pos 𝓛 w a j.1 + X j.1)))) y‖ ≤
        U * (C * Real.exp (-(c * s ^ 2))) := by
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 W
  obtain ⟨C, hC, h⟩ := Spread.gauss_sum (d := d) k
  refine ⟨C * B, 1 / 4, by positivity, by norm_num, fun w a X hw ha ha1 hX O u U s y hu hs hy i hi => ?_⟩
  obtain ⟨j1, j2, -, j3⟩ := h ((hS w a X hw ha ha1 hX).subtype O) u U s y hu hs (fun j => hy j.1 j.2) i hi
  have e : C * B * Real.exp (-(1 / 4 * s ^ 2)) = C * Real.exp (-(1 / 4 * s ^ 2)) * B := by ring
  rw [e]
  exact ⟨j1, j2, j3⟩

/-- smoothness and bounds of `ρ_X` -/
theorem heatSum_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → a ≤ 1 → ∀ (u : E d → ℝ) (U : ℝ), (∀ z, |u z| ≤ U) → ∀ (w : Fin N → E d) (X : Fin N × 𝓛 → E d),
    (∀ k, ‖w k‖ ≤ W) → (∀ j, ‖X j‖ ≤ a) → ContDiff ℝ ∞ (heatSum u om w a X) ∧ ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (heatSum u om w a X) y‖ ≤ C * U := by
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 W
  obtain ⟨C, hC, h⟩ := Spread.gauss_sum (d := d) k
  refine ⟨C * B, by positivity, fun a ha ha1 u U hu w X hw hX => ⟨?_, fun i hi y => ?_⟩⟩
  · exact (h (hS w a X hw ha ha1 hX) u U 0 0 hu le_rfl (fun j => norm_nonneg _) 0 (Nat.zero_le _)).2.2.1
  · refine (h (hS w a X hw ha ha1 hX) u U 0 y hu le_rfl (fun j => norm_nonneg _) i hi).2.2.2.trans_eq ?_
    simp; ring
end
end SGF.Cut
