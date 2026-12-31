module
public import SinkhornGradientFlow.Nested.MeshSites
import SinkhornGradientFlow.Nested.MeshLow
import SinkhornGradientFlow.Nested.MeshBasic
import SinkhornGradientFlow.Nested.MeshLower
import SinkhornGradientFlow.Background.CutFourier
import SinkhornGradientFlow.Background.CutSmooth

/-! # N217: the Fourier masses and the correction of the second factor

Manuscript, l. 10071-10096. The number of displaced sites enters through `∑ m_i ≤ C (1 + R)^d`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the mass of the retained sites -/
theorem Par.OK.exists_mass {D : Par d N} (hD : D.OK) (W : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ e a, D.Small W a → 0 < D.R e a → ∀ F : Finset (Fin N × D.𝓛), (↑F = D.ret e a) →
    ∑ j ∈ F, D.mass a j ≤ C * (1 + D.R e a) ^ d := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨C, hC, h⟩ := Cut.mass_ball_le (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W
  refine ⟨C * (1 + √d) ^ d, by positivity, fun e a ha hR F hF => ?_⟩
  have h1 := h (D.wt (D.t a)) a 0 ha.2.2.2 ha.1 (fun j => by simpa using ha.1.le) 0 (√d * D.R e a) F (by positivity) fun j hj => by
    have h2 : j ∈ D.ret e a := by rw [← hF]; exact hj
    have h3 := norm_le_of_box (x := D.pos0 a j) h2 hR.le
    rw [Pi.zero_apply, add_zero, sub_zero]
    exact h3
  refine h1.trans ?_
  have h4 : √(d : ℝ) * D.R e a + a ≤ (1 + √d) * (1 + D.R e a) := by nlinarith [Real.sqrt_nonneg (d : ℝ), ha.2.1]
  have h5 := ha.1
  calc _ ≤ C * ((1 + √d) * (1 + D.R e a)) ^ d := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- the integral over the retained array is a finite sum -/
theorem Par.OK.SR_eq_sum {D : Par d N} (hD : D.OK) (e : ℝ) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) :
    D.SR e a X f = ∑ j ∈ (hD.finite_ret e ha).toFinset, D.mass a j * f (D.pos a X j) := by
  rw [← Finset.tsum_subtype', Set.Finite.coe_toFinset]; rfl

/-- **l. 10071–10080**: the total variation of the change of the array, tested with functions bounded by one, and the Fourier masses -/
theorem fourier_mass {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) :
    (∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a _ => ∀ X, D.IsMotion e a X → ∀ f : E d → ℝ, (∀ w, |f w| ≤ 1) →
      D.SR e a X f - D.SR e a 0 f ≤ 2 * D.SR e a 0 (fun _ => 1) ∧ D.SR e a 0 (fun _ => 1) ≤ C * (1 + D.R e a) ^ d) ∧
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X →
      HasBand (D.δ / a) (C * (1 + D.R e a) ^ d * a⁻¹ ^ d) (D.Ψ χ e a α v X) ∧ HasBand (D.θ₂ / a) (C * (1 + D.R e a) ^ d * a⁻¹ ^ d) (D.Tμ ϑ a X) := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  have hom := fun k => (hD.cubature.pos k).le
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨Cm, hCm, hmass⟩ := hD.exists_mass W
  constructor
  · refine ⟨Cm, fun K hK => ((Along.of_scale hK hW).and (Par.R_ge hD.B₀_pos 0 hK)).mono hK fun e a α he ha _ _ _ ⟨h1, _, h2⟩ X hX f hf => ?_⟩
    rw [hD.SR_eq_sum e ha, hD.SR_eq_sum e ha, hD.SR_eq_sum e ha]
    constructor
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h3 := hD.mass_pos ha j
      have h4 := abs_le.1 (hf (D.pos a X j))
      have h5 := abs_le.1 (hf (D.pos a 0 j))
      rw [← mul_sub, mul_one, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) h3.le
    · simp only [mul_one]
      exact hmass e a h1 h2 _ (by simp)
  · intro v hv
    obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
    obtain ⟨e₀, he₀, hsc⟩ := scaled_band (lam := lam) h3 hlam
    have hAb : ∀ K : ℝ, Along K lam fun e _ α => HasBand 1 U (uu e α v) := fun K => ⟨e₀, he₀, hsc⟩
    obtain ⟨C₁, a₁, hC₁, ha₁, ha₁1, hcut⟩ := Cut.hasBand_cutoff (𝓛 := D.𝓛) hom hD.cubature.sum_one W (isSymbol_iff.1 hF.symχ) hD.δ_pos 1
    obtain ⟨C₂, hC₂, hsm⟩ := Cut.hasBand_smooth (𝓛 := D.𝓛) hom hD.cubature.sum_one W (isSymbol_iff.1 hF.symϑ) (hD.θ₀_pos.trans (hD.θ₀_lt.trans hD.θ₁_lt))
    refine ⟨(C₁ * U + C₂) * (1 + Cm), fun K hK => (((Along.of_scale hK hW).and (Par.R_ge hD.B₀_pos 0 hK)).and
      ((Along.of_scale hK (Ioo_mem_nhdsGT ha₁)).and (hAb K))).mono hK fun e a α he ha hα hα1 _ ⟨⟨h4, _, h5⟩, h6, h7⟩ X hX => ?_⟩
    have hX' : ∀ j, ‖X j‖ ≤ a := hX.le h4
    have hXF : ∀ j ∉ (hD.finite_ret e ha).toFinset, X j = 0 := fun j hj => hX.2 j (by simpa using hj)
    have hS := hmass e a h4 h5 (hD.finite_ret e ha).toFinset (by simp)
    have hS0 : 0 ≤ ∑ j ∈ (hD.finite_ret e ha).toFinset, D.mass a j := Finset.sum_nonneg fun j _ => (hD.mass_pos ha j).le
    have hRd : 1 ≤ (1 + D.R e a) ^ d := one_le_pow₀ (by linarith)
    have had : 1 ≤ a⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ ha).2 h4.2.1)
    set S := ∑ j ∈ (hD.finite_ret e ha).toFinset, D.mass a j
    set A := (1 + D.R e a) ^ d
    set T := a⁻¹ ^ d
    have hCU : 0 < C₁ * U := by positivity
    constructor
    · obtain ⟨ν, θ, h8, h9⟩ := Arr.HasBand.exists_factorRep h7 zero_le_one hU.le
      refine Arr.HasBand.mono (hcut a ha h6.2.le ν θ _ h8 (D.wt (D.t a)) X _ h4.2.2.2 hX' hXF) le_rfl ?_
      have h10 : 0 ≤ ν.real univ := measureReal_nonneg
      calc C₁ * ν.real univ * (1 + S) ≤ C₁ * U * (1 + S) := by gcongr
        _ ≤ C₁ * U * ((1 + Cm) * A) := by gcongr; nlinarith
        _ ≤ C₁ * U * ((1 + Cm) * A) * T := le_mul_of_one_le_right (by positivity) had
        _ ≤ (C₁ * U + C₂) * ((1 + Cm) * A) * T := by gcongr; linarith
        _ = _ := by ring
    · refine Arr.HasBand.mono (hsm a ha h4.2.1 (D.wt (D.t a)) X _ h4.2.2.2 hXF) le_rfl ?_
      have h11 : 1 + T * S ≤ (1 + Cm) * A * T := by
        have h12 : T * S ≤ T * (Cm * A) := by gcongr
        have h13 : 1 ≤ A * T := one_le_mul_of_one_le_of_one_le hRd had
        linarith
      calc C₂ * (1 + T * S) ≤ C₂ * ((1 + Cm) * A * T) := by gcongr
        _ ≤ (C₁ * U + C₂) * ((1 + Cm) * A * T) := by gcongr; linarith
        _ = _ := by ring
end SGF.MeshText
