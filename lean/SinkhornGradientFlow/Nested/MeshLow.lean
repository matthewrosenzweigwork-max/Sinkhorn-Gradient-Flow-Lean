module
public import SinkhornGradientFlow.Nested.MeshSites
import SinkhornGradientFlow.Background.CutLow

/-! # N217: the low frequencies of the array of Section 8.2

Manuscript, l. 10064-10065: `T_a μ_X - 1` in `C^k`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

theorem Par.OK.θ₀_pos {D : Par d N} (hD : D.OK) : 0 < D.θ₀ := by
  have h1 : 0 ≤ √D.n₀ / D.α₀ := div_nonneg (Real.sqrt_nonneg _) hD.α₀_pos.le
  have h2 := hD.us_lt
  have h3 := hD.δ_pos
  unfold Par.us at h2; linarith

/-- **l. 10064–10065** -/
theorem low_frequency {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ C : ℝ, ∀ K : ℝ, 0 < K →
    Along K lam fun e a _ => ∀ X, D.IsMotion e a X → ∀ i ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ i (fun y => D.Tμ ϑ a X y - 1) y‖ ≤ C * (a⁻¹ ^ k * D.t a + a⁻¹ ^ (k + 1) * D.r a) := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨C, hC, h⟩ := Cut.low_frequency hD.cubature (isSymbol_iff.1 hF.symϑ) (hD.θ₀_pos.trans hD.θ₀_lt) hD.θ₂_lt k
  have hC0 := hD.C_pos
  refine ⟨C * (D.C + 1), fun K hK => (Along.of_scale hK (hW.and ((hD.t_le 0 (η := D.C⁻¹) (by positivity)).and (hD.tendsto_t.eventually hD.interp)))).mono hK
    fun e a α he ha hα hα1 hαe ⟨h1, h2, h3⟩ X hX i hi y => ?_⟩
  have ht := Par.t_pos (D := D) a
  have hr := Par.r_pos (D := D) a
  have h4 : D.C * D.t a ≤ 1 := by rw [pow_zero, mul_one] at h2; exact (mul_le_mul_of_nonneg_left h2 hC0.le).trans_eq (mul_inv_cancel₀ hC0.ne')
  refine ((h a (D.C * D.t a) (D.r a) ha h1.2.1 (by positivity) h4 hr.le h1.2.2.1 (D.wt (D.t a)) (fun i => (h3.2 i).1) X hX.1).2 i hi y).trans ?_
  have h5 : 0 ≤ a⁻¹ ^ k * D.t a := by positivity
  have h6 : 0 ≤ a⁻¹ ^ (k + 1) * D.r a := by positivity
  calc _ = C * (D.C * (a⁻¹ ^ k * D.t a) + a⁻¹ ^ (k + 1) * D.r a) := by ring
    _ ≤ C * ((D.C + 1) * (a⁻¹ ^ k * D.t a) + (D.C + 1) * (a⁻¹ ^ (k + 1) * D.r a)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hC0.le h6]) hC.le
    _ = _ := by ring
end SGF.MeshText
