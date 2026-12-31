module
public import SinkhornGradientFlow.Flow.SeparatedScale
import SinkhornGradientFlow.Flow.GaussianConcave
import SinkhornGradientFlow.Flow.FlowDilation
import SinkhornGradientFlow.Generic.LogRatio

/-! # Theorem 2.13 (`s2:sharp`, l. 2147), the lower bound: l. 10262–10311 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ}

/-- the solution of `1 - α² = e λ α` -/
theorem exists_one_sub_sq_eq {s : ℝ} (hs : 0 < s) : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 1 - α ^ 2 = s * α := by
  have h1 : 0 ≤ s ^ 2 + 4 := by positivity
  have h2 := Real.sq_sqrt h1
  have h3 : s < √(s ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by linarith)
  have h4 : √(s ^ 2 + 4) < s + 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  exact ⟨(√(s ^ 2 + 4) - s) / 2, by linarith, by linarith, by nlinarith⟩

theorem isBandLimitedFactor_one : IsBandLimitedFactor fun _ : E d => (1 : ℝ) :=
  ⟨⟨1, one_pos, fun _ => le_rfl⟩, 0, 0, fun x => by simp, fun ξ _ => by
    have : ((0 : SchwartzMap (E d) ℂ) : E d → ℂ) = fun _ => 0 := rfl
    rw [this, Real.fourier_eq]; simp⟩

/-- the background of the constant factor is the Gaussian law of precision `λ` -/
theorem exists_background_one (ε : Coeff) {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : ∃ b : PTwo (E d),
    IsScaledBackground ε lam α (fun _ => 1) b ∧ b ∈ targetClass ⊤ lam lam := by
  have hS : (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.2 hlam)
  have hM : HasFiniteMoment 2 (multivariateGaussian (0 : E d) (lam⁻¹ • 1)) := hasFiniteMoment_iff_memLp_id.2 IsGaussian.memLp_two_id
  let b : PTwo (E d) := WassersteinSpace.mk ⟨multivariateGaussian 0 (lam⁻¹ • 1), inferInstance⟩ hM
  have hb : b.meas = multivariateGaussian 0 (lam⁻¹ • 1) := PTwo.meas_mk _ _
  have hinv : (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = lam • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hh (x v : E d) : iteratedFDeriv ℝ 2 (fun x => -gaussLog 0 (lam⁻¹ • 1) x) x ![v, v] = lam * ‖v‖ ^ 2 := by
    rw [hessian_gaussLog, hinv]
    simp [inner_smul_right]
  refine ⟨b, ?_, fun x => -gaussLog 0 (lam⁻¹ • 1) x, contDiff_gaussLog.neg, fun x v => (hh x v).ge, fun x v => (hh x v).le, hasPotential_gaussLog hS hb⟩
  rw [IsScaledBackground, hb]
  simp [heat]

theorem targetClass_two_of_top {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {m L : ℝ} {p : PTwo V} (hp : p ∈ targetClass ⊤ m L) : p ∈ targetClass 2 m L := by
  obtain ⟨U, h1, h2, h3, h4⟩ := hp
  exact ⟨U, h1.of_le (by exact WithTop.coe_le_coe.2 le_top), h2, h3, h4⟩

/-- the lower bound in the units `m = 1` -/
theorem sharp_lower_unit (hd : 3 ≤ d) {L : ℝ} (hL : 1 < L) : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : Coeff, ε.1 < δ →
    ∃ p ∈ targetClass (V := E d) ⊤ 1 L, HasAnalyticDensity p.meas ∧ IsSeparated ε 1 L (c * sharpRate 1 ε.1) p := by
  obtain ⟨c, hc, H⟩ := mesh_separates hd hL
  have h1 := H 2 (by norm_num) _ isBandLimitedFactor_one ((L - 1) / 2) (by linarith)
  obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨c / √(2 : ℕ), δ, by positivity, hδ, fun ε hε => ?_⟩
  obtain ⟨α, hα, hα1, hαe⟩ := exists_one_sub_sq_eq (s := ε.1 * ((1 + L) / 2)) (mul_pos ε.2 (by linarith))
  obtain ⟨b, hb, hb1⟩ := exists_background_one (d := d) ε (lam := (1 + L) / 2) (by linarith) α
  obtain ⟨p, g, g1, g2, g3, g4⟩ := h2 ⟨ε.2, hε⟩ ε α b rfl hα hα1 hαe hb
  have hp : p ∈ targetClass ⊤ 1 L := by
    have := g2.mem_targetClass hb1 (g3 2 le_rfl)
    rwa [show (1 + L) / 2 - (L - 1) / 2 = 1 by ring, show (1 + L) / 2 + (L - 1) / 2 = L by ring] at this
  exact ⟨p, hp, g1, g4 (targetClass_two_of_top hp)⟩

/-- `√(1/m)` times the rate in the units `m = 1` -/
theorem sharpRate_scale {m : ℝ} (hm : 0 < m) (e : ℝ) : (√m)⁻¹ * sharpRate 1 (m * e) = sharpRate m e := by
  rw [sharpRate, sharpRate, one_mul, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp

/-- **the lower bound of Theorem 2.13** -/
theorem sharp_lower (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ (m L : ℝ) (ε : Coeff), 0 < m → L / m = Λ → m * ε.1 < δ →
    ∃ p ∈ targetClass (V := E d) ⊤ m L, HasAnalyticDensity p.meas ∧ IsSeparated ε m L (c * sharpRate m ε.1) p := by
  obtain ⟨c, δ, hc, hδ, H⟩ := sharp_lower_unit hd hΛ
  refine ⟨c, δ, hc, hδ, fun m L ε hm hL hε => ?_⟩
  obtain ⟨p, h1, h2, h3⟩ := H ⟨m * ε.1, mul_pos hm ε.2⟩ hε
  have hl : 0 < (√m)⁻¹ := by positivity
  have hl2 : ((√m)⁻¹) ^ 2 = m⁻¹ := by rw [inv_pow, Real.sq_sqrt hm.le]
  have h4 := h3.scale hl (ε' := ε) (by rw [hl2]; field_simp)
  have h5 := ((flow_dilation hl (PTwo.meas_scale (√m)⁻¹ p)).2.2.1 ⊤ 1 Λ le_top).1 h1
  have e1 : 1 / ((√m)⁻¹) ^ 2 = m := by rw [hl2]; simp
  have e2 : Λ / ((√m)⁻¹) ^ 2 = L := by rw [hl2, ← hL]; field_simp
  rw [e1, e2] at h4 h5
  refine ⟨_, h5, h2.scale hl, ?_⟩
  rwa [show (√m)⁻¹ * (c * sharpRate 1 (m * ε.1)) = c * ((√m)⁻¹ * sharpRate 1 (m * ε.1)) by ring, sharpRate_scale hm] at h4

end SGF
