module
public import SinkhornGradientFlow.Linear.Separation
public import SinkhornGradientFlow.Linear.TestGradients

/-! # N125, l. 5235–5257: a field for which the right side of (linpf) vanishes is orthogonal to all test gradients -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ε : Coeff} {p : PTwo V} {m : ℝ}

/-- the two weights in the transform of the right side of (linpf) have all exponential moments -/
theorem linpf_weights (hm : 0 < m) (hp : IsStronglyLogConcave m p) {H : V → V} (hH : MemLp H 2 p.meas) :
    (AEStronglyMeasurable (fun y => ε.1 • Real.exp (-selfPot ε p y / ε.1) • H y) p.meas ∧
      ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖ε.1 • Real.exp (-selfPot ε p y / ε.1) • H y‖) p.meas) ∧
    AEStronglyMeasurable (fun y => -(Real.exp (-selfPot ε p y / ε.1) * ⟪condMean ε p p y, H y⟫)) p.meas ∧
      ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖-(Real.exp (-selfPot ε p y / ε.1) * ⟪condMean ε p p y, H y⟫)‖) p.meas := by
  have hε := ε.2
  have hG := hp.hasGaussianMoment hm
  set u : V → ℝ := fun y => -selfPot ε p y / ε.1 with hu
  have huc : Continuous u := by fun_prop
  set w₁ : V → V := fun y => ε.1 • Real.exp (u y) • H y with hw₁
  set w₂ : V → ℝ := fun y => -(Real.exp (u y) * ⟪condMean ε p p y, H y⟫) with hw₂
  have hHm := hH.aestronglyMeasurable
  have m₁ : AEStronglyMeasurable w₁ p.meas := (AEStronglyMeasurable.smul (by fun_prop) hHm).const_smul _
  have m₂ : AEStronglyMeasurable w₂ p.meas :=
    (AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.inner (by fun_prop) hHm)).neg
  have hb : ∀ y, Real.exp (u y) ≤ Real.exp (-selfPot ε p 0 / ε.1) * Real.exp (‖condMean ε p p 0‖ / ε.1 * ‖y‖) := fun y => exp_neg_selfPot_le y
  set c₀ := Real.exp (-selfPot ε p 0 / ε.1)
  set r₀ := ‖condMean ε p p 0‖ / ε.1
  set A := ‖condMean ε p p 0‖ + (1 + 2 / (m * ε.1)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hl : ∀ y, ‖condMean ε p p y‖ ≤ A * Real.exp ‖y‖ := fun y => by
    have h1 := norm_condMean_le (ε := ε) hm hp y
    have h3 := Real.add_one_le_exp ‖y‖
    have h4 : 0 ≤ 2 / (m * ε.1) := by positivity
    have h5 := norm_nonneg y
    have h6 := norm_nonneg (condMean ε p p 0)
    have h7 : ‖condMean ε p p y‖ ≤ A * (‖y‖ + 1) := by rw [hA]; nlinarith [mul_nonneg h6 h5]
    exact h7.trans (mul_le_mul_of_nonneg_left h3 hA0)
  have hbase : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖H y‖) p.meas := fun r => (memLp_exp_norm hG r).integrable_mul hH.norm
  have g₁ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₁ y‖) p.meas := fun r => by
    refine ((hbase (r + r₀)).const_mul (ε.1 * c₀)).mono' (AEStronglyMeasurable.mul (by fun_prop) m₁.norm) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), hw₁, norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (Real.exp_pos _).le,
      add_mul, Real.exp_add]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg (H y))) (by positivity : 0 ≤ Real.exp (r * ‖y‖) * ε.1)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have g₂ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₂ y‖) p.meas := fun r => by
    refine ((hbase (r + r₀ + 1)).const_mul (c₀ * A)).mono' (AEStronglyMeasurable.mul (by fun_prop) m₂.norm) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), hw₂, norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, add_mul, add_mul, Real.exp_add,
      Real.exp_add, one_mul]
    have h1 := (norm_inner_le_norm (𝕜 := ℝ) (condMean ε p p y) (H y)).trans (mul_le_mul_of_nonneg_right (hl y) (norm_nonneg (H y)))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (hb y) h1 (norm_nonneg _) (by positivity)) (Real.exp_pos (r * ‖y‖)).le
    exact h2.trans (le_of_eq (by ring))
  exact ⟨⟨m₁, g₁⟩, m₂, g₂⟩

theorem continuous_transform {w₁ : V → V} {w₂ : V → ℝ} (m₁ : AEStronglyMeasurable w₁ p.meas)
    (g₁ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₁ y‖) p.meas) (m₂ : AEStronglyMeasurable w₂ p.meas)
    (g₂ : ∀ r : ℝ, Integrable (fun y => Real.exp (r * ‖y‖) * ‖w₂ y‖) p.meas) :
    Continuous fun t => ∫ y, Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y) ∂p.meas := by
  have e1 : ∀ t, ∫ y, Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y) ∂p.meas =
      ⟪t, ∫ y, Real.exp ⟪t, y⟫ • w₁ y ∂p.meas⟫ + ∫ y, Real.exp ⟪t, y⟫ • w₂ y ∂p.meas := fun t => by
    have i1 := integrable_exp_inner_smul m₁ g₁ t
    have i2 := integrable_exp_inner_smul m₂ g₂ t
    have i3 : ∫ y, ⟪t, Real.exp ⟪t, y⟫ • w₁ y⟫ ∂p.meas = ⟪t, ∫ y, Real.exp ⟪t, y⟫ • w₁ y ∂p.meas⟫ := integral_inner i1 t
    have i4 : Integrable (fun y => ⟪t, Real.exp ⟪t, y⟫ • w₁ y⟫) p.meas := i1.const_inner t
    rw [← i3, ← integral_add i4 i2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y) = ⟪t, Real.exp ⟪t, y⟫ • w₁ y⟫ + Real.exp ⟪t, y⟫ • w₂ y
    rw [real_inner_smul_right, smul_eq_mul]; ring
  simp only [e1]
  exact (continuous_id.inner (contDiff_exp_weight m₁ g₁).continuous).add (contDiff_exp_weight m₂ g₂).continuous

/-- **N125, l. 5235–5256**: for a field `H ∈ L²(p)`, if the right side of (linpf) vanishes, then `div(pH) = 0` in the sense of distributions, that is
`H` is orthogonal to all test gradients. The law `rowLaw ε p g x` is the conditional law `P(x,·)` -/
theorem inner_gradient_eq_zero_of_linpf (hm : 0 < m) (hp : IsStronglyLogConcave m p) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) {H : V → V}
    (hH : MemLp H 2 p.meas) (h : ∀ᵐ x ∂p.meas, (ε.1)⁻¹ * ∫ y, ⟪H y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x) = 0) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : ∫ y, ⟪gradient φ y, H y⟫ ∂p.meas = 0 := by
  have hε := ε.2
  obtain ⟨⟨m₁, g₁⟩, m₂, g₂⟩ := linpf_weights (ε := ε) hm hp hH
  set u : V → ℝ := fun y => -selfPot ε p y / ε.1 with hu
  set w₁ : V → V := fun y => ε.1 • Real.exp (u y) • H y with hw₁
  set w₂ : V → ℝ := fun y => -(Real.exp (u y) * ⟪condMean ε p p y, H y⟫) with hw₂
  have hT : ∀ t, ∫ y, Real.exp ⟪t, y⟫ * (⟪t, w₁ y⟫ + w₂ y) ∂p.meas = 0 := by
    have hc : Continuous fun x : V => ∫ y, Real.exp ⟪(ε.1)⁻¹ • x, y⟫ * (⟪(ε.1)⁻¹ • x, w₁ y⟫ + w₂ y) ∂p.meas :=
      (continuous_transform m₁ g₁ m₂ g₂).comp (continuous_const.smul continuous_id)
    have hac : (volume : Measure V) ≪ p.meas := by
      obtain ⟨U, hU, h1, h2⟩ := hp
      rw [h2]; exact absolutelyContinuous_tilted (target_moments hm hU h1).1
    have h1 : (fun x : V => ∫ y, Real.exp ⟪(ε.1)⁻¹ • x, y⟫ * (⟪(ε.1)⁻¹ • x, w₁ y⟫ + w₂ y) ∂p.meas) = 0 := by
      refine (Continuous.ae_eq_iff_eq volume hc continuous_const).1 ?_
      filter_upwards [hac.ae_le h] with x hx
      have h2 := (mul_eq_zero.1 hx).resolve_left (inv_ne_zero hε.ne')
      rw [hfg.rowLaw_eq (isDualPair_selfPot ε p) x, integral_rowLaw_selfPot] at h2
      have e2 : ∀ y, kern ε p x y • ⟪H y, x - condMean ε p p y⟫ =
          Real.exp (-selfPot ε p x / ε.1) * (Real.exp ⟪(ε.1)⁻¹ • x, y⟫ * (⟪(ε.1)⁻¹ • x, w₁ y⟫ + w₂ y)) := fun y => by
        have e3 : kern ε p x y = Real.exp (-selfPot ε p x / ε.1) * (Real.exp ⟪(ε.1)⁻¹ • x, y⟫ * Real.exp (u y)) := by
          rw [kern, ← Real.exp_add, ← Real.exp_add, hu, real_inner_smul_left]; congr 1; field_simp; ring
        simp only [hw₁, hw₂, smul_eq_mul, e3, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (H y)]
        field_simp
        ring
      simp only [e2, integral_const_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
    intro t
    have h2 := congrFun h1 (ε.1 • t)
    simp only [smul_smul, Pi.zero_apply] at h2
    rwa [inv_mul_cancel₀ hε.ne', one_smul] at h2
  set ψ : V → ℝ := fun y => Real.exp (-u y) * φ y with hψ
  have hud : ContDiff ℝ ∞ u := (contDiff_selfPot ε p).neg.div_const _
  have hψ1 : ContDiff ℝ ∞ ψ := (hud.neg.exp).mul hφ
  have h2 := integral_gradient_add_eq_zero m₁ g₁ m₂ g₂ hT hψ1 hφc.mul_left
  have e : ∀ y, ⟪gradient ψ y, w₁ y⟫ + ψ y * w₂ y = ε.1 * ⟪gradient φ y, H y⟫ := fun y => by
    have h3 : gradient ψ y = Real.exp (-u y) • gradient φ y + (Real.exp (-u y) * φ y * (ε.1)⁻¹) • condMean ε p p y := by
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
      have hu' : HasFDerivAt u (-(ε.1)⁻¹ • innerSL ℝ (condMean ε p p y)) y := by
        refine ((hasFDerivAt_selfPot ε p y).neg.mul_const (ε.1)⁻¹).congr_fderiv ?_
        ext v; simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]; ring
      have h4 := (hu'.neg.exp).mul (hφ.differentiable (by simp) y).hasFDerivAt
      refine h4.congr_fderiv ?_
      ext v
      simp only [map_add, map_smul, add_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        real_inner_comm v, inner_gradient, Pi.neg_apply]
      rw [← inner_gradient φ y v, real_inner_comm]
      ring
    have h5 : Real.exp (-u y) * Real.exp (u y) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h3]
    simp only [hw₁, hw₂, hψ, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    have h6 : ε.1 * (ε.1)⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    linear_combination (ε.1 * ⟪gradient φ y, H y⟫ ) * h5 + (Real.exp (-u y) * φ y * Real.exp (u y) *
      ⟪condMean ε p p y, H y⟫) * h6
  simp only [e, integral_const_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hε.ne'

/-- in particular a field of `𝒢_p` with this property is zero, l. 5257 -/
theorem eq_zero_of_linpf (hm : 0 < m) (hp : IsStronglyLogConcave m p) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) (H : GradientFields p)
    (h : ∀ᵐ x ∂p.meas, (ε.1)⁻¹ * ∫ y, ⟪H.toLp y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x) = 0) : H = 0 := by
  refine eq_zero_of_inner_test H fun φ hφ => ?_
  rw [inner_eq_integral, ← inner_gradient_eq_zero_of_linpf hm hp hfg (Lp.memLp H.toLp) h hφ.1 hφ.2]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_field p] with x hx
  rw [hx, real_inner_comm]
end SGF.Lin
