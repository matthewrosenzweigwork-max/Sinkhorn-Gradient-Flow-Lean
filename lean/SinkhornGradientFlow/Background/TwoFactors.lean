module
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.Tilt
import SinkhornGradientFlow.Plans.DensityCoupling

/-! # Dual pairs from two factors

Support for Proposition 5.5 (manuscript, Section 5.4, line 6260). Let `σ` and `β` be measures with
Laplace transforms `G` and `F` at `x/ε`, `Z = ∫ G dσ`, `s = (G/Z) σ` and `p = (H/Z) β` with `H(y) = ∫ e^{x·y/ε} (G/F) dσ`.
Then the conditional mean of `(s, p)` is the mean of the tilt of `β`, and the one of `(s, s)` is the mean of the tilt of
`σ`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- tilting a density `D` by `φ - log D` is tilting by `φ` -/
theorem tilted_withDensity_sub_log {μ : Measure V} {D φ : V → ℝ} (hD : Measurable D) (h0 : ∀ y, 0 < D y)
    (hφ : Measurable φ) : (μ.withDensity fun y => ENNReal.ofReal (D y)).tilted (fun y => φ y - Real.log (D y)) =
      μ.tilted φ := by
  have h1 : ∀ y, D y * Real.exp (φ y - Real.log (D y)) = Real.exp (φ y) := fun y => by
    rw [Real.exp_sub, Real.exp_log (h0 y)]; field_simp [(h0 y).ne']
  have h2 : ∫ y, Real.exp (φ y - Real.log (D y)) ∂(μ.withDensity fun y => ENNReal.ofReal (D y)) =
      ∫ y, Real.exp (φ y) ∂μ := by
    rw [integral_withDensity_ofReal hD fun y => (h0 y).le]
    exact integral_congr_ae (ae_of_all _ h1)
  rw [Measure.tilted, h2, Measure.tilted, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (h0 y).le, ← mul_div_assoc, h1]

variable {ε : Coeff} {σ β : Measure V} {F G H : V → ℝ} {Z : ℝ} {s p : PTwo V}

/-- the dual pair of the two factors -/
theorem isDualPair_of_factors (hFm : Measurable F) (hGm : Measurable G) (hHm : Measurable H) (hF : ∀ x, 0 < F x)
    (hG : ∀ x, 0 < G x) (hH : ∀ y, 0 < H y) (hZ : 0 < Z)
    (hFi : ∀ x, Integrable (fun y => Real.exp (⟪x, y⟫ / ε.1)) β) (hFe : ∀ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β = F x)
    (hHi : ∀ y, Integrable (fun x => G x / F x * Real.exp (⟪x, y⟫ / ε.1)) σ)
    (hHe : ∀ y, ∫ x, G x / F x * Real.exp (⟪x, y⟫ / ε.1) ∂σ = H y)
    (hs : s.meas = σ.withDensity fun x => ENNReal.ofReal (G x / Z))
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (H y / Z)) :
    IsDualPair ε s p (fun x => ε.1 * Real.log (F x)) (fun y => ε.1 * Real.log (H y / Z)) := by
  have hε := ε.2
  have e : ∀ x y : V, Real.exp ((⟪x, y⟫ - ε.1 * Real.log (F x) - ε.1 * Real.log (H y / Z)) / ε.1) =
      Real.exp (⟪x, y⟫ / ε.1) / F x * (Z / H y) := fun x y => by
    have h1 : (⟪x, y⟫ - ε.1 * Real.log (F x) - ε.1 * Real.log (H y / Z)) / ε.1 =
        ⟪x, y⟫ / ε.1 - Real.log (F x) - Real.log (H y / Z) := by field_simp
    rw [h1, Real.exp_sub, Real.exp_sub, Real.exp_log (hF x), Real.exp_log (div_pos (hH y) hZ)]
    field_simp
  have hm : Measurable fun z : V × V => Real.exp (⟪z.1, z.2⟫ / ε.1) / F z.1 * (Z / H z.2) := by fun_prop
  refine ⟨by fun_prop, by fun_prop, ?_⟩
  simp_rw [e]
  refine isCoupling_withDensity_of_lintegral_eq (κ := 1) (by simp) hm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => ?_) (ae_of_all _ fun y => ?_)
  · rw [hp, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have h1 : ∀ y, ENNReal.ofReal (H y / Z) * ENNReal.ofReal (Real.exp (⟪x, y⟫ / ε.1) / F x * (Z / H y)) =
        ENNReal.ofReal (Real.exp (⟪x, y⟫ / ε.1) / F x) := fun y => by
      rw [← ENNReal.ofReal_mul (div_pos (hH y) hZ).le]
      congr 1
      have := (hH y).ne'
      field_simp
    simp_rw [Pi.mul_apply, h1]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hFi x).div_const _)
      (ae_of_all _ fun y => (div_pos (Real.exp_pos _) (hF x)).le), integral_div, hFe, div_self (hF x).ne',
      ENNReal.ofReal_one]
  · rw [hs, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have h1 : ∀ x, ENNReal.ofReal (G x / Z) * ENNReal.ofReal (Real.exp (⟪x, y⟫ / ε.1) / F x * (Z / H y)) =
        ENNReal.ofReal (G x / F x * Real.exp (⟪x, y⟫ / ε.1) / H y) := fun x => by
      rw [← ENNReal.ofReal_mul (div_pos (hG x) hZ).le]
      congr 1
      have := (hF x).ne'
      field_simp
    simp_rw [Pi.mul_apply, h1]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hHi y).div_const _) (ae_of_all _ fun x =>
      (div_pos (mul_pos (div_pos (hG x) (hF x)) (Real.exp_pos _)) (hH y)).le), integral_div, hHe,
      div_self (hH y).ne', ENNReal.ofReal_one]

/-- the conditional mean of the two factors is the mean of a tilt of `β` -/
theorem condMean_of_factors (hHm : Measurable H) (hH : ∀ y, 0 < H y) (hZ : 0 < Z) {f : V → ℝ}
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (H y / Z))
    (h : IsDualPair ε s p f (fun y => ε.1 * Real.log (H y / Z))) (x : V) :
    condMean ε s p x = tiltMean β ((ε.1)⁻¹ • x) := by
  have hε := ε.2
  rw [h.condMean_eq, rowLaw, tiltMean, hp]
  have e : (fun y => (⟪x, y⟫ - ε.1 * Real.log (H y / Z)) / ε.1) =
      fun y => ⟪(ε.1)⁻¹ • x, y⟫ - Real.log (H y / Z) := by
    funext y
    rw [real_inner_smul_left]; field_simp
  rw [e, tilted_withDensity_sub_log (by fun_prop) (fun y => div_pos (hH y) hZ) (by fun_prop)]
end SGF
