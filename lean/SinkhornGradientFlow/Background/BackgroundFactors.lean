module
public import SinkhornGradientFlow.Background.BackgroundExists
import SinkhornGradientFlow.Strip.Nonzero

/-! # The background law from two equal factors

Manuscript, lines 6223–6228: the common Laplace transform of the two factors, and `b_u` as the law of (eq:density-inverse). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the Laplace transform of `g u dw`, l. 6226–6227 -/
theorem laplace_factor (u : V → ℝ) (v : V) : ∫ w, Real.exp ⟪v, w⟫ * u w ∂stdGaussian V = Real.exp (‖v‖ ^ 2 / 2) * heat 1 u v := by
  have k := Probability.integral_comp_add_right_stdGaussian (fun w => Real.exp (‖v‖ ^ 2 / 2) * u w) v
  have e1 : ∫ z, Real.exp (‖v‖ ^ 2 / 2) * u (z + v) ∂stdGaussian V = Real.exp (‖v‖ ^ 2 / 2) * heat 1 u v := by
    rw [integral_const_mul]
    simp only [heat, Real.sqrt_one, one_smul, add_comm]
  rw [← e1, k]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Real.exp_add, real_inner_comm]
  congr 2
  ring
end

namespace TwoFactor
variable {d : ℕ} {ε : Coeff} {lam α : Fin d → ℝ}

theorem dg_eq (a : Fin d → ℝ) : dg a = diagMap a := rfl

/-- **l. 6223–6228**: the common Laplace transform of the two factors `D_#(g u dw)` at `Dz`, and `b_u` is the law of (eq:density-inverse) for them -/
theorem background_from_factors (hα : ∀ i, 0 < α i ∧ α i < 1) (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u)
    {b : PTwo (E d)} (hb : IsBackground ε lam α u b) {μ : Measure (E d)}
    (hμ : μ = ((stdGaussian (E d)).withDensity fun w => ENNReal.ofReal (u w)).map (dg fun i => √(ε.1 * α i))) :
    (∀ z, ∫ y, Real.exp (⟪dg (fun i => √(ε.1 * α i)) z, y⟫ / ε.1) ∂μ = Real.exp (‖dg α z‖ ^ 2 / 2) * heat 1 u (dg α z)) ∧
      ∃ Z : ℝ, Z = ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ ∂μ ∧ 0 < Z ∧
        b.meas = μ.withDensity fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ) / Z) := by
  obtain ⟨cu, ⟨c, c0, hc⟩, ⟨C, hC⟩, -⟩ := Strip.exists_entire_of_isFactor hu
  obtain ⟨cH, hH, hHC⟩ := heat_facts cu hc hC 1
  have hl := lam_pos hα hlam
  have u0 (w : E d) : 0 < u w := c0.trans_le (hc w)
  have H0 (w : E d) : 0 < heat 1 u w := c0.trans_le (hH w)
  have mD : Measurable (rootMap ε α) := (rootMap ε α).continuous.measurable
  have hμ' : μ = ((stdGaussian (E d)).withDensity fun w => ENNReal.ofReal (u w)).map (rootMap ε α) := hμ
  -- the Laplace transform
  have L (z : E d) : ∫ y, Real.exp (⟪rootMap ε α z, y⟫ / ε.1) ∂μ = Real.exp (‖diagMap α z‖ ^ 2 / 2) * heat 1 u (diagMap α z) := by
    rw [hμ', integral_map mD.aemeasurable (by fun_prop), TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) (ae_of_all _ fun w => (u0 w).le), ← laplace_factor]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [smul_eq_mul]
    rw [inner_rootMap hα, mul_div_cancel_left₀ _ ε.2.ne', mul_comm]
  refine ⟨L, _, rfl, ?_⟩
  -- `b` as a multiple of the product of the factors
  obtain ⟨K, K0, hK⟩ := exists_background_eq hα hlam u0 cu H0 cH hb
  obtain ⟨G, hG⟩ : ∃ G : E d → ℝ, G = fun x => ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ := ⟨_, rfl⟩
  have GD (w : E d) : G (rootMap ε α w) = Real.exp (‖diagMap α w‖ ^ 2 / 2) * heat 1 u (diagMap α w) := by rw [hG]; exact L w
  have eG : G = fun x => Real.exp (‖diagMap α (rootInv ε α x)‖ ^ 2 / 2) * heat 1 u (diagMap α (rootInv ε α x)) := by
    funext x; rw [← GD, rootMap_rootInv hα]
  have mG : Measurable G := by
    rw [eG]
    have := cH.measurable
    fun_prop
  have G0 (x : E d) : 0 < G x := by rw [eG]; exact mul_pos (Real.exp_pos _) (H0 _)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = (2 * Real.pi) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) := ⟨_, rfl⟩
  have g₀0 : 0 < g₀ := by rw [hg₀]; positivity
  have std : stdGaussian (E d) = volume.withDensity fun w : E d => ENNReal.ofReal (g₀ * gauss w) := by
    rw [Probability.stdGaussian_eq_withDensity_norm (E d), hg₀]
    simp only [gauss, neg_div]
  have mg : Measurable (gauss : E d → ℝ) := by unfold gauss; fun_prop
  have k1 : b.meas = μ.withDensity fun x => ENNReal.ofReal (K / g₀ * G x) := by
    rw [hK, hμ', withDensity_map_eq mD (by fun_prop), std, ← withDensity_mul _ (by fun_prop) (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 2
    funext w
    have p1 : 0 ≤ g₀ * gauss w := mul_nonneg g₀0.le (Real.exp_pos _).le
    rw [Pi.mul_apply, Pi.mul_apply, ← ENNReal.ofReal_mul (u0 w).le, ← ENNReal.ofReal_mul p1, GD, backDens]
    congr 1
    field_simp
  -- the constant
  have fμ : IsFiniteMeasure μ := by
    rw [hμ']
    have : IsFiniteMeasure ((stdGaussian (E d)).withDensity fun w => ENNReal.ofReal (u w)) :=
      isFiniteMeasure_withDensity_ofReal (Integrable.of_bound (by fun_prop) C (ae_of_all _ hC)).2
    infer_instance
  have k2 : ∫⁻ x, ENNReal.ofReal (K / g₀ * G x) ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← k1, measure_univ]
  have k3 : ∫⁻ x, ENNReal.ofReal (G x) ∂μ = ENNReal.ofReal (g₀ / K) := by
    simp only [ENNReal.ofReal_mul (show 0 ≤ K / g₀ by positivity)] at k2
    rw [lintegral_const_mul _ (by fun_prop)] at k2
    calc _ = ENNReal.ofReal (g₀ / K) * (ENNReal.ofReal (K / g₀) * ∫⁻ x, ENNReal.ofReal (G x) ∂μ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show g₀ / K * (K / g₀) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
      _ = _ := by rw [k2, mul_one]
  have k4 : ∫ x, G x ∂μ = g₀ / K := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (G0 x).le) mG.aestronglyMeasurable, k3, ENNReal.toReal_ofReal (by positivity)]
  have k5 : ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ ∂μ = g₀ / K := by rw [← k4, hG]
  rw [k5]
  refine ⟨by positivity, k1.trans ?_⟩
  congr 1
  funext x
  rw [hG]
  congr 1
  field_simp

end TwoFactor
end SGF
