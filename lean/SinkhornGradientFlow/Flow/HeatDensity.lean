module
public import SinkhornGradientFlow.Flow.HeatLaw
import SinkhornGradientFlow.GaussianTarget.CrossEntropy
import SinkhornGradientFlow.Functional.Gaussian
import TauCeti.Probability.Distributions.Gaussian.HeatKernel

/-! # Joint laws with a density with respect to `q(dx) N(x, hI)(dy)`

Auxiliary to (sh:first), (sh:mid) and (sh:heat) of the manuscript (l. 9590–9660): the same measures through `q(dx) dy`, the relative entropy as an
integral, and `W₂(P, H_{2h} P) ≤ h √I(P)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ}

theorem heatRow_eq {h : ℝ} (hh : 0 < h) (x : E d) : heatRow d h x = volume.withDensity fun y =>
    ENNReal.ofReal (Real.exp (-(‖y - x‖ ^ 2 / (2 * h)) - d / 2 * Real.log (2 * Real.pi * h))) := by
  have hS : (h • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hh
  rw [heatRow_apply, TauCeti.Probability.multivariateGaussian_eq_withDensity (m := x) hS]
  congr 1; funext y
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDFReal_smul_one hh, heatKernel_apply, finrank_euclideanSpace_fin,
    Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 2
  rw [show 4 * Real.pi * (h / 2) = 2 * Real.pi * h by ring, show 4 * (h / 2) = 2 * h by ring]
  ring

/-- a density with respect to `q(dx) N(x, hI)(dy)` through `q(dx) dy` -/
theorem compProd_heatRow_withDensity {h : ℝ} (hh : 0 < h) (q : Measure (E d)) [SFinite q] {k : E d × E d → ℝ} (hk : Measurable k) :
    (q ⊗ₘ heatRow d h).withDensity (fun z => ENNReal.ofReal (Real.exp (k z))) = (q.prod volume).withDensity fun z =>
      ENNReal.ofReal (Real.exp (k z + (-(‖z.2 - z.1‖ ^ 2 / (2 * h)) - d / 2 * Real.log (2 * Real.pi * h)))) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have h1 : Measurable fun z => ENNReal.ofReal (Real.exp (k z)) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ h1 hF, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, Measure.lintegral_compProd (h1.mul hF),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [heatRow_eq hh, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- the relative entropy of a law with logarithmic density `k` -/
theorem klDiv_eq_integral_of_withDensity_exp {Ω : Type*} [MeasurableSpace Ω] {μ R : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure R]
    {k : Ω → ℝ} (hk : Measurable k) (hμ : μ = R.withDensity fun z => ENNReal.ofReal (Real.exp (k z))) (hf : klDiv μ R ≠ ⊤) :
    Integrable k μ ∧ (klDiv μ R).toReal = ∫ z, k z ∂μ := by
  have hac : μ ≪ R := hμ ▸ withDensity_absolutelyContinuous _ _
  have h1 : llr μ R =ᵐ[μ] k := hac.ae_le (by rw [hμ]; exact llr_withDensity_exp hk.aemeasurable)
  refine ⟨(integrable_congr h1).1 (klDiv_ne_top_iff.1 hf).2, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae h1]

/-- the relative entropy `K` of a joint law with density `e^{φ(y) - c(x)}`: `W₂²(P, H_h q) ≤ 2 h K ≤ h² ∫ |∇φ|² dP` and
`K = ∫ φ dP - ∫ c dq` -/
theorem heat_transport_entropy {q P : PTwo (E d)} {μ : Measure (E d × E d)} [IsProbabilityMeasure μ] (hμ : μ.fst = q.meas) (hP : P.meas = μ.snd)
    {h : ℝ} (hh : 0 < h) {φ c : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : Measurable c)
    (hd : μ = (q.meas ⊗ₘ heatRow d h).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.2 - c z.1)))
    (hi : Integrable (fun y => ‖∇ φ y‖ ^ 2) P.meas) (hci : Integrable c q.meas) :
    Integrable φ P.meas ∧ 0 ≤ ∫ y, φ y ∂P.meas - ∫ x, c x ∂q.meas ∧
    dist P (PTwo.heat h q) ^ 2 ≤ 2 * h * (∫ y, φ y ∂P.meas - ∫ x, c x ∂q.meas) ∧
    2 * h * (∫ y, φ y ∂P.meas - ∫ x, c x ∂q.meas) ≤ h ^ 2 * ∫ y, ‖∇ φ y‖ ^ 2 ∂P.meas := by
  obtain ⟨h1, h2, h3⟩ := heat_transport hμ hP hh hφ hc hd hi
  have mφ : Measurable φ := hφ.continuous.measurable
  obtain ⟨h4, h5⟩ := klDiv_eq_integral_of_withDensity_exp (k := fun z => φ z.2 - c z.1) (by fun_prop) hd h1
  have i1 : Integrable (fun z : E d × E d => c z.1) μ := by
    rw [← hμ, Measure.fst] at hci
    exact hci.comp_measurable measurable_fst
  have i2 : Integrable (fun z : E d × E d => φ z.2) μ := (h4.add i1).congr (ae_of_all _ fun z => by simp)
  have e1 : ∫ z : E d × E d, c z.1 ∂μ = ∫ x, c x ∂q.meas := by
    rw [← hμ, Measure.fst, integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
  have e2 : ∫ z : E d × E d, φ z.2 ∂μ = ∫ y, φ y ∂P.meas := by
    rw [hP, Measure.snd, integral_map measurable_snd.aemeasurable mφ.aestronglyMeasurable]
  rw [integral_sub i2 i1, e1, e2] at h5
  rw [h5] at h2 h3
  refine ⟨?_, h5 ▸ ENNReal.toReal_nonneg, h2, h3⟩
  rw [hP, Measure.snd, integrable_map_measure mφ.aestronglyMeasurable measurable_snd.aemeasurable]; exact i2

section
variable {P : PTwo (E d)} {ψ : E d → ℝ} {h : ℝ}

/-- the density of `H_h P` -/
theorem heat_density_bounds (hh : 0 < h) (P : PTwo (E d)) (y : E d) :
    Integrable (fun x => Real.exp (-(‖y - x‖ ^ 2 / (2 * h)) - d / 2 * Real.log (2 * Real.pi * h))) P.meas ∧
      0 < ∫ x, Real.exp (-(‖y - x‖ ^ 2 / (2 * h)) - d / 2 * Real.log (2 * Real.pi * h)) ∂P.meas := by
  have h1 : Integrable (fun x => Real.exp (-(‖y - x‖ ^ 2 / (2 * h)) - d / 2 * Real.log (2 * Real.pi * h))) P.meas := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (-(d / 2 * Real.log (2 * Real.pi * h)))) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ ‖y - x‖ ^ 2 / (2 * h) := by positivity
    linarith
  exact ⟨h1, integral_exp_pos h1⟩

/-- **(sh:heat)**: `W₂(P, H_{2h} P) ≤ h √I(P)` -/
theorem dist_heat_self_le (hh : 0 < h) (hψ : ContDiff ℝ 1 ψ) (hP : P.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (ψ x)))
    (hi : Integrable (fun y => ‖∇ ψ y‖ ^ 2) P.meas) : dist P (PTwo.heat (2 * h) P) ^ 2 ≤ h ^ 2 * ∫ y, ‖∇ ψ y‖ ^ 2 ∂P.meas := by
  have mψ : Measurable ψ := hψ.continuous.measurable
  set G : E d → E d → ℝ := fun y x => -(‖y - x‖ ^ 2 / (2 * h)) - d / 2 * Real.log (2 * Real.pi * h) with hG
  set D : E d → ℝ := fun y => ∫ x, Real.exp (G y x) ∂P.meas with hD
  have mG : Measurable fun z : E d × E d => G z.1 z.2 := by simp only [hG]; fun_prop
  have mD : Measurable D := (mG.exp.stronglyMeasurable.integral_prod_right' (ν := P.meas)).measurable
  have h1 := heat_density_bounds hh P
  have eD (y) : ENNReal.ofReal (D y) = ∫⁻ x, ENNReal.ofReal (Real.exp (G y x)) ∂P.meas :=
    ofReal_integral_eq_lintegral_ofReal (h1 y).1 (ae_of_all _ fun _ => (Real.exp_pos _).le)
  set μ : Measure (E d × E d) := (P.meas ⊗ₘ heatRow d h).map Prod.swap with hμ
  have hμp : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have m1 : μ.fst = (PTwo.heat h P).meas := by
    rw [hμ, Measure.fst_map_swap, Measure.snd_compProd, PTwo.meas_heat_eq_comp]
  have m2 : P.meas = μ.snd := by rw [hμ, Measure.snd_map_swap, Measure.fst_compProd]
  have hq : (PTwo.heat h P).meas = volume.withDensity fun y => ENNReal.ofReal (D y) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [PTwo.meas_heat_eq_comp, Measure.lintegral_bind (heatRow d h).aemeasurable hF.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
    simp only [heatRow_eq hh, Pi.mul_apply, eD]
    have : ∀ x, ∫⁻ y, F y ∂(volume.withDensity fun y => ENNReal.ofReal (Real.exp (G y x))) = ∫⁻ y, ENNReal.ofReal (Real.exp (G y x)) * F y := fun x =>
      lintegral_withDensity_eq_lintegral_mul _ (by simp only [hG]; fun_prop) hF
    rw [lintegral_congr this, lintegral_lintegral_swap (by simp only [hG]; fun_prop)]
    exact lintegral_congr fun y => lintegral_mul_const _ (by simp only [hG]; fun_prop)
  have hd : μ = ((PTwo.heat h P).meas ⊗ₘ heatRow d h).withDensity fun z => ENNReal.ofReal (Real.exp (ψ z.2 - Real.log (D z.1))) := by
    rw [compProd_heatRow_withDensity hh _ (k := fun z => ψ z.2 - Real.log (D z.1)) (by fun_prop)]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [hμ, lintegral_map hF measurable_swap, Measure.lintegral_compProd (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
      lintegral_prod _ (by fun_prop), hq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (Measurable.lintegral_prod_right' (by fun_prop)), hP,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (Measurable.lintegral_kernel_prod_right' (κ := heatRow d h) (f := fun z => F z.swap) (by fun_prop))]
    simp only [Pi.mul_apply, Prod.swap_prod_mk]
    have e1 (x) : ENNReal.ofReal (Real.exp (ψ x)) * ∫⁻ y, F (y, x) ∂heatRow d h x =
        ∫⁻ y, ENNReal.ofReal (Real.exp (ψ x)) * (ENNReal.ofReal (Real.exp (G y x)) * F (y, x)) := by
      rw [heatRow_eq hh, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_const_mul _ (by simp only [hG]; fun_prop)]; rfl
    have e2 (y) : ENNReal.ofReal (D y) * ∫⁻ x, ENNReal.ofReal (Real.exp (ψ x - Real.log (D y) + (-(‖x - y‖ ^ 2 / (2 * h)) - d / 2 * Real.log (2 * Real.pi * h)))) *
          F (y, x) = ∫⁻ x, ENNReal.ofReal (Real.exp (ψ x)) * (ENNReal.ofReal (Real.exp (G y x)) * F (y, x)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (h1 y).2.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [norm_sub_rev x y, sub_add_eq_add_sub, Real.exp_sub, Real.exp_log (h1 y).2]
      exact mul_div_cancel₀ _ (h1 y).2.ne'
    simp only [e1, e2]
    exact lintegral_lintegral_swap (by simp only [hG]; fun_prop)
  obtain ⟨_, h3, h4⟩ := heat_transport m1 m2 hh hψ mD.log hd hi
  rw [PTwo.heat_heat hh.le hh.le, ← two_mul] at h3
  exact h3.trans h4

end
end SGF
