module
public import SinkhornGradientFlow.GaussianTarget.SelfEntropy
import SinkhornGradientFlow.GaussianTarget.CrossSquare
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # The conditional law of the midpoint given the starting point

The second line of (middle-rows), and the identity before (self-entropy), of the manuscript (lines 4148-4182). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}

theorem lintegral_withDensity_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] {G F : X × Y → ℝ≥0∞} (hG : Measurable G) (hF : Measurable F) :
    ∫⁻ p, F p ∂(μ ⊗ₘ κ).withDensity G = ∫⁻ x, ∫⁻ y, G (x, y) * F (x, y) ∂κ x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hF, Measure.lintegral_compProd (hG.mul hF)]
  rfl

/-- the kernel `R` -/
def halfKernel (γ : PTwo (E d)) (β ρ : Fin d → ℝ) : Kernel (E d) (E d) :=
  Kernel.withDensity (Kernel.const _ γ.meas) fun x z => halfDensity β ρ x z

theorem halfKernel_apply (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (x : E d) : halfKernel γ β ρ x =
      multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i)) := by
  rw [halfKernel, Kernel.withDensity_apply _ (measurable_halfDensity β ρ), Kernel.const_apply, halfRow_eq hρ, hγ]

theorem isMarkovKernel_halfKernel (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) : IsMarkovKernel (halfKernel γ β ρ) :=
  ⟨fun x => by rw [halfKernel_apply hρ hγ]; infer_instance⟩

section
variable (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
  (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
include h hρ hγ

/-- the joint law of `(X, M)` against `q(dx) R(x,dz)` -/
theorem IsDualPair.map_fst_midM : (midSpace ε q).map (fun w => (w.1.1, midM ε ρ w)) =
    (q.meas ⊗ₘ halfKernel γ β ρ).withDensity fun p =>
      ENNReal.ofReal (Real.exp ((gaussPot ε ρ p.1 - f p.1) / ε.1)) * bridgeMass ε β ρ q f p.2 := by
  have hf := h.measurable_left
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have hR := isMarkovKernel_halfKernel hρ hγ
  have hRs : IsSFiniteKernel (halfKernel γ β ρ) := inferInstance
  have hb : Measurable fun x => ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1)) := by fun_prop
  have hG : Measurable fun p : E d × E d => ENNReal.ofReal (Real.exp ((gaussPot ε ρ p.1 - f p.1) / ε.1)) *
      bridgeMass ε β ρ q f p.2 := (hb.comp measurable_fst).mul (measurable_bridgeMass.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  set G : E d × E d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp ((gaussPot ε ρ p.1 - f p.1) / ε.1)) *
    bridgeMass ε β ρ q f p.2 with hGd
  have e1 : ∫⁻ p, F p ∂(q.meas ⊗ₘ halfKernel γ β ρ).withDensity G =
      ∫⁻ x, ∫⁻ z, G (x, z) * F (x, z) ∂halfKernel γ β ρ x ∂q.meas :=
    lintegral_withDensity_compProd q.meas (halfKernel γ β ρ) hG hF
  rw [lintegral_map hF (by fun_prop), h.lintegral_bridge_pair hρ hγ (F := fun p => F (p.2, p.1)) (by fun_prop), e1]
  have h1 (x : E d) : ∫⁻ z, G (x, z) * F (x, z) ∂halfKernel γ β ρ x =
      ∫⁻ z, halfDensity β ρ x z * (G (x, z) * F (x, z)) ∂γ.meas := by
    have hr : Measurable fun z => halfDensity β ρ x z := by
      unfold halfDensity; fun_prop
    have hGF : Measurable fun z => G (x, z) * F (x, z) := (hG.mul hF).comp (measurable_prodMk_left (x := x))
    rw [halfKernel, Kernel.withDensity_apply _ (measurable_halfDensity β ρ), Kernel.const_apply,
      lintegral_withDensity_eq_lintegral_mul _ hr hGF]
    rfl
  simp only [h1]
  have hU : Measurable (Function.uncurry fun x z => halfDensity β ρ x z *
      (G (x, z) * F (x, z))) :=
    (measurable_halfDensity β ρ).mul (hG.mul hF)
  rw [lintegral_lintegral_swap hU.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hr : Measurable fun x => halfDensity β ρ z x := by
      unfold halfDensity; fun_prop
  have hF' : Measurable fun x => F (x, z) := by fun_prop
  change bridgeMass ε β ρ q f z * ∫⁻ x, ((fun x => halfDensity β ρ z x) * fun x => F (x, z)) x
    ∂bridgeWeight ε ρ q f = _
  rw [bridgeWeight, lintegral_withDensity_eq_lintegral_mul _ hb (hr.mul hF'),
    ← lintegral_const_mul _ (hb.mul (hr.mul hF'))]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, hGd]
  rw [halfDensity_comm x z]
  ring

theorem measurePreserving_fst_midSpace_aux :
    MeasurePreserving (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) q.meas :=
  (isCoupling_optimalPlan ε q q).measurePreserving_fst.comp (measurePreserving_pair q ε)

/-- **the second identity of (middle-rows)** -/
theorem IsDualPair.condDistrib_midM_right_aux : ∀ᵐ x ∂q.meas,
    condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x =
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))).withDensity
        fun z => ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1)) * bridgeMass ε β ρ q f z := by
  have hf := h.measurable_left
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have hR := isMarkovKernel_halfKernel hρ hγ
  have hRs : IsSFiniteKernel (halfKernel γ β ρ) := inferInstance
  have hfst := measurePreserving_fst_midSpace_aux h hρ hγ
  set D : E d → E d → ℝ≥0∞ := fun x z =>
    ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1)) * bridgeMass ε β ρ q f z with hD
  have hDm : Measurable (Function.uncurry D) := by unfold Function.uncurry; fun_prop
  set N : Kernel (E d) (E d) := Kernel.withDensity (halfKernel γ β ρ) D with hN
  have hNs : IsSFiniteKernel N := Kernel.IsSFiniteKernel.withDensity _ fun x z =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.bridgeMass_ne_top hρ hγ z)
  have hNa (x : E d) : N x = (halfKernel γ β ρ x).withDensity (D x) := Kernel.withDensity_apply _ hDm _
  have hJ : (midSpace ε q).map (fun w => (w.1.1, midM ε ρ w)) = q.meas ⊗ₘ N := by
    rw [h.map_fst_midM hρ hγ]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    change ∫⁻ p, F p ∂(q.meas ⊗ₘ halfKernel γ β ρ).withDensity (Function.uncurry D) = _
    rw [lintegral_withDensity_compProd q.meas (halfKernel γ β ρ) hDm hF, Measure.lintegral_compProd hF]
    refine lintegral_congr fun x => ?_
    have hF' : Measurable fun z => F (x, z) := by fun_prop
    have hD' : Measurable (D x) := hDm.of_uncurry_left
    rw [hNa, lintegral_withDensity_eq_lintegral_mul _ hD' hF']
    rfl
  -- the rows have mass one
  have hNm : Measurable fun x => N x univ := N.measurable_coe MeasurableSet.univ
  have h1 : (fun x => N x univ) =ᵐ[q.meas] fun _ => 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hNm measurable_const fun s hs _ => ?_
    have h2 := congrArg (fun μ : Measure (E d × E d) => μ (s ×ˢ univ)) hJ
    simp only at h2
    rw [Measure.compProd_apply_prod hs MeasurableSet.univ, Measure.map_apply (by fun_prop) (hs.prod MeasurableSet.univ),
      show (fun w : (E d × E d) × E d => (w.1.1, midM ε ρ w)) ⁻¹' s ×ˢ univ = (fun w => w.1.1) ⁻¹' s by
        ext w; simp, hfst.measure_preimage hs.nullMeasurableSet] at h2
    rw [← h2, setLIntegral_one]
  set s : Set (E d) := {x | N x univ = 1} with hs
  have hsm : MeasurableSet s := hNm (measurableSet_singleton 1)
  classical
  set N' : Kernel (E d) (E d) := Kernel.piecewise hsm N (halfKernel γ β ρ) with hN'
  have hNf : IsMarkovKernel N' := ⟨fun x => by
    rw [hN', Kernel.piecewise_apply]
    split_ifs with hx
    · exact ⟨hx⟩
    · infer_instance⟩
  have h3 : ∀ᵐ x ∂q.meas, N' x = N x := by
    filter_upwards [h1] with x hx
    rw [hN', Kernel.piecewise_apply, ite_eq_left]
    exact hx
  have h4 : condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q)
      =ᵐ[(midSpace ε q).map fun w => w.1.1] N' := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop) ?_
    rw [hJ, hfst.map_eq]
    exact Measure.compProd_congr (h3.mono fun x hx => hx.symm)
  rw [hfst.map_eq] at h4
  filter_upwards [h3, h4] with x h5 h6
  rw [h6, h5, hNa, halfKernel_apply hρ hγ]

/-- the entropy of the joint law of `(X, M)` with respect to `q(dx) R(x,dz)` -/
theorem IsDualPair.klDiv_map_fst_midM :
    klDiv ((midSpace ε q).map fun w => (w.1.1, midM ε ρ w)) (q.meas ⊗ₘ halfKernel γ β ρ) ≠ ⊤ ∧
    (klDiv ((midSpace ε q).map fun w => (w.1.1, midM ε ρ w)) (q.meas ⊗ₘ halfKernel γ β ρ)).toReal =
      -selfExcess ε ρ q + (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal / 2 := by
  have hβ (i) : 0 < β i := (hρ i).var_pos
  have hR := isMarkovKernel_halfKernel hρ hγ
  have hRs : IsSFiniteKernel (halfKernel γ β ρ) := inferInstance
  have hε := ε.2
  have hP := h.isProbabilityMeasure_bridgeLaw hρ hγ
  have hf := h.measurable_left
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have hLm : Measurable (bridgeLog ε β ρ q f) := (h.contDiff_bridgeLog hρ hγ).continuous.measurable
  have hK := h.klDiv_bridge_le hρ hγ hβ
  have hKf : klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  -- `log h ∈ L¹(μ)` and `KL(μ|γ) = 2 ∫ log h dμ`
  have hac : (midSpace ε q).map (midM ε ρ) ≪ γ.meas := (klDiv_ne_top_iff.1 hKf).1
  have hllr : llr ((midSpace ε q).map (midM ε ρ)) γ.meas =ᵐ[γ.meas] fun z => 2 * bridgeLog ε β ρ q f z := by
    have := llr_withDensity_exp (R := γ.meas) (f := fun z => 2 * bridgeLog ε β ρ q f z)
      (hLm.const_mul 2).aemeasurable
    rwa [← h.map_midM_eq_exp hρ hγ] at this
  have hi2 : Integrable (fun z => 2 * bridgeLog ε β ρ q f z) ((midSpace ε q).map (midM ε ρ)) :=
    (klDiv_ne_top_iff.1 hKf).2.congr (hac.ae_le hllr)
  have hKe : (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal =
      ∫ z, 2 * bridgeLog ε β ρ q f z ∂(midSpace ε q).map (midM ε ρ) := by
    have := (klDiv_withDensity_exp (by fun_prop) (h.map_midM_eq_exp hρ hγ) hi2).2 hKf
    rw [klDiv_self, ENNReal.toReal_zero] at this
    linarith
  have hi1 : Integrable (bridgeLog ε β ρ q f) ((midSpace ε q).map (midM ε ρ)) :=
    (hi2.const_mul 2⁻¹).congr (ae_of_all _ fun z => by ring)
  set Q := q.meas ⊗ₘ halfKernel γ β ρ with hQ
  set φ : E d × E d → ℝ := fun p => (gaussPot ε ρ p.1 - f p.1) / ε.1 + bridgeLog ε β ρ q f p.2 with hφ
  have hφm : Measurable φ := by fun_prop
  set J := (midSpace ε q).map fun w => (w.1.1, midM ε ρ w) with hJ
  have hJ1 : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hJQ : J = Q.withDensity fun p => ENNReal.ofReal (Real.exp (φ p)) := by
    rw [hJ, h.map_fst_midM hρ hγ]
    congr 1; funext p
    simp only [hφ]
    rw [h.bridgeMass_eq hρ hγ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hfst : MeasurePreserving (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) q.meas :=
    (isCoupling_optimalPlan ε q q).measurePreserving_fst.comp (measurePreserving_pair q ε)
  have hi3 : Integrable (fun x => (gaussPot ε ρ x - f x) / ε.1) q.meas :=
    ((integrable_gaussPot q).sub h.integrable.1).div_const _
  have hi4 : Integrable (fun w : (E d × E d) × E d => (gaussPot ε ρ w.1.1 - f w.1.1) / ε.1) (midSpace ε q) :=
    hfst.integrable_comp_of_integrable hi3
  have hi5 : Integrable (fun w => bridgeLog ε β ρ q f (midM ε ρ w)) (midSpace ε q) :=
    hi1.comp_measurable (measurable_midM ε ρ)
  have hiφ : Integrable φ J := by
    rw [hJ, integrable_map_measure hφm.aestronglyMeasurable (by fun_prop)]
    exact hi4.add hi5
  have hval : ∫ p, φ p ∂J = -selfExcess ε ρ q + 2⁻¹ * (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal := by
    rw [hJ, integral_map (by fun_prop) hφm.aestronglyMeasurable]
    simp only [hφ]
    rw [integral_add hi4 hi5, hKe, integral_const_mul, integral_map (by fun_prop) hLm.aestronglyMeasurable,
      selfExcess_eq h]
    have e1 : ∫ w, (gaussPot ε ρ w.1.1 - f w.1.1) / ε.1 ∂midSpace ε q =
        ∫ x, (gaussPot ε ρ x - f x) / ε.1 ∂q.meas := by
      rw [← hfst.map_eq, integral_map (by fun_prop) (by fun_prop)]
    have e2 : ∫ x, (f x - gaussPot ε ρ x) ∂q.meas = -∫ x, (gaussPot ε ρ x - f x) ∂q.meas := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e1, integral_div, e2]
    ring
  obtain ⟨k1, k2⟩ := klDiv_withDensity_exp hφm hJQ hiφ
  rw [klDiv_self] at k1 k2
  have k0 : klDiv J Q ≠ ⊤ := k1.not.1 (by simp)
  have k3 := k2 k0
  rw [ENNReal.toReal_zero] at k3
  refine ⟨k0, ?_⟩
  rw [div_eq_inv_mul, ← hval]
  linarith

end

/-- **(middle-rows), second line**, and the entropy identity before (self-entropy) -/
theorem IsDualPair.condDistrib_midM_right (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    (∀ᵐ x ∂q.meas, condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x =
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))).withDensity
        fun z => ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1)) * bridgeMass ε β ρ q f z) ∧
    ∫⁻ x, klDiv (condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x)
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))) ∂q.meas ≠ ⊤ ∧
    (∫⁻ x, klDiv (condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x)
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))) ∂q.meas).toReal =
      -selfExcess ε ρ q + (klDiv ((midSpace ε q).map (midM ε ρ)) γ.meas).toReal / 2 := by
  have hR := isMarkovKernel_halfKernel hρ hγ
  have hRs : IsSFiniteKernel (halfKernel γ β ρ) := inferInstance
  have h1 : ∫⁻ x, klDiv (condDistrib (midM ε ρ) (fun w : (E d × E d) × E d => w.1.1) (midSpace ε q) x)
      (multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i))) ∂q.meas =
      klDiv ((midSpace ε q).map fun w => (w.1.1, midM ε ρ w)) (q.meas ⊗ₘ halfKernel γ β ρ) := by
    rw [← compProd_map_condDistrib (X := fun w : (E d × E d) × E d => w.1.1) (Y := midM ε ρ) (by fun_prop) (by fun_prop),
      (measurePreserving_fst_midSpace_aux h hρ hγ).map_eq, klDiv_compProd_right]
    simp only [halfKernel_apply hρ hγ]
  rw [h1]
  exact ⟨h.condDistrib_midM_right_aux hρ hγ, h.klDiv_map_fst_midM hρ hγ⟩

end SGF
