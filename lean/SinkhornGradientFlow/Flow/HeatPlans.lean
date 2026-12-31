module
public import SinkhornGradientFlow.Defs.Shared
public import TauCeti.Probability.Distributions.Gaussian.Isotropic
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import SinkhornGradientFlow.Functional.Gaussian
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-! # Transport and relative entropy of a joint law with respect to a transition

(sh:gauss) and (sh:mix) of the manuscript (l. 9577–9591) in the form used in Sections 8.1 and 8.2: a joint law `μ` with first marginal `q`
is compared with `q(dx) η(x,dy)`. If the rows of `η` satisfy a transport inequality then so do the second marginals, and if `η` is the
Gaussian transition `x ↦ N(x, hI)` and the density of `μ` is `e^{φ(y) - c(x)}`, the relative entropy is at most `(h/2) ∫ |∇φ|²`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ}

/-- the transition `x ↦ N(x, hI)` -/
def heatRow (d : ℕ) (h : ℝ) : Kernel (E d) (E d) :=
  ⟨fun x => multivariateGaussian x (h • 1), measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)⟩

theorem heatRow_apply (h : ℝ) (x : E d) : heatRow d h x = multivariateGaussian x (h • 1) := rfl

instance (h : ℝ) : IsMarkovKernel (heatRow d h) := ⟨fun x => by rw [heatRow_apply]; infer_instance⟩

/-- the mixture of the rows is the convolution -/
theorem heatRow_comp (h : ℝ) (q : Measure (E d)) [SFinite q] : heatRow d h ∘ₘ q = q ∗ multivariateGaussian 0 (h • 1) := by
  have h1 : ∀ x : E d, multivariateGaussian x (h • 1) = (multivariateGaussian (0 : E d) (h • 1)).map (x + ·) := fun x => by
    rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext y; simp
  ext s hs
  rw [Measure.bind_apply hs (heatRow d h).aemeasurable, Measure.conv, Measure.map_apply (by fun_prop) hs, Measure.prod_apply (measurable_add hs)]
  refine lintegral_congr fun x => ?_
  rw [heatRow_apply, h1, Measure.map_apply (by fun_prop) hs]
  rfl

section transport
variable {q : Measure (E d)} [IsProbabilityMeasure q] {μ : Measure (E d × E d)} [IsProbabilityMeasure μ] {η : Kernel (E d) (E d)} [IsMarkovKernel η]

/-- the relative entropy with respect to `q(dx) η(x,dy)` is the average of the relative entropies of the rows -/
theorem klDiv_compProd_eq_lintegral (hμ : μ.fst = q) : klDiv μ (q ⊗ₘ η) = ∫⁻ x, klDiv (μ.condKernel x) (η x) ∂q := by
  have h1 := klDiv_compProd_right (μ := q) (κ := μ.condKernel) (η := η)
  rwa [show q ⊗ₘ μ.condKernel = μ by rw [← hμ]; exact μ.disintegrate _] at h1

/-- **a transport inequality for the rows passes to the mixtures**, (sh:gauss) and (sh:mix) -/
theorem wassersteinEDist_sq_le_klDiv_compProd (hμ : μ.fst = q) {K : ℝ≥0∞} (h1 : HasFiniteMoment 2 μ.snd) (h2 : HasFiniteMoment 2 (η ∘ₘ q))
    (hT : ∀ᵐ x ∂q, ∀ ν : Measure (E d), IsProbabilityMeasure ν → wassersteinEDist 2 ν (η x) ^ 2 ≤ K * klDiv ν (η x)) :
    wassersteinEDist 2 μ.snd (η ∘ₘ q) ^ 2 ≤ K * klDiv μ (q ⊗ₘ η) := by
  have hd : q ⊗ₘ μ.condKernel = μ := by rw [← hμ]; exact μ.disintegrate _
  have hs : μ.snd = μ.condKernel ∘ₘ q := by conv_lhs => rw [← hd, Measure.snd_compProd]
  have hK : Measurable fun x => klDiv (μ.condKernel x) (η x) := Kernel.measurable_klDiv _ _
  set g : E d × E d → ℝ≥0∞ := fun z => (K * klDiv (μ.condKernel z.1) (η z.1)) ^ (1 / 2 : ℝ) with hg
  have hgm : Measurable g := ((hK.comp measurable_fst).const_mul K).pow_const _
  have hdm : Measurable fun x : E d => (x, x) := by fun_prop
  have hsq : ∀ z, g z ^ 2 = K * klDiv (μ.condKernel z.1) (η z.1) := fun z => by
    rw [hg]; simp only
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [hs] at h1 ⊢
  have hπ := Measure.isCoupling_diagonalCoupling q
  have hmp := Measure.measurePreserving_diagonal q
  have e1 : ∀ᵐ z ∂q.diagonalCoupling, z.1 = z.2 := by
    rw [← hmp.map_eq, ae_map_iff hdm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)]
    exact ae_of_all _ fun _ => rfl
  have e2 : ∀ᵐ z ∂q.diagonalCoupling, ∀ ν : Measure (E d), IsProbabilityMeasure ν → wassersteinEDist 2 ν (η z.1) ^ 2 ≤ K * klDiv ν (η z.1) :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae hT
  have key := wassersteinEDist_comp_le_eLpNorm (p := 2) (by norm_num) (by norm_num) h1 h2 hπ (g := g) (by
    filter_upwards [e1, e2] with z hz hz'
    rw [← hz]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [hsq]
    exact hz' _ inferInstance)
  refine (pow_le_pow_left key 2).trans_eq ?_
  rw [eLpNorm_two_sq_eq_lintegral_sq hgm.aemeasurable, ← hmp.lintegral_comp (hgm.pow_const 2)]
  simp only [hsq]
  rw [lintegral_const_mul _ hK, klDiv_compProd_eq_lintegral hμ]

/-- **the logarithmic Sobolev inequality for the rows**: the relative entropy of a joint law with density `e^{φ(y) - c(x)}` -/
theorem klDiv_compProd_heatRow_le (hμ : μ.fst = q) {h : ℝ} (hh : 0 < h) {φ c : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : Measurable c)
    (hd : μ = (q ⊗ₘ heatRow d h).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.2 - c z.1))) :
    klDiv μ (q ⊗ₘ heatRow d h) ≤ ENNReal.ofReal (h / 2) * ∫⁻ y, ENNReal.ofReal (‖∇ φ y‖ ^ 2) ∂μ.snd := by
  have hφm := hφ.continuous.measurable
  have hDm : Measurable (∇ φ) := by
    have := (hφ.continuous_fderiv one_ne_zero).measurable
    exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp this
  set f : E d → E d → ℝ≥0∞ := fun x y => ENNReal.ofReal (Real.exp (φ y - c x)) with hf
  have hfm : Measurable (Function.uncurry f) := by rw [hf]; unfold Function.uncurry; fun_prop
  -- the total mass of almost every row is one
  have h1 : ∀ᵐ x ∂q, ∫⁻ y, f x y ∂heatRow d h x = 1 := by
    have hm1 : Measurable fun x => ∫⁻ y, f x y ∂heatRow d h x := hfm.lintegral_kernel_prod_right
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 measurable_const fun s hs _ => ?_
    rw [setLIntegral_one]
    conv_rhs => rw [← hμ, Measure.fst_apply hs, hd, withDensity_apply _ (measurable_fst hs)]
    rw [show (Prod.fst ⁻¹' s : Set (E d × E d)) = s ×ˢ univ by ext; simp, Measure.setLIntegral_compProd (by exact hfm) hs MeasurableSet.univ]
    simp only [setLIntegral_univ, hf]
  set S : Set (E d) := {x | ∫⁻ y, f x y ∂heatRow d h x = 1}
  have hS : MeasurableSet S := hfm.lintegral_kernel_prod_right (measurableSet_singleton 1)
  classical
  let κ : Kernel (E d) (E d) := Kernel.piecewise hS ((heatRow d h).withDensity f) (heatRow d h)
  have hκ1 : ∀ x ∈ S, κ x = (heatRow d h x).withDensity (f x) := fun x hx => by
    simp only [κ, Kernel.piecewise_apply, ite_eq_left hx, Kernel.withDensity_apply _ hfm]
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    by_cases hx : x ∈ S
    · rw [hκ1 x hx]; exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hx⟩
    · simp only [κ, Kernel.piecewise_apply, ite_eq_right hx]; infer_instance⟩
  have hμκ : μ = q ⊗ₘ κ := by
    rw [hd]
    ext s hs
    rw [withDensity_apply _ hs, Measure.compProd_apply hs, ← lintegral_indicator hs, Measure.lintegral_compProd ((by exact hfm : Measurable fun z : E d × E d => ENNReal.ofReal (Real.exp (φ z.2 - c z.1))).indicator hs)]
    refine lintegral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [hκ1 x hx, withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  have hsnd : μ.snd = κ ∘ₘ q := by rw [hμκ, Measure.snd_compProd]
  have hG : Measurable fun y => ENNReal.ofReal (‖∇ φ y‖ ^ 2) := (hDm.norm.pow_const 2).ennreal_ofReal
  rw [hsnd, Measure.lintegral_bind κ.aemeasurable hG.aemeasurable, ← lintegral_const_mul _ hG.lintegral_kernel]
  conv_lhs => rw [hμκ]
  rw [klDiv_compProd_right]
  refine lintegral_mono_ae ?_
  filter_upwards [h1] with x hx
  have e0 : ∫ y, Real.exp (φ y - c x) ∂multivariateGaussian x (h • 1) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop)]
    have : ∫⁻ y, f x y ∂multivariateGaussian x (h • 1) = 1 := hx
    rw [this, ENNReal.toReal_one]
  have e1 := klDiv_withDensity_multivariateGaussian_smul_one_le x hh (f := fun y => Real.exp (φ y - c x)) (by fun_prop) (fun _ => Real.exp_pos _) e0
  have e2 : ∀ y, ∇ (fun y => Real.log (Real.exp (φ y - c x))) y = ∇ φ y := fun y => by
    simp only [Real.log_exp]
    rw [gradient, gradient, fderiv_sub_const]
  simp only [e2] at e1
  rw [hκ1 x hx]
  exact e1

end transport
end SGF
