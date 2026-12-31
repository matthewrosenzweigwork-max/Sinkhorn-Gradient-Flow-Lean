module
public import SinkhornGradientFlow.Flow.HeatPlans
import SinkhornGradientFlow.Functional.Gaussian
import SinkhornGradientFlow.Flow.Empirical
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

/-! # Gaussian convolution of a law and the transport bounds of Sections 8.1 and 8.2

`H_h q = q * N(0, hI)` as an element of `PTwo`, its semigroup and contraction properties, and (sh:gauss)–(sh:mix), l. 9577–9591, for the
distance on `PTwo`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient
noncomputable section
namespace SGF
variable {d : ℕ}

theorem hasFiniteMoment_conv_gaussian (h : ℝ) (q : PTwo (E d)) : HasFiniteMoment 2 (q.meas ∗ multivariateGaussian 0 (h • 1)) := by
  rw [Measure.conv, hasFiniteMoment_iff_memLp_id]
  have h1 : MemLp (id : E d → E d) 2 q.meas := hasFiniteMoment_iff_memLp_id.1 (WassersteinSpace.hasFiniteMoment q)
  have h2 : MemLp (id : E d → E d) 2 (multivariateGaussian (0 : E d) (h • 1)) := IsGaussian.memLp_two_id
  have h3 := (h1.comp_fst (ν := multivariateGaussian (0 : E d) (h • 1))).add (h2.comp_snd (μ := q.meas))
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 h3

/-- `H_h q`, the convolution with `N(0, hI)` -/
def PTwo.heat (h : ℝ) (q : PTwo (E d)) : PTwo (E d) := WassersteinSpace.mk ⟨q.meas ∗ multivariateGaussian 0 (h • 1), inferInstance⟩ (hasFiniteMoment_conv_gaussian h q)

theorem PTwo.meas_heat (h : ℝ) (q : PTwo (E d)) : (PTwo.heat h q).meas = q.meas ∗ multivariateGaussian 0 (h • 1) := PTwo.meas_mk _ _

theorem PTwo.meas_heat_eq_comp (h : ℝ) (q : PTwo (E d)) : (PTwo.heat h q).meas = heatRow d h ∘ₘ q.meas := by rw [PTwo.meas_heat, heatRow_comp]

/-- the semigroup property -/
theorem PTwo.heat_heat {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (q : PTwo (E d)) : PTwo.heat h (PTwo.heat h' q) = PTwo.heat (h' + h) q := by
  refine PTwo.ext_meas ?_
  rw [PTwo.meas_heat, PTwo.meas_heat, PTwo.meas_heat, Measure.conv_assoc,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ (Matrix.PosSemidef.one.smul hh') (Matrix.PosSemidef.one.smul hh), add_zero, ← add_smul]

/-- contraction under convolution with a common law -/
theorem PTwo.dist_heat_heat_le (h : ℝ) (q p : PTwo (E d)) : dist (PTwo.heat h q) (PTwo.heat h p) ≤ dist q p := by
  rw [WassersteinSpace.dist_def, WassersteinSpace.dist_def]
  refine ENNReal.toReal_mono (WassersteinSpace.wassersteinEDist_ne_top measurable_edist q p) ?_
  change wassersteinEDist 2 (PTwo.heat h q).meas (PTwo.heat h p).meas ≤ wassersteinEDist 2 q.meas p.meas
  rw [PTwo.meas_heat, PTwo.meas_heat]
  exact wassersteinEDist_conv_right_le measurable_edist _ _ _

section transport
variable {q : Measure (E d)} [IsProbabilityMeasure q] {μ : Measure (E d × E d)} [IsProbabilityMeasure μ] {η : Kernel (E d) (E d)} [IsMarkovKernel η]
  {P Q : PTwo (E d)}

/-- (sh:gauss) and (sh:mix) for the distance on `PTwo` -/
theorem dist_sq_le_klDiv_compProd (hμ : μ.fst = q) (hP : P.meas = μ.snd) (hQ : Q.meas = η ∘ₘ q) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ᵐ x ∂q, ∀ ν : Measure (E d), IsProbabilityMeasure ν → wassersteinEDist 2 ν (η x) ^ 2 ≤ ENNReal.ofReal K * klDiv ν (η x))
    (hf : klDiv μ (q ⊗ₘ η) ≠ ⊤) : dist P Q ^ 2 ≤ K * (klDiv μ (q ⊗ₘ η)).toReal := by
  have h1 := wassersteinEDist_sq_le_klDiv_compProd hμ (hP ▸ WassersteinSpace.hasFiniteMoment P) (hQ ▸ WassersteinSpace.hasFiniteMoment Q) hT
  rw [← hP, ← hQ, ← WassersteinSpace.edist_def, edist_dist, ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul hK] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- the Gaussian transition satisfies the transport inequality with constant `2h` -/
theorem heatRow_transport {h : ℝ} (hh : 0 < h) : ∀ᵐ x ∂q, ∀ ν : Measure (E d), IsProbabilityMeasure ν →
    wassersteinEDist 2 ν (heatRow d h x) ^ 2 ≤ ENNReal.ofReal (2 * h) * klDiv ν (heatRow d h x) :=
  ae_of_all _ fun x ν _ => wassersteinEDist_sq_le_multivariateGaussian x hh ν

/-- **the transport and logarithmic Sobolev inequalities along a joint law**: if `μ` has the marginals `q`, `P` and the density
`e^{φ(y) - c(x)}` with respect to `q(dx) N(x,hI)(dy)`, then `W₂²(P, H_h q) ≤ 2h KL ≤ h² ∫ |∇φ|² dP` -/
theorem heat_transport {q P : PTwo (E d)} {μ : Measure (E d × E d)} [IsProbabilityMeasure μ] (hμ : μ.fst = q.meas) (hP : P.meas = μ.snd) {h : ℝ} (hh : 0 < h)
    {φ c : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : Measurable c)
    (hd : μ = (q.meas ⊗ₘ heatRow d h).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.2 - c z.1)))
    (hi : Integrable (fun y => ‖∇ φ y‖ ^ 2) P.meas) :
    klDiv μ (q.meas ⊗ₘ heatRow d h) ≠ ⊤ ∧
    dist P (PTwo.heat h q) ^ 2 ≤ 2 * h * (klDiv μ (q.meas ⊗ₘ heatRow d h)).toReal ∧
    2 * h * (klDiv μ (q.meas ⊗ₘ heatRow d h)).toReal ≤ h ^ 2 * ∫ y, ‖∇ φ y‖ ^ 2 ∂P.meas := by
  have h1 := klDiv_compProd_heatRow_le hμ hh hφ hc hd
  have hI : 0 ≤ ∫ y, ‖∇ φ y‖ ^ 2 ∂P.meas := integral_nonneg fun y => by positivity
  rw [← hP, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity), ← ENNReal.ofReal_mul (by positivity)] at h1
  have hf : klDiv μ (q.meas ⊗ₘ heatRow d h) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  refine ⟨hf, dist_sq_le_klDiv_compProd hμ hP (PTwo.meas_heat_eq_comp h q) (by positivity) (heatRow_transport hh) hf, ?_⟩
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  nlinarith

end transport
end SGF
