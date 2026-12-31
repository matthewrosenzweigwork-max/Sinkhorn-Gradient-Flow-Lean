module
public import SinkhornGradientFlow.GaussianTarget.Reference
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import SinkhornGradientFlow.GaussianTarget.PlanMoments
import TauCeti.InformationTheory.KullbackLeibler.Basic
import SinkhornGradientFlow.GaussianTarget.Optimality
import SinkhornGradientFlow.GaussianTarget.CrossSquare
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Plans.SelfFactor

/-! # The relative entropy of the cross plan with respect to the Gaussian transition

(HR) and (split) of the manuscript (lines 4030-4059): for `r` with `KL(r | γ) < ∞` the entropy
`ℋ(q,r) = ∫ KL(π_{q,r}(·|x) | P(x,·)) dq(x)`, its minimality among the couplings and its value, and
`S_ε(q,γ) = ε ℋ(q,γ) + ε ℓ_q` with `ℓ_q = (1/ε) ∫ (f_q - f_γ) dq`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- change of the reference measure by an integrable logarithmic density -/
theorem klDiv_withDensity_exp {Ω : Type*} [MeasurableSpace Ω] {π R S : Measure Ω} [IsProbabilityMeasure π]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] {φ : Ω → ℝ} (hφ : Measurable φ)
    (hS : S = R.withDensity fun z => ENNReal.ofReal (Real.exp (φ z))) (hi : Integrable φ π) :
    (klDiv π S = ⊤ ↔ klDiv π R = ⊤) ∧
      (klDiv π R ≠ ⊤ → (klDiv π S).toReal = (klDiv π R).toReal - ∫ z, φ z ∂π) := by
  have h1 : S ≪ R := hS ▸ withDensity_absolutelyContinuous _ _
  have h2 : R ≪ S := hS ▸ withDensity_absolutelyContinuous' (by fun_prop)
    (ae_of_all _ fun z => by simp [Real.exp_pos])
  have h3 : llr S R =ᵐ[R] φ := by rw [hS]; exact llr_withDensity_exp hφ.aemeasurable
  by_cases hac : π ≪ R
  · have hac' := hac.trans h2
    have h6 : llr π R =ᵐ[π] fun z => llr π S z + φ z := by
      filter_upwards [llr_add_llr hac' hac, hac.ae_le h3] with z h7 h8
      rw [← h7, Pi.add_apply, h8]
    have h7 : Integrable (llr π R) π ↔ Integrable (llr π S) π := by
      rw [integrable_congr h6]; exact integrable_add_iff_integrable_left' hi
    constructor
    · rw [klDiv_eq_top_iff, klDiv_eq_top_iff]
      simp only [hac, hac', true_imp_iff, h7]
    · intro h8
      have h9 := h7.1 (klDiv_ne_top_iff.1 h8).2
      rw [toReal_klDiv_of_measure_eq hac (by simp), toReal_klDiv_of_measure_eq hac' (by simp),
        integral_congr_ae h6, integral_add h9 hi]
      ring
  · have hac' : ¬ π ≪ S := fun h' => hac (h'.trans h1)
    rw [klDiv_of_not_ac hac, klDiv_of_not_ac hac']
    simp

section marginal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]

/-- replacing the second marginal in the reference measure adds the relative entropy of the marginals -/
theorem klDiv_prod_eq_add {μ : Measure X} {ν ν' : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {π : Measure (X × Y)} [IsProbabilityMeasure π] (h : π.map Prod.snd = ν) :
    klDiv π (μ.prod ν') = klDiv π (μ.prod ν) + klDiv ν ν' := by
  have hsw (R : Measure (X × Y)) [IsFiniteMeasure R] : klDiv π R = klDiv (π.map Prod.swap) (R.map Prod.swap) :=
    (Measure.klDiv_map_measurableEquiv π R MeasurableEquiv.prodComm).symm
  have hp : IsProbabilityMeasure (π.map Prod.swap) := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hf : (π.map Prod.swap).fst = ν := by rw [Measure.fst_map_swap, ← h]; rfl
  have hd : π.map Prod.swap = ν ⊗ₘ (π.map Prod.swap).condKernel := by
    rw [← hf]; exact ((π.map Prod.swap).disintegrate _).symm
  rw [hsw, hsw, Measure.prod_swap, Measure.prod_swap, hd, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_eq_add_lintegral, klDiv_compProd_eq_add_lintegral, klDiv_self, zero_add, add_comm]

end marginal

variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}

/-- `ℋ(q,r) = ∫ KL(π_{q,r}(·|x) | P(x,·)) dq(x)` -/
def crossEntropy (ε : Coeff) (ρ : Fin d → ℝ) (q r : PTwo (E d)) : ℝ≥0∞ :=
  ∫⁻ x, klDiv ((optimalPlan ε q r).condKernel x) (gaussRow ε ρ x) ∂q.meas

/-- the entropy of a coupling with respect to `q(dx) P(x,dy)` is the average of the entropies of its rows -/
theorem klDiv_compProd_gaussRow {q r : PTwo (E d)} {π : Measure (E d × E d)} [IsProbabilityMeasure π]
    (hπ : IsCoupling π q.meas r.meas) :
    klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ) = ∫⁻ x, klDiv (π.condKernel x) (gaussRow ε ρ x) ∂q.meas := by
  have hf : π.fst = q.meas := hπ.fst_eq
  have h1 := klDiv_compProd_right (μ := q.meas) (κ := π.condKernel) (η := gaussRowKernel ε ρ)
  have h2 : q.meas ⊗ₘ π.condKernel = π := by rw [← hf]; exact π.disintegrate _
  rw [h2] at h1
  exact h1

theorem crossEntropy_eq (ε : Coeff) (ρ : Fin d → ℝ) (q r : PTwo (E d)) :
    crossEntropy ε ρ q r = klDiv (optimalPlan ε q r) (q.meas ⊗ₘ gaussRowKernel ε ρ) :=
  (klDiv_compProd_gaussRow (isCoupling_optimalPlan ε q r)).symm

theorem integrable_gaussPot (q : PTwo (E d)) : Integrable (gaussPot ε ρ) q.meas := by
  unfold gaussPot
  refine ((integrable_finsetSum _ fun i _ => ?_).div_const 2).add (integrable_const _)
  exact (memLp_coord q i).integrable_sq.const_mul _

theorem integrable_inner_coupling {q r : PTwo (E d)} {π : Measure (E d × E d)}
    (hπ : IsCoupling π q.meas r.meas) : Integrable (fun z : E d × E d => ⟪z.1, z.2⟫) π :=
  integrable_inner_of_isCoupling hπ

/-- the identity for every coupling (lines 4036-4043); the two relative entropies are infinite together -/
theorem klDiv_coupling_eq (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q r : PTwo (E d)} (hr : klDiv r.meas γ.meas ≠ ⊤)
    {π : Measure (E d × E d)} (hπ : IsCoupling π q.meas r.meas) :
    (klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ) = ⊤ ↔ klDiv π (q.meas.prod r.meas) = ⊤) ∧
    (klDiv π (q.meas.prod r.meas) ≠ ⊤ → ε.1 * (klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ)).toReal =
      ε.1 * (klDiv π (q.meas.prod r.meas)).toReal + ε.1 * (klDiv r.meas γ.meas).toReal -
        ∫ z, ⟪z.1, z.2⟫ ∂π + (∫ x, gaussPot ε ρ x ∂q.meas + ∫ y, gaussPot ε ρ y ∂r.meas)) := by
  have hε := ε.2
  have := hπ.isProbabilityMeasure
  have hm : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have i1 := integrable_inner_coupling hπ
  have i2 : Integrable (fun z : E d × E d => gaussPot ε ρ z.1) π :=
    hπ.measurePreserving_fst.integrable_comp_of_integrable (integrable_gaussPot q)
  have i3 : Integrable (fun z : E d × E d => gaussPot ε ρ z.2) π :=
    hπ.measurePreserving_snd.integrable_comp_of_integrable (integrable_gaussPot r)
  have i4 : Integrable (fun z : E d × E d => ⟪z.1, z.2⟫ - gaussPot ε ρ z.1) π := i1.sub i2
  obtain ⟨h1, h2⟩ := klDiv_withDensity_exp (π := π) (by fun_prop) (compProd_gaussRowKernel hγ hρ q)
    ((i4.sub i3).div_const ε.1)
  have h3 := klDiv_prod_eq_add (μ := q.meas) (ν' := γ.meas) (π := π) hπ.snd_eq
  have h4 : klDiv π (q.meas.prod γ.meas) = ⊤ ↔ klDiv π (q.meas.prod r.meas) = ⊤ := by
    rw [h3, ENNReal.add_eq_top]; simp [hr]
  refine ⟨h1.trans h4, fun h5 => ?_⟩
  rw [h2 (h4.not.2 h5), h3, ENNReal.toReal_add h5 hr, integral_div, integral_sub i4 i3, integral_sub i1 i2,
    hπ.integral_comp_fst hm.aestronglyMeasurable, hπ.integral_comp_snd hm.aestronglyMeasurable]
  field_simp
  ring

/-- **(HR)**: the plan `π_{q,r}` minimises the relative entropy with respect to `q(dx) P(x,dy)`, and the value -/
theorem crossEntropy_spec (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    {q r : PTwo (E d)} (hr : klDiv r.meas γ.meas ≠ ⊤) :
    IsLeast {a | ∃ π, IsCoupling π q.meas r.meas ∧ a = klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ)}
      (crossEntropy ε ρ q r) ∧
    crossEntropy ε ρ q r ≠ ⊤ ∧
    ε.1 * (crossEntropy ε ρ q r).toReal = ε.1 * (klDiv r.meas γ.meas).toReal +
      (∫ x, gaussPot ε ρ x ∂q.meas + ∫ y, gaussPot ε ρ y ∂r.meas) - payoff ε q r := by
  have hε := ε.2
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q r
  have hc := isCoupling_optimalPlan ε q r
  have := hc.isProbabilityMeasure
  have o := h.optimality hc
  rw [klDiv_self] at o
  have o1 : klDiv (optimalPlan ε q r) (q.meas.prod r.meas) ≠ ⊤ := o.1.not.2 (by simp)
  have o2 := o.2 o1
  obtain ⟨k1, k2⟩ := klDiv_coupling_eq hγ hρ hr hc
  have k3 := k2 o1
  have hp := (payoff_spec ε q r).1 f g h
  have hfin : crossEntropy ε ρ q r ≠ ⊤ := by rw [crossEntropy_eq]; exact k1.not.2 o1
  have hval : ε.1 * (crossEntropy ε ρ q r).toReal = ε.1 * (klDiv r.meas γ.meas).toReal +
      (∫ x, gaussPot ε ρ x ∂q.meas + ∫ y, gaussPot ε ρ y ∂r.meas) - payoff ε q r := by
    rw [crossEntropy_eq, k3, hp]
    simp only [ENNReal.toReal_zero, mul_zero, sub_zero] at o2
    linarith
  refine ⟨⟨⟨_, hc, crossEntropy_eq ε ρ q r⟩, ?_⟩, hfin, hval⟩
  rintro _ ⟨π, hπ, rfl⟩
  by_cases ht : klDiv π (q.meas ⊗ₘ gaussRowKernel ε ρ) = ⊤
  · rw [ht]; exact le_top
  · obtain ⟨m1, m2⟩ := klDiv_coupling_eq hγ hρ hr hπ
    have m3 := m2 (m1.not.1 ht)
    have m4 := (h.optimality hπ).2 (m1.not.1 ht)
    rw [← ENNReal.toReal_le_toReal hfin ht, ← mul_le_mul_iff_right₀ hε, hval, m3, hp]
    have : 0 ≤ ε.1 * (klDiv π (optimalPlan ε q r)).toReal := by positivity
    linarith

/-- `ℓ_q = (1/ε) ∫ (f_q - f_γ) dq`, written with `A(q,q) = 2 ∫ f_q dq` -/
def selfExcess (ε : Coeff) (ρ : Fin d → ℝ) (q : PTwo (E d)) : ℝ :=
  ε.1⁻¹ * (payoff ε q q / 2 - ∫ x, gaussPot ε ρ x ∂q.meas)

theorem selfExcess_eq {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) :
    selfExcess ε ρ q = 1 / ε.1 * ∫ x, (f x - gaussPot ε ρ x) ∂q.meas := by
  rw [selfExcess, (payoff_spec ε q q).1 f f h, integral_sub h.integrable.1 (integrable_gaussPot q)]
  ring

/-- **(split)**: `S_ε(q,γ) = ε ℋ(q,γ) + ε ℓ_q` -/
theorem sinkhornDiv_split (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (q : PTwo (E d)) :
    sinkhornDiv ε q γ = ε.1 * (crossEntropy ε ρ q γ).toReal + ε.1 * selfExcess ε ρ q := by
  have hε := ε.2
  have h1 := (crossEntropy_spec (q := q) hγ hρ (r := γ) (by rw [klDiv_self]; simp)).2.2
  have h2 := (payoff_spec ε γ γ).1 _ _ (isDualPair_gaussPot hγ hρ)
  rw [klDiv_self] at h1
  rw [sinkhornDiv_eq_payoff, h1, h2, selfExcess]
  field_simp
  simp only [ENNReal.toReal_zero]
  ring

end SGF
