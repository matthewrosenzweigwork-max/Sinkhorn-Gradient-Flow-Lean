module
public import SinkhornGradientFlow.Plans.DualPair
import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-! # A coupling with a density of the dual form is optimal

The converse of (gibbs) and the identity (optimality) of the manuscript (lines 3843-3857). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p : PTwo V} {θ ζ : V → ℝ}

/-- potentials that are only integrable have measurable versions -/
theorem exists_isDualPair_of_integrable {πs : Measure (V × V)} (hπs : IsCoupling πs q.meas p.meas)
    (hd : πs = (q.meas.prod p.meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - θ z.1 - ζ z.2) / ε.1)))
    (hθ : Integrable θ q.meas) (hζ : Integrable ζ p.meas) :
    ∃ f g, IsDualPair ε q p f g ∧ θ =ᵐ[q.meas] f ∧ ζ =ᵐ[p.meas] g := by
  refine ⟨hθ.1.mk θ, hζ.1.mk ζ, ⟨hθ.1.stronglyMeasurable_mk.measurable,
    hζ.1.stronglyMeasurable_mk.measurable, ?_⟩, hθ.1.ae_eq_mk, hζ.1.ae_eq_mk⟩
  convert hπs using 1
  rw [hd]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hθ.1.ae_eq_mk,
    Measure.quasiMeasurePreserving_snd.ae hζ.1.ae_eq_mk] with z h1 h2
  rw [← h1, ← h2]

/-- the identity (optimality) for a dual pair -/
theorem IsDualPair.optimality (h : IsDualPair ε q p θ ζ) {π : Measure (V × V)}
    (hπ : IsCoupling π q.meas p.meas) :
    (klDiv π (q.meas.prod p.meas) = ⊤ ↔ klDiv π (optimalPlan ε q p) = ⊤) ∧
    (klDiv π (q.meas.prod p.meas) ≠ ⊤ →
      ∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (klDiv π (q.meas.prod p.meas)).toReal =
        ∫ x, θ x ∂q.meas + ∫ y, ζ y ∂p.meas - ε.1 * (klDiv π (optimalPlan ε q p)).toReal) := by
  have hε := ε.2
  have hθ := h.measurable_left
  have hζ := h.measurable_right
  set R := q.meas.prod p.meas with hR
  set φ : V × V → ℝ := fun z => (⟪z.1, z.2⟫ - θ z.1 - ζ z.2) / ε.1 with hφ
  have hφm : Measurable φ := by fun_prop
  have hs : optimalPlan ε q p = R.withDensity fun z => ENNReal.ofReal (Real.exp (φ z)) := h.optimalPlan_eq
  have := (isCoupling_optimalPlan ε q p).isProbabilityMeasure
  have := hπ.isProbabilityMeasure
  have h1 : optimalPlan ε q p ≪ R := hs ▸ withDensity_absolutelyContinuous _ _
  have h2 : R ≪ optimalPlan ε q p := hs ▸ withDensity_absolutelyContinuous' (by fun_prop)
    (ae_of_all _ fun z => by simp [Real.exp_pos])
  have h3 : llr (optimalPlan ε q p) R =ᵐ[R] φ := by
    rw [hs]; exact llr_withDensity_exp hφm.aemeasurable
  obtain ⟨h4, h5⟩ := h.integral_log_density hπ
  by_cases hac : π ≪ R
  · have hac' := hac.trans h2
    have h6 : llr π R =ᵐ[π] fun z => llr π (optimalPlan ε q p) z + φ z := by
      filter_upwards [llr_add_llr hac' hac, hac.ae_le h3] with z h7 h8
      rw [← h7, Pi.add_apply, h8]
    have h7 : Integrable (llr π R) π ↔ Integrable (llr π (optimalPlan ε q p)) π := by
      rw [integrable_congr h6]; exact integrable_add_iff_integrable_left' h4
    constructor
    · rw [klDiv_eq_top_iff, klDiv_eq_top_iff]
      simp only [hac, hac', true_imp_iff, h7]
    · intro h8
      have h9 := h7.1 (klDiv_ne_top_iff.1 h8).2
      rw [toReal_klDiv_of_measure_eq hac (by simp), toReal_klDiv_of_measure_eq hac' (by simp),
        integral_congr_ae h6, integral_add h9 h4, h5]
      field_simp
      ring
  · have hac' : ¬ π ≪ optimalPlan ε q p := fun h' => hac (h'.trans h1)
    rw [klDiv_of_not_ac hac, klDiv_of_not_ac hac']
    simp

/-- **(optimality)** and its consequence `π_* = π_{q,p}`, with the hypotheses of the text: `π_*` is a
coupling with density `e^{(x·y - θ(x) - ζ(y))/ε}` and `θ ∈ L¹(q)`, `ζ ∈ L¹(p)`. The two relative entropies
are infinite together; the identity is between real numbers when they are finite. -/
theorem optimality {πs : Measure (V × V)} (hπs : IsCoupling πs q.meas p.meas)
    (hd : πs = (q.meas.prod p.meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - θ z.1 - ζ z.2) / ε.1)))
    (hθ : Integrable θ q.meas) (hζ : Integrable ζ p.meas) :
    (∀ π, IsCoupling π q.meas p.meas →
      (klDiv π (q.meas.prod p.meas) = ⊤ ↔ klDiv π πs = ⊤) ∧
      (klDiv π (q.meas.prod p.meas) ≠ ⊤ →
        ∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (klDiv π (q.meas.prod p.meas)).toReal =
          ∫ x, θ x ∂q.meas + ∫ y, ζ y ∂p.meas - ε.1 * (klDiv π πs).toReal)) ∧
    πs = optimalPlan ε q p := by
  obtain ⟨f, g, h, hf, hg⟩ := exists_isDualPair_of_integrable hπs hd hθ hζ
  have e : πs = optimalPlan ε q p := by
    rw [h.optimalPlan_eq, hd]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
      Measure.quasiMeasurePreserving_snd.ae hg] with z h1 h2
    rw [h1, h2]
  refine ⟨fun π hπ => ?_, e⟩
  rw [e, integral_congr_ae hf, integral_congr_ae hg]
  exact h.optimality hπ

end SGF
