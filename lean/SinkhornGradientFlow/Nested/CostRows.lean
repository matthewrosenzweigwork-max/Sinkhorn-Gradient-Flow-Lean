module
public import SinkhornGradientFlow.Cooling.Envelope
public import SinkhornGradientFlow.Plans.SelfFactor
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Flow.MeanDivergence

/-! # Statements of the introduction and Section 2

N001 (l. 203–206), N007 (l. 745) and N039 (l. 2316–2319): the entropic cost of a measure with itself, the uniqueness of the
maximiser of the payoff, and the monotonicity in the coefficient that makes the divergence from a point mass decrease. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
open SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **l. 745**: the optimal plan is the unique maximiser in the definition of `A(q,ν)` -/
theorem payoff_maximizer_unique (ε : Coeff) (q ν : PTwo V) (π : Measure (V × V)) (hπ : IsCoupling π q.meas ν.meas)
    (hk : InformationTheory.klDiv π (q.meas.prod ν.meas) ≠ ⊤) :
    ∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal ≤ payoff ε q ν ∧
      (∫ z, ⟪z.1, z.2⟫ ∂π - ε.1 * (InformationTheory.klDiv π (q.meas.prod ν.meas)).toReal = payoff ε q ν ↔ π = optimalPlan ε q ν) := by
  have h1 := toReal_cost_eq (ε := ε) hπ hk
  have h2 := toReal_cost_eq (ε := ε) (isCoupling_optimalPlan ε q ν) (klDiv_optimalPlan_ne_top ε q ν)
  have hT := entropicTransportCost_le hπ halfSqCost (Coeff.nn ε)
  have h3 := ENNReal.toReal_mono h1.1 hT
  have h4 : entropicCost ε q ν = _ := (congrArg ENNReal.toReal (isOptimalPlan_optimalPlan ε q ν).2.symm).trans h2.2
  rw [h1.2] at h3
  change entropicCost ε q ν ≤ _ at h3
  refine ⟨by rw [payoff]; linarith, fun h => ?_, fun h => ?_⟩
  · refine (existsUnique_optimalPlan ε q ν).choose_spec.2 π ⟨hπ, (ENNReal.toReal_eq_toReal_iff' h1.1 (ne_top_of_le_ne_top h1.1 hT)).1 ?_⟩
    rw [h1.2]
    change _ = entropicCost ε q ν
    rw [h, payoff]; ring
  · subst h; rw [payoff]; linarith

/-- the measure of a constant configuration is the point mass -/
theorem exists_pointMass (a : V) : ∃ s : PTwo V, s.meas = Measure.dirac a :=
  ⟨empirical fun _ : Fin 1 => a, by rw [empirical_meas]; simp [empiricalMeasure]⟩

theorem optimalPlan_pointMass (ε : Coeff) {s p : PTwo V} {a : V} (hs : s.meas = Measure.dirac a) : optimalPlan ε s p = s.meas.prod p.meas := by
  have h := isCoupling_optimalPlan ε s p
  rw [hs] at h ⊢
  rw [h.eq_map_prodMk, Measure.dirac_prod]

theorem entropicCost_pointMass (ε : Coeff) {s p : PTwo V} {a : V} (hs : s.meas = Measure.dirac a) : entropicCost ε s p = ∫ y, ‖a - y‖ ^ 2 / 2 ∂p.meas := by
  rw [entropicCost_eq, planEntropy, optimalPlan_pointMass ε hs, InformationTheory.klDiv_self, hs, Measure.dirac_prod,
    integral_map (by fun_prop) (by fun_prop)]
  simp

/-- the entropy of the optimal plan of a measure with itself vanishes only for a point mass -/
theorem planEntropy_self_pos (ε : Coeff) {p : PTwo V} (hp : ∀ a, p.meas ≠ Measure.dirac a) : 0 < planEntropy ε p p := by
  refine (planEntropy_nonneg ε p p).lt_of_ne fun h => ?_
  have hπ : optimalPlan ε p p = p.meas.prod p.meas := by
    rw [planEntropy, eq_comm, ENNReal.toReal_eq_zero_iff, or_iff_left (klDiv_optimalPlan_ne_top ε p p)] at h
    exact InformationTheory.klDiv_eq_zero_iff.1 h
  set m := ∫ y, y ∂p.meas with hm
  obtain ⟨s, hs⟩ := exists_pointMass m
  refine hp m ?_
  have hi : Integrable (fun y : V => y) p.meas := p.memLp_id.integrable (by norm_num)
  have i2 : ∫ z, ⟪z.1, z.2⟫ ∂p.meas.prod p.meas = ‖m‖ ^ 2 := by
    have hint : Integrable (fun z : V × V => ⟪z.1, z.2⟫) (p.meas.prod p.meas) := integrable_inner_of_isCoupling (hπ ▸ isCoupling_optimalPlan ε p p)
    rw [integral_prod _ hint]
    simp only [integral_inner hi]
    rw [← hm]
    simp only [real_inner_comm m]
    rw [integral_inner hi, ← hm, real_inner_self_eq_norm_sq]
  have h1 : entropicCost ε p p = ∫ y, ‖y‖ ^ 2 ∂p.meas - ‖m‖ ^ 2 := by
    rw [entropicCost_eq, ← h, mul_zero, add_zero, integral_sq_sub_of_isCoupling (isCoupling_optimalPlan ε p p), hπ, i2]; ring
  have h2 : entropicCost ε s p = (∫ y, ‖y‖ ^ 2 ∂p.meas - ‖m‖ ^ 2) / 2 := by
    rw [entropicCost_pointMass ε hs, integral_div, ← totalVar_eq, totalVar]
    simp only [norm_sub_rev m]; rfl
  have h3 : entropicCost ε s s = 0 := by rw [entropicCost_pointMass ε hs, hs]; simp
  have := (sinkhornDiv_eq_zero_iff ε s p).1 (by rw [sinkhornDiv, h1, h2, h3]; ring)
  rw [← this, hs]

/-- **l. 203–206**: `C_ε(p,p) > 0` unless `p` is a point mass; for a point mass it is zero -/
theorem entropicCost_self_pos (ε : Coeff) (p : PTwo V) : 0 ≤ entropicCost ε p p ∧ (0 < entropicCost ε p p ↔ ∀ a, p.meas ≠ Measure.dirac a) := by
  have h0 : 0 ≤ entropicCost ε p p := by have := half_dist_sq_le_entropicCost ε p p; rwa [dist_self, zero_pow two_ne_zero, zero_div] at this
  refine ⟨h0, fun h a ha => ?_, fun h => ?_⟩
  · rw [entropicCost_pointMass ε ha, ha] at h; simp at h
  · have h1 := mul_planEntropy_le ε p p
    rw [dist_self] at h1
    have := mul_pos ε.2 (planEntropy_self_pos ε h)
    linarith

/-- **l. 2316–2319**: for a point mass the cross cost does not depend on the coefficient; `C_ε(p,p)` is strictly increasing in `ε` if `p` is not a point mass;
so a smaller coefficient gives a larger divergence from a point mass -/
theorem smaller_coefficient_larger_divergence {ε ε' : Coeff} (hε : ε.1 < ε'.1) {s p : PTwo V} {a : V} (hs : s.meas = Measure.dirac a)
    (hp : ∀ b, p.meas ≠ Measure.dirac b) :
    entropicCost ε s p = entropicCost ε' s p ∧ entropicCost ε p p < entropicCost ε' p p ∧ sinkhornDiv ε' s p < sinkhornDiv ε s p := by
  have h1 : entropicCost ε s p = entropicCost ε' s p := by rw [entropicCost_pointMass ε hs, entropicCost_pointMass ε' hs]
  have h1' : entropicCost ε s s = entropicCost ε' s s := by rw [entropicCost_pointMass ε hs, entropicCost_pointMass ε' hs]
  have h2 : entropicCost ε p p < entropicCost ε' p p := by
    have := entropicCost_sub_le ε' ε p p
    have := mul_pos (sub_pos.2 hε) (planEntropy_self_pos ε' hp)
    linarith
  refine ⟨h1, h2, ?_⟩
  rw [sinkhornDiv, sinkhornDiv, h1, h1']; linarith

end SGF
