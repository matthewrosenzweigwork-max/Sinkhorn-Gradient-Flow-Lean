module
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Independent.StartRows
import SinkhornGradientFlow.Flow.ExpMoment

/-! # Mean and covariance of the targets of Lemma C.10 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.StartText

theorem integral_mul_eq_zero_of_condExp {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m0) {F G : Ω → ℝ}
    (hG : StronglyMeasurable[m] G) (hF : Integrable F μ) (hFG : Integrable (F * G) μ) (h : μ[F | m] =ᵐ[μ] 0) : ∫ x, F x * G x ∂μ = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_right hG hFG hF
  have h2 : ∫ x, (F * G) x ∂μ = ∫ x, (μ[F * G | m]) x ∂μ := (integral_condExp hm).symm
  change ∫ x, (F * G) x ∂μ = 0
  rw [h2, integral_congr_ae (h1.trans (h.mul (ae_eq_refl G)))]
  simp

variable {ι : Type} [Fintype ι] {B θ₀ c₀ K₀ t : ℝ} {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} {r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ}

theorem _root_.SGF.IsStartTarget.moments (hp : IsStartTarget B θ₀ c₀ K₀ t p r) : (∫ z, z ∂p.meas = 0) ∧
    ∀ u w, covarianceBilin p.meas u w = (1 - θ₀ * t ^ 30) * ⟪firstPart u, firstPart w⟫ + B ^ 2 * (lastPart u * lastPart w) := by
  have : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  have m2 : MemLp (fun z => z) 2 p.meas := p.memLp_id
  have mi : ∀ u, MemLp (fun z => ⟪z, u⟫) 2 p.meas := fun u => m2.inner_const u
  have ml : MemLp lastPart 2 p.meas := by
    have : (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) = fun z => ⟪z, withLast 0 1⟫ := funext fun z => by rw [inner_split]; simp
    rw [this]; exact mi _
  have mf : ∀ u, MemLp (fun z => ⟪firstPart z, u⟫) 2 p.meas := fun u => by
    have : (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ⟪firstPart z, u⟫) = fun z => ⟪z, withLast u 0⟫ := funext fun z => by rw [inner_split]; simp
    rw [this]; exact mi _
  have hle : MeasurableSpace.comap (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) inferInstance ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (ι ⊕ Unit))) :=
    measurable_lastPart.comap_le
  have sl : StronglyMeasurable[MeasurableSpace.comap (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) inferInstance] (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) :=
    (comap_measurable _).stronglyMeasurable
  have e0 : ∀ u, ∫ z, ⟪firstPart z, u⟫ ∂p.meas = 0 := fun u => by
    rw [← integral_condExp hle, integral_congr_ae (hp.cond_mean u)]; simp
  have e1 : ∀ u w, ∫ z, ⟪firstPart z, u⟫ * ⟪firstPart z, w⟫ ∂p.meas = (1 - θ₀ * t ^ 30) * ⟪u, w⟫ := fun u w => by
    rw [← integral_condExp hle, integral_congr_ae (hp.cond_cov u w)]; simp
  have e2 : ∀ u, ∫ z, ⟪firstPart z, u⟫ * lastPart z ∂p.meas = 0 := fun u =>
    integral_mul_eq_zero_of_condExp hle sl ((mf u).integrable one_le_two) ((mf u).integrable_mul ml) (hp.cond_mean u)
  have e3 : ∫ z, lastPart z ∂p.meas = 0 := by
    have := integral_map (μ := p.meas) measurable_lastPart.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [← this, hp.last_marginal]; exact integral_id_gaussianReal
  have e4 : ∫ z, lastPart z * lastPart z ∂p.meas = B ^ 2 := by
    have := integral_map (μ := p.meas) measurable_lastPart.aemeasurable (f := fun x : ℝ => x * x) (by fun_prop)
    rw [← this, hp.last_marginal]
    have hv := variance_id_gaussianReal (μ := 0) (v := ⟨B ^ 2, sq_nonneg B⟩)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp only [id]; exact integral_id_gaussianReal)] at hv
    simp only [id] at hv
    simp only [← pow_two]
    exact hv
  have mean : ∫ z, z ∂p.meas = 0 := by
    refine ext_inner_left ℝ fun u => ?_
    rw [inner_zero_right, ← integral_inner (m2.integrable one_le_two)]
    have : ∀ z, ⟪u, z⟫ = ⟪firstPart z, firstPart u⟫ + lastPart u * lastPart z := fun z => by rw [real_inner_comm, inner_split, mul_comm (lastPart z)]
    simp only [this]
    rw [integral_add ((mf _).integrable one_le_two) ((ml.integrable one_le_two).const_mul _), e0, integral_const_mul, e3, mul_zero, add_zero]
  refine ⟨mean, fun u w => ?_⟩
  rw [covarianceBilin_apply m2]
  have h : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit), ⟪u, z - ∫ x, id x ∂p.meas⟫ * ⟪w, z - ∫ x, id x ∂p.meas⟫ =
      (⟪firstPart z, firstPart u⟫ * ⟪firstPart z, firstPart w⟫ + lastPart w * (⟪firstPart z, firstPart u⟫ * lastPart z)) +
        (lastPart u * (⟪firstPart z, firstPart w⟫ * lastPart z) + lastPart u * lastPart w * (lastPart z * lastPart z)) := fun z => by
    simp only [id]
    rw [mean, sub_zero, real_inner_comm, inner_split, real_inner_comm z w, inner_split z w]; ring
  simp only [h]
  have i1 : Integrable (fun z => ⟪firstPart z, firstPart u⟫ * ⟪firstPart z, firstPart w⟫) p.meas := (mf (firstPart u)).integrable_mul (mf (firstPart w))
  have i2 : Integrable (fun z => lastPart w * (⟪firstPart z, firstPart u⟫ * lastPart z)) p.meas := ((mf (firstPart u)).integrable_mul ml).const_mul (lastPart w)
  have i3 : Integrable (fun z => lastPart u * (⟪firstPart z, firstPart w⟫ * lastPart z)) p.meas := ((mf (firstPart w)).integrable_mul ml).const_mul (lastPart u)
  have i4 : Integrable (fun z => lastPart u * lastPart w * (lastPart z * lastPart z)) p.meas := (ml.integrable_mul ml).const_mul (lastPart u * lastPart w)
  rw [integral_add (by exact i1.add i2) (by exact i3.add i4), integral_add i1 i2, integral_add i3 i4]
  simp only [integral_const_mul]
  rw [e1, e2, e2, e4]; ring

end SGF.EndText
