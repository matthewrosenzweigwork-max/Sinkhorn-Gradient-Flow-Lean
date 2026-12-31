module
public import SinkhornGradientFlow.Flow.EntropyFlow
public import SinkhornGradientFlow.Flow.Energy
public import SinkhornGradientFlow.Cooling.Envelope

/-! # The squared distance through the speed and the mean divergence (l. 2351–2356 and 10661–10675) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the mean squared distance under the plan splits at the conditional mean -/
theorem integral_norm_sub_sq_optimalPlan (e : Coeff) (q ν : PTwo V) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(optimalPlan e q ν) =
      ∫ x, ‖x - condMean e q ν x‖ ^ 2 ∂q.meas + (∫ y, ‖y‖ ^ 2 ∂ν.meas - ∫ x, ‖condMean e q ν x‖ ^ 2 ∂q.meas) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair e q ν
  have hπ := isCoupling_optimalPlan e q ν
  have h1 := integral_sq_sub_of_isCoupling hπ
  have h2 : ∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan e q ν) = ∫ x, ⟪x, condMean e q ν x⟫ ∂q.meas := by
    rw [h.optimalPlan_eq]
    exact (h.integral_inner_label (MeasurePreserving.id q.meas) (MeasurePreserving.id ν.meas) (H := fun x => x) q.memLp_id).2
  have hN : MemLp (condMean e q ν) 2 q.meas := memLp_condMean e q ν
  have i1 : Integrable (fun x : V => ‖x‖ ^ 2) q.meas := q.integrable_sq
  have i2 : Integrable (fun x => ‖condMean e q ν x‖ ^ 2) q.meas := hN.integrable_norm_pow two_ne_zero
  have i3 : Integrable (fun x => ⟪x, condMean e q ν x⟫) q.meas := integrable_inner_of_memLp_two q.memLp_id hN
  have h3 : ∫ x, ‖x - condMean e q ν x‖ ^ 2 ∂q.meas =
      ∫ x, ‖x‖ ^ 2 ∂q.meas - 2 * ∫ x, ⟪x, condMean e q ν x⟫ ∂q.meas + ∫ x, ‖condMean e q ν x‖ ^ 2 ∂q.meas := by
    have i4 : Integrable (fun x => ‖x‖ ^ 2 - 2 * ⟪x, condMean e q ν x⟫) q.meas := i1.sub (i3.const_mul 2)
    simp only [norm_sub_sq_real]
    rw [integral_add i4 i2, integral_sub i1 (i3.const_mul 2), integral_const_mul]
  rw [integral_div, h2] at h1
  rw [h3]
  linarith

/-- **l. 2351–2356 and 10661–10675, (sh:average)**: the squared distance through the speed and the mean divergence, at one coefficient -/
theorem distance_split (e : Coeff) (q : PTwo V) {p : PTwo V} (hp : HasGaussianMoment p.meas) :
    dist q p ^ 2 ≤ 2 * ∫ x, ‖velocity e q p x‖ ^ 2 ∂q.meas + 2 * Module.finrank ℝ V * e.1 + e.1 * ∫ x, divergence (velocity e q p) x ∂q.meas := by
  have hN : MemLp (condMean e q p) 2 q.meas := memLp_condMean e q p
  have hS : MemLp (condMean e q q) 2 q.meas := memLp_condMean e q q
  have hV : MemLp (velocity e q p) 2 q.meas := hN.sub hS
  have h1 := half_dist_sq_le (isCoupling_optimalPlan e q p)
  rw [integral_div, integral_norm_sub_sq_optimalPlan] at h1
  have h2 := integral_norm_sub_sq_self_le e q
  rw [integral_norm_sub_sq_optimalPlan] at h2
  have h3 := (integral_divergence_velocity e q hp).2
  have i1 : Integrable (fun x => ‖velocity e q p x‖ ^ 2) q.meas := hV.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => ‖x - condMean e q q x‖ ^ 2) q.meas := (q.memLp_id.sub hS).integrable_norm_pow two_ne_zero
  have i3 : Integrable (fun x => ‖x - condMean e q p x‖ ^ 2) q.meas := (q.memLp_id.sub hN).integrable_norm_pow two_ne_zero
  have h4 : ∫ x, ‖x - condMean e q p x‖ ^ 2 ∂q.meas ≤
      2 * ∫ x, ‖velocity e q p x‖ ^ 2 ∂q.meas + 2 * ∫ x, ‖x - condMean e q q x‖ ^ 2 ∂q.meas := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
    have e1 : x - condMean e q p x = (x - condMean e q q x) - velocity e q p x := by rw [velocity]; abel
    have h5 : ‖x - condMean e q p x‖ ^ 2 ≤ (‖x - condMean e q q x‖ + ‖velocity e q p x‖) ^ 2 := by
      rw [e1]; gcongr; exact norm_sub_le _ _
    simp only
    nlinarith [sq_nonneg (‖x - condMean e q q x‖ - ‖velocity e q p x‖)]
  have h6 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂q.meas - ∫ x, ‖condMean e q q x‖ ^ 2 ∂q.meas := by
    rw [← (integral_divergence_condMean (q := q) (ν := q) e (Or.inr rfl)).2]
    obtain ⟨f, h⟩ := exists_isDualPair_self e q
    exact mul_nonneg e.2.le (integral_nonneg fun x => h.divergence_condMean_nonneg (Or.inr rfl) x)
  linarith

end SGF.CoolText
