module
public import SinkhornGradientFlow.GaussianTarget.PlanMoments
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import SinkhornGradientFlow.Flow.Duhamel
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import SinkhornGradientFlow.Flow.MeanDivergence

/-! # Mean squares under entropic optimal plans

`E|X - Y|²` through the second moments and the conditional means, and the sign in (sh:sign) of the manuscript (l. 9489–9507): at a stationary
measure `s` with `Var p ≤ Var s`, `E|X - Y|² ≤ E|X - X'|²` for the cross plan `(X, Y)` and the self plan `(X, X')`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p s : PTwo V} {m : ℝ}

theorem norm_sq_eq_sum_inner (v : V) : ‖v‖ ^ 2 = ∑ i, ⟪v, stdOrthonormalBasis ℝ V i⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner v v]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm v, sq]

theorem integral_norm_sq_eq_sum_onb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → V} (hF : MemLp F 2 P) :
    ∫ w, ‖F w‖ ^ 2 ∂P = ∑ i, ∫ w, ⟪F w, stdOrthonormalBasis ℝ V i⟫ ^ 2 ∂P := by
  simp only [norm_sq_eq_sum_inner]
  exact integral_finsetSum _ fun i _ => (hF.inner_const _).integrable_sq

theorem integrable_inner_plan {π : Measure (V × V)} (h : IsCoupling π q.meas p.meas) : Integrable (fun z : V × V => ⟪z.1, z.2⟫) π :=
  (((q.memLp_id.comp_measurePreserving h.measurePreserving_fst).norm).integrable_mul
    ((p.memLp_id.comp_measurePreserving h.measurePreserving_snd).norm)).mono' (by fun_prop) (ae_of_all _ fun z => norm_inner_le_norm z.1 z.2)

theorem integral_norm_sub_sq_plan {π : Measure (V × V)} (h : IsCoupling π q.meas p.meas) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = ∫ x, ‖x‖ ^ 2 ∂q.meas + ∫ y, ‖y‖ ^ 2 ∂p.meas - 2 * ∫ z, ⟪z.1, z.2⟫ ∂π := by
  have i1 : Integrable (fun z : V × V => ‖z.1‖ ^ 2) π := (q.memLp_id.comp_measurePreserving h.measurePreserving_fst).integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun z : V × V => ‖z.2‖ ^ 2) π := (p.memLp_id.comp_measurePreserving h.measurePreserving_snd).integrable_norm_pow two_ne_zero
  have i3 := (integrable_inner_plan h).const_mul 2
  have e1 : ∫ z : V × V, ‖z.1‖ ^ 2 ∂π = ∫ x, ‖x‖ ^ 2 ∂q.meas := h.integral_comp_fst (f := fun x => ‖x‖ ^ 2) (by fun_prop)
  have e2 : ∫ z : V × V, ‖z.2‖ ^ 2 ∂π = ∫ y, ‖y‖ ^ 2 ∂p.meas := h.integral_comp_snd (f := fun x => ‖x‖ ^ 2) (by fun_prop)
  have e3 (z : V × V) : ‖z.1 - z.2‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - 2 * ⟪z.1, z.2⟫ := by rw [norm_sub_sq_real]; ring
  have i4 : Integrable (fun z : V × V => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) π := i1.add i2
  simp only [e3]
  rw [integral_sub i4 i3, integral_add i1 i2, integral_const_mul, e1, e2]

/-- `E⟨X, Y⟩ = ∫ ⟨x, B_{q,p}(x)⟩ dq(x)` -/
theorem integral_inner_optimalPlan (ε : Coeff) (q p : PTwo V) :
    ∫ z, ⟪z.1, z.2⟫ ∂optimalPlan ε q p = ∫ x, ⟪x, condMean ε q p x⟫ ∂q.meas := by
  have hc := isCoupling_optimalPlan ε q p
  have h1 (x y : V) : ⟪x, y⟫ = ∑ i, ⟪x, stdOrthonormalBasis ℝ V i⟫ * ⟪y, stdOrthonormalBasis ℝ V i⟫ := by
    rw [← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y]
  calc _ = ∫ z, ∑ i, ⟪z.1, stdOrthonormalBasis ℝ V i⟫ * ⟪z.2, stdOrthonormalBasis ℝ V i⟫ ∂optimalPlan ε q p :=
        integral_congr_ae (ae_of_all _ fun z => h1 _ _)
    _ = ∫ x, ∑ i, ⟪x, stdOrthonormalBasis ℝ V i⟫ * ⟪condMean ε q p x, stdOrthonormalBasis ℝ V i⟫ ∂q.meas := by
        have j1 (i) : Integrable (fun z : V × V => ⟪z.1, stdOrthonormalBasis ℝ V i⟫ * ⟪z.2, stdOrthonormalBasis ℝ V i⟫) (optimalPlan ε q p) :=
          (memLp_plan_fst hc _).integrable_mul (memLp_plan_snd hc _)
        have j2 (i) : Integrable (fun x : V => ⟪x, stdOrthonormalBasis ℝ V i⟫ * ⟪condMean ε q p x, stdOrthonormalBasis ℝ V i⟫) q.meas :=
          (q.memLp_id.inner_const _).integrable_mul (memLp_inner_condMean ε q p _)
        rw [integral_finsetSum _ fun i _ => j1 i, integral_finsetSum _ fun i _ => j2 i]
        exact Finset.sum_congr rfl fun i _ => integral_mul_snd_optimalPlan ε q p (q.memLp_id.inner_const _) _
    _ = _ := integral_congr_ae (ae_of_all _ fun x => (h1 _ _).symm)

/-- **(sh:sign)**, l. 9489–9507 -/
theorem IsStationary.integral_norm_sub_sq (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hs : IsStationary ε s p) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε s p - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂optimalPlan ε s s = totalVar p - totalVar s := by
  have h1 : ∫ x, ⟪x, condMean ε s p x⟫ ∂s.meas = ∫ x, ⟪x, condMean ε s s x⟫ ∂s.meas := by
    refine integral_congr_ae ?_
    filter_upwards [(isStationary_iff ε (hp.hasGaussianMoment hm)).1 hs] with x hx
    rw [sub_eq_zero.1 hx]
  rw [integral_norm_sub_sq_plan (isCoupling_optimalPlan ε s p), integral_norm_sub_sq_plan (isCoupling_optimalPlan ε s s),
    integral_inner_optimalPlan, integral_inner_optimalPlan, h1, totalVar_eq, totalVar_eq, hs.integral_id_eq hm hp]
  ring

end SGF
