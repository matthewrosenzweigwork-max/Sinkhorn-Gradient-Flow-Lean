module
public import SinkhornGradientFlow.Flow.DelayFactors
public import SinkhornGradientFlow.Flow.ProductTarget
public import SinkhornGradientFlow.DefsB.Rest1

/-! # Statements of the introduction and Section 2

N033, l. 2043–2045 of the manuscript: the second case of Proposition 2.4 satisfies the hypotheses (s2:matched), with covariance the
identity. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- **l. 2043–2045**: the second case of Proposition 2.4 satisfies (s2:matched) if `1/2 ≤ m < 1 < L ≤ 2` and `ε ≤ 1`. The hypothesis on `U` is the first
conclusion of that proposition -/
theorem delay_matched {d : ℕ} (ε : Coeff) (hε : ε.1 ≤ 1) {m L : ℝ} (hm : 1 / 2 ≤ m) (hL : L ≤ 2) {U : ℕ → ℝ → ℝ}
    (hU : ∀ i, AnalyticOnNhd ℝ (U i) univ ∧ (∀ x, U i (-x) = U i x) ∧ (∀ x, m ≤ iteratedDeriv 2 (U i) x ∧ iteratedDeriv 2 (U i) x ≤ L) ∧
      ∫ x, Real.exp (-U i x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U i x) = 1) {p : PTwo (E d)} (hp : HasPotential p fun x => ∑ i : Fin d, U i (x i)) :
    IsMatchedTarget ε p (fun x => ∑ i : Fin d, U i (x i)) ∧ ∀ v w : E d, covarianceBilin p.meas v w = ⟪v, w⟫ := by
  have hc (i) : ContDiff ℝ 2 (U i) := contDiff_of_analytic (hU i).1
  choose s hs using fun i : ℕ => exists_law_of_pot (hU i).2.2.2.1 (hU i).2.2.2.2
  set S : Fin d → PTwo ℝ := fun i => s i
  have hpS : p = piLaw S := PTwo.ext_meas (hp.trans (hasPotential_piLaw (fun i => (hc i).continuous.measurable) fun i => hs i).symm)
  -- moments of the factors
  have mom (i : ℕ) (F : ℝ → ℝ) : ∫ x, F x ∂(s i).meas = ∫ x, F x * Real.exp (-U i x) := by
    have : (s i).meas = volume.tilted fun x => -U i x := hs i
    rw [this, integral_tilted, (hU i).2.2.2.1]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [div_one, smul_eq_mul]; ring)
  have m1 (i : ℕ) : ∫ x, x ∂(s i).meas = 0 := by
    rw [mom i fun x => x]
    have h := integral_neg_eq_self (fun x : ℝ => x * Real.exp (-U i x)) volume
    simp only [(hU i).2.1, neg_mul] at h
    rw [integral_neg] at h; linarith
  have v1 (i : ℕ) : Var[fun x : ℝ => x; (s i).meas] = 1 := by
    rw [variance_eq_sub (s i).memLp_id, m1, zero_pow two_ne_zero, sub_zero]
    change ∫ x, x ^ 2 ∂(s i).meas = 1
    rw [mom i fun x => x ^ 2]; exact (hU i).2.2.2.2
  have hin (v : E d) (x : Fin d → ℝ) : ⟪v, (WithLp.toLp 2 x : E d)⟫ = ∑ i, v i * x i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have memL (i : Fin d) (c : ℝ) : MemLp (fun x : ℝ => c * x) 2 (S i).meas := (S i).memLp_id.const_mul c
  have var (v : E d) : covarianceBilin p.meas v v = ‖v‖ ^ 2 := by
    rw [covarianceBilin_self p.memLp_id, hpS, piLaw_meas, variance_map (by fun_prop) measurable_toLp_pi.aemeasurable]
    have e : (fun x : E d => ⟪v, x⟫) ∘ (WithLp.toLp 2 : (Fin d → ℝ) → E d) = ∑ i, fun x : Fin d → ℝ => v i * x i := by
      funext x; rw [Function.comp_apply, hin, Finset.sum_apply]
    rw [e, variance_sum_pi (X := fun i x => v i * x) fun i => memL i _, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_const_mul, v1, mul_one]
  have cov (v w : E d) : covarianceBilin p.meas v w = ⟪v, w⟫ := by
    have h1 := var (v + w)
    have h2 := covarianceBilin_comm (μ := p.meas) v w
    simp only [map_add, _root_.add_apply, var, ← h2] at h1
    rw [norm_add_sq_real] at h1
    linarith
  have mean : ∫ x, x ∂p.meas = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    rw [inner_zero_right, ← integral_inner (p.memLp_id.integrable (by norm_num)), hpS, piLaw_meas,
      integral_map measurable_toLp_pi.aemeasurable (by fun_prop)]
    simp only [hin]
    have hi (i : Fin d) : Integrable (fun x : Fin d → ℝ => v i * x i) (Measure.pi fun i => (S i).meas) :=
      ((measurePreserving_eval (fun i => (S i).meas) i).integrable_comp_of_integrable ((S i).memLp_id.integrable (by norm_num))).const_mul _
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun i => (S i).meas) (f := fun x : ℝ => x) aestronglyMeasurable_id]
    exact mul_eq_zero_of_right _ (m1 i)
  have hess (x v : E d) := hessian_separable (d := d) (U := fun i => U i) (fun i => hc i) x v
  refine ⟨⟨?_, hp, fun x v => ?_, fun x v => ?_, mean, fun v => ?_, hε, fun v => ?_⟩, cov⟩
  · refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
    exact (hU i).1.comp ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).analyticOnNhd univ) (mapsTo_univ _ _)
  · rw [hess, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm.trans ((hU i).2.2.1 _).1) (sq_nonneg _)
  · rw [hess, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (((hU i).2.2.1 _).2.trans hL) (sq_nonneg _)
  · rw [var]; constructor <;> linarith [sq_nonneg ‖v‖]
  · rw [var]; exact mul_le_of_le_one_left (sq_nonneg _) hε

end SGF
