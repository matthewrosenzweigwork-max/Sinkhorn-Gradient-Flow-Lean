module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.GaussianTarget.Reference
import SinkhornGradientFlow.Iteration.DefectForm
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Descent
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Flow.RowCov

/-! # Summation of the endpoint terms

Manuscript, Section 7.2, lines 9367–9404: the functional `𝓑(q) = ½ Σ a_i ∫ x_i² dq - A(q,p) - ½ A(q,q)`, its uniform bound on the
class (ng:mom), its change in one step, and (ng:sum). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U : E d → ℝ} {a : ℝ} {M : ℝ≥0} {e : OrthonormalBasis (Fin d) ℝ (E d)}
  {β ρ : Fin d → ℝ}

/-- `𝓑(q) = ½ Σ a_i ∫ x_i² dq - A(q,p) - ½ A(q,q)`, l. 9370 -/
@[expose] def endpoint (ε : Coeff) (p : PTwo (E d)) (e : OrthonormalBasis (Fin d) ℝ (E d)) (ρ : Fin d → ℝ) (q : PTwo (E d)) : ℝ :=
  1 / 2 * ∑ i, aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas - payoff ε q p - 1 / 2 * payoff ε q q

theorem aCoeff_bounds (h : IsMatchedTarget ε p U) (he : IsEigenbasis p e β) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (i : Fin d) :
    0 < aCoeff (ρ i) ∧ aCoeff (ρ i) ≤ 2 + 2 * ε.1 := by
  have hε := ε.2
  obtain ⟨h1, h2, h3⟩ := hρ i
  have hβ := (h.eigen_bounds he i).1
  have e1 : (ρ i)⁻¹ = ρ i + ε.1 / β i := by field_simp; linarith
  have e2 : ε.1 / β i ≤ 2 * ε.1 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨by rw [aCoeff]; positivity, ?_⟩
  rw [aCoeff, e1]
  linarith

theorem sum_inner_sq_eq (z : E d) : ∑ i, ⟪z, e i⟫ ^ 2 = ‖z‖ ^ 2 := by
  rw [← e.sum_sq_norm_inner_right z]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]

theorem sum_integral_inner_sq (q : PTwo (E d)) {F : E d → E d} (hF : MemLp F 2 q.meas) :
    ∑ i, ∫ x, ⟪F x, e i⟫ ^ 2 ∂q.meas = ∫ x, ‖F x‖ ^ 2 ∂q.meas := by
  rw [← integral_finsetSum _ fun i _ => (hF.inner_const (e i)).integrable_sq]
  exact integral_congr_ae (ae_of_all _ fun x => sum_inner_sq_eq (F x))

/-- the uniform bound of `𝓑`, l. 9374 -/
theorem exists_endpoint_bound (d : ℕ) (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ gaussianSet (E d) a M, ∀ p ∈ gaussianSet (E d) a M, ∀ U, IsMatchedTarget ε p U →
      ∀ (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ), IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      |endpoint ε p e ρ q| ≤ C := by
  have hε := ε.2
  obtain ⟨C₁, h1, H1⟩ := exists_second_moment_bound (E d) ha M
  obtain ⟨C₂, h2, H2⟩ := exists_payoff_bound (E d) ha M
  refine ⟨(1 + ε.1) * C₁ + 2 * C₂, by positivity, fun q hq p hp U h e β ρ he hρ => ?_⟩
  have k1 := abs_le.1 (H2 ε q hq p hp).1
  have k2 := abs_le.1 (H2 ε q hq q hq).1
  have k3 : ∑ i, aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas ≤ (2 + 2 * ε.1) * C₁ := by
    calc _ ≤ ∑ i, (2 + 2 * ε.1) * ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (aCoeff_bounds h he hρ i).2 (integral_nonneg fun _ => sq_nonneg _)
      _ = (2 + 2 * ε.1) * ∫ x, ‖x‖ ^ 2 ∂q.meas := by
          rw [← Finset.mul_sum]; congr 1; exact sum_integral_inner_sq q q.memLp_id
      _ ≤ (2 + 2 * ε.1) * C₁ := mul_le_mul_of_nonneg_left (H1 q hq) (by positivity)
  have k4 : 0 ≤ ∑ i, aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas :=
    Finset.sum_nonneg fun i _ => mul_nonneg (aCoeff_bounds h he hρ i).1.le (integral_nonneg fun _ => sq_nonneg _)
  rw [endpoint, abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- **one step**, l. 9376–9396: the second moments cancel -/
theorem endpoint_step_le [NeZero d] (h : IsMatchedTarget ε p U) (he : IsEigenbasis p e β)
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (hp : HasGaussianMoment p.meas) (q : PTwo (E d)) (t : ℝ) :
    endpoint ε p e ρ (step ε p t q) - endpoint ε p e ρ q ≤
      t * (ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas - defect ε q p e ρ (relativeScore e β U) +
        ε.1 * ∫ x, divergence (velocity ε q p) x ∂q.meas) + (1 + ε.1) * t ^ 2 * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas := by
  have hε := ε.2
  have hV := memLp_velocity ε q p
  have hVm := measurable_velocity ε q p
  -- the second moments after the step
  have h1 (i : Fin d) : ∫ x, ⟪x, e i⟫ ^ 2 ∂(step ε p t q).meas = ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas +
      2 * t * ∫ x, ⟪x, e i⟫ * ⟪velocity ε q p x, e i⟫ ∂q.meas + t ^ 2 * ∫ x, ⟪velocity ε q p x, e i⟫ ^ 2 ∂q.meas := by
    rw [step_meas, integral_map (by fun_prop) (by fun_prop)]
    have e1 (x : E d) : ⟪x + t • velocity ε q p x, e i⟫ ^ 2 =
        1 * ⟪x, e i⟫ ^ 2 + 2 * t * (⟪x, e i⟫ * ⟪velocity ε q p x, e i⟫) + t ^ 2 * ⟪velocity ε q p x, e i⟫ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left]; ring
    simp only [e1]
    have i1 : Integrable (fun x => ⟪x, e i⟫ * ⟪velocity ε q p x, e i⟫) q.meas :=
      (q.memLp_id.inner_const (e i)).integrable_mul (hV.inner_const (e i))
    rw [(integral_comb (q.memLp_id.inner_const (e i)).integrable_sq i1 (hV.inner_const (e i)).integrable_sq _ _ _).2, one_mul]
  have h2 : ∑ i, aCoeff (ρ i) * ∫ x, ⟪velocity ε q p x, e i⟫ ^ 2 ∂q.meas ≤
      (2 + 2 * ε.1) * ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas := by
    rw [← sum_integral_inner_sq (e := e) q hV, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (aCoeff_bounds h he hρ i).2 (integral_nonneg fun _ => sq_nonneg _)
  -- (static), summed
  have h3 : ∑ i, aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ * ⟪velocity ε q p x, e i⟫ ∂q.meas =
      ∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖x‖ ^ 2 ∂q.meas - defect ε q p e ρ (relativeScore e β U) +
        ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas := by
    have k := (defect_eigen h he hρ q).1
    rw [integral_norm_relativeScore_sq h, defect, ← sum_integral_inner_sq (e := e) p p.memLp_id,
      ← sum_integral_inner_sq (e := e) q q.memLp_id, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [k i]
    simp only [id]
    rw [h.integral_sq_eigen he i]
    ring
  -- the conditional variances
  have h4 : ∫ x, ⟪velocity ε q p x, condMean ε q p x⟫ ∂q.meas + ∫ x, ⟪velocity ε q p x, condMean ε q q x⟫ ∂q.meas =
      ∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖x‖ ^ 2 ∂q.meas - ε.1 * ∫ x, divergence (velocity ε q p) x ∂q.meas := by
    rw [(integral_divergence_velocity ε q hp).2, ← integral_add (integrable_inner_velocity ε q p p) (integrable_inner_velocity ε q p q)]
    have e1 (x : E d) : ⟪velocity ε q p x, condMean ε q p x⟫ + ⟪velocity ε q p x, condMean ε q q x⟫ =
        ‖condMean ε q p x‖ ^ 2 - ‖condMean ε q q x‖ ^ 2 := by
      have : velocity ε q p x = condMean ε q p x - condMean ε q q x := rfl
      rw [this, ← inner_add_right, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (condMean ε q p x)]
      ring
    simp only [e1]
    rw [integral_sub ((memLp_condMean ε q p).integrable_norm_pow two_ne_zero)
      ((memLp_condMean ε q q).integrable_norm_pow two_ne_zero)]
    ring
  have h5 := payoff_cross_step_ge ε p q t
  have h6 := payoff_self_step_ge ε p q t
  have h7 : ∑ i, aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ ^ 2 ∂(step ε p t q).meas = ∑ i, aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ ^ 2 ∂q.meas +
      2 * t * ∑ i, aCoeff (ρ i) * ∫ x, ⟪x, e i⟫ * ⟪velocity ε q p x, e i⟫ ∂q.meas +
        t ^ 2 * ∑ i, aCoeff (ρ i) * ∫ x, ⟪velocity ε q p x, e i⟫ ^ 2 ∂q.meas := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h1 i]; ring
  have h8 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  rw [endpoint, endpoint, h7, h3]
  linear_combination h5 + 1 / 2 * h6 + 1 / 2 * h8 - t * h4

/-- **(ng:sum)**, l. 9397, times `n h` -/
theorem defect_sum (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C : ℝ, 0 < C ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ n : ℕ,
      h * ∑ j ∈ Finset.range n, defect ε (iterate ε p (fun _ => h) γ j) p e ρ (relativeScore e β U) ≤
        n * h * (ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas) + C +
          ε.1 * (h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
            ∂(iterate ε p (fun _ => h) γ j).meas) +
          C * h ^ 2 * ∑ j ∈ Finset.range n, ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2
            ∂(iterate ε p (fun _ => h) γ j).meas := by
  have hε := ε.2
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨C, hC, HC⟩ := exists_endpoint_bound d ε ha M
  refine ⟨2 * C + (1 + ε.1), by positivity, fun γ p U e β ρ hγ hU he hρ h h0 h1 n => ?_⟩
  obtain ⟨hp, hQ, -⟩ := H p U hU
  have hQ := hQ γ hγ (fun _ => h) fun _ => ⟨h0, h1⟩
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  set Q := iterate ε p (fun _ => h) γ with hQd
  set J := ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas with hJ
  have key : ∀ n : ℕ, endpoint ε p e ρ (Q n) - endpoint ε p e ρ (Q 0) ≤
      n * h * (ε.1 ^ 2 / 4 * J) - h * ∑ j ∈ Finset.range n, defect ε (Q j) p e ρ (relativeScore e β U) +
        ε.1 * (h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (Q j) p) x ∂(Q j).meas) +
        (1 + ε.1) * h ^ 2 * ∑ j ∈ Finset.range n, ∫ x, ‖velocity ε (Q j) p x‖ ^ 2 ∂(Q j).meas := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := endpoint_step_le hU he hρ hG (Q n) h
      have : Q (n + 1) = step ε p h (Q n) := rfl
      rw [← this] at hs
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      linarith
  have k1 := abs_le.1 (HC _ (hQ n) p hp U hU e β ρ he hρ)
  have k2 := abs_le.1 (HC _ (hQ 0) p hp U hU e β ρ he hρ)
  have k3 : 0 ≤ h ^ 2 * ∑ j ∈ Finset.range n, ∫ x, ‖velocity ε (Q j) p x‖ ^ 2 ∂(Q j).meas :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _)
  have k4 := key n
  have k5 := mul_nonneg hC.le k3
  linarith [k1.1, k2.2]

end SGF
