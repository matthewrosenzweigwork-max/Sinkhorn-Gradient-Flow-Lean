module
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.Iteration.LogDet
public import SinkhornGradientFlow.Strict.MomentCompact
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Strict.CenterOperator

/-! # The maps `T_j` and their compositions

Manuscript, Section 7.2, lines 8855–8860 and 8933–8952: `X_{j+1} = T_j(X_j)`, `T_j = Id + h V_j`, and the bounds of `DT_j`
on a ball of radius `δ/√h`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q γ : PTwo V} {h R : ℝ}

/-- `T = Id + h V_{q,p}` -/
@[expose] def stepMap (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) (x : V) : V := x + h • velocity ε q p x

/-- `X_j` as a function of the initial position -/
@[expose] def iterMap (ε : Coeff) (p : PTwo V) (h : ℝ) (γ : PTwo V) : ℕ → V → V
  | 0 => fun x => x
  | j + 1 => fun x => stepMap ε p h (iterate ε p (fun _ => h) γ j) (iterMap ε p h γ j x)

theorem measurable_stepMap (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) : Measurable (stepMap ε p h q) := by
  have := measurable_velocity ε q p
  unfold stepMap
  fun_prop

theorem measurePreserving_stepMap (ε : Coeff) (p : PTwo V) (h : ℝ) (q : PTwo V) :
    MeasurePreserving (stepMap ε p h q) q.meas (step ε p h q).meas :=
  ⟨measurable_stepMap ε p h q, (step_meas ε p h q).symm⟩

theorem measurePreserving_iterMap (ε : Coeff) (p : PTwo V) (h : ℝ) (γ : PTwo V) (j : ℕ) :
    MeasurePreserving (iterMap ε p h γ j) γ.meas (iterate ε p (fun _ => h) γ j).meas := by
  induction j with
  | zero => exact MeasurePreserving.id _
  | succ j ih => exact (measurePreserving_stepMap ε p h _).comp ih

theorem hasFDerivAt_stepMap (hp : HasGaussianMoment p.meas) (h : ℝ) (q : PTwo V) (x : V) :
    HasFDerivAt (stepMap ε p h q) (ContinuousLinearMap.id ℝ V + h • fderiv ℝ (velocity ε q p) x) x :=
  (hasFDerivAt_id x).add ((differentiable_velocity ε q hp x).hasFDerivAt.const_smul h)

theorem differentiable_iterMap (hp : HasGaussianMoment p.meas) (h : ℝ) (γ : PTwo V) (j : ℕ) :
    Differentiable ℝ (iterMap ε p h γ j) := by
  induction j with
  | zero => exact differentiable_id
  | succ j ih => exact fun x => (hasFDerivAt_stepMap hp h _ _).differentiableAt.comp x (ih x)

/-- the determinant of `D X_j` is the product along the orbit -/
theorem det_fderiv_iterMap (hp : HasGaussianMoment p.meas) (h : ℝ) (γ : PTwo V) (n : ℕ) (x : V) :
    (fderiv ℝ (iterMap ε p h γ n) x).det = ∏ j ∈ Finset.range n, (ContinuousLinearMap.id ℝ V +
      h • fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) (iterMap ε p h γ j x)).det := by
  induction n with
  | zero =>
    have : fderiv ℝ (iterMap ε p h γ 0) x = ContinuousLinearMap.id ℝ V := fderiv_id
    rw [this, Finset.prod_range_zero]
    exact LinearMap.det_id
  | succ n ih =>
    have h1 := (hasFDerivAt_stepMap (ε := ε) hp h (iterate ε p (fun _ => h) γ n) (iterMap ε p h γ n x)).comp x
      (differentiable_iterMap hp h γ n x).hasFDerivAt
    have h2 : fderiv ℝ (iterMap ε p h γ (n + 1)) x = _ := h1.fderiv
    rw [h2, Finset.prod_range_succ, ← ih, mul_comm]
    exact LinearMap.det_comp _ _

/-- **l. 8944–8951**: if `h ‖DV‖ ≤ 1/2` on the ball, then `(T(x)-T(y))·(x-y) ≥ ½|x-y|²` there and `det DT ≥ 2^{-d}` -/
theorem stepMap_monotone (hp : HasGaussianMoment p.meas) (h0 : 0 ≤ h) (q : PTwo V)
    (hb : ∀ x, ‖x‖ ≤ R → h * ‖fderiv ℝ (velocity ε q p) x‖ ≤ 1 / 2) :
    (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      1 / 2 * ‖x - y‖ ^ 2 ≤ ⟪stepMap ε p h q x - stepMap ε p h q y, x - y⟫) ∧
    InjOn (stepMap ε p h q) (Metric.closedBall 0 R) ∧
    ∀ x, ‖x‖ ≤ R → (1 / 2 : ℝ) ^ Module.finrank ℝ V ≤ (fderiv ℝ (stepMap ε p h q) x).det ∧
      h * divergence (velocity ε q p) x - h ^ 2 * hsSq (fderiv ℝ (velocity ε q p) x) ≤
        Real.log (fderiv ℝ (stepMap ε p h q) x).det ∧
      Real.log (fderiv ℝ (stepMap ε p h q) x).det ≤ h * divergence (velocity ε q p) x := by
  have h1 : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      1 / 2 * ‖x - y‖ ^ 2 ≤ ⟪stepMap ε p h q x - stepMap ε p h q y, x - y⟫ := fun x y hx hy => by
    have h2 := (convex_closedBall (0 : V) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => h • velocity ε q p x) (f' := fun x => h • fderiv ℝ (velocity ε q p) x) (C := 1 / 2)
      (fun x _ => ((differentiable_velocity ε q hp x).hasFDerivAt.const_smul h).hasFDerivWithinAt)
      (fun x hx => by rw [norm_smul, Real.norm_of_nonneg h0]; exact hb x (by simpa using hx))
      (x := y) (y := x) (by simpa using hy) (by simpa using hx)
    have e : stepMap ε p h q x - stepMap ε p h q y = (x - y) + (h • velocity ε q p x - h • velocity ε q p y) := by
      simp only [stepMap]; abel
    rw [e, inner_add_left, real_inner_self_eq_norm_sq]
    have h3 := (abs_le.1 (abs_real_inner_le_norm (h • velocity ε q p x - h • velocity ε q p y) (x - y))).1
    nlinarith [norm_nonneg (x - y)]
  refine ⟨h1, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have h2 := h1 x y (by simpa using hx) (by simpa using hy)
    rw [hxy, sub_self, inner_zero_left] at h2
    have : ‖x - y‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  · rw [(hasFDerivAt_stepMap hp h q x).fderiv]
    have h2 := trace_sub_hsSq_le_log_det (A := h • fderiv ℝ (velocity ε q p) x) (fun u v => by
      change ⟪h • _, v⟫ = ⟪u, h • _⟫
      rw [real_inner_smul_left, real_inner_smul_right]
      exact congrArg _ (inner_fderiv_velocity_comm ε q hp x u v))
      (by rw [norm_smul, Real.norm_of_nonneg h0]; exact hb x hx)
    have e : LinearMap.trace ℝ V (h • fderiv ℝ (velocity ε q p) x).toLinearMap = h * divergence (velocity ε q p) x :=
      map_smul (LinearMap.trace ℝ V) h (fderiv ℝ (velocity ε q p) x).toLinearMap
    rw [e, hsSq_smul] at h2
    exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩

end SGF
