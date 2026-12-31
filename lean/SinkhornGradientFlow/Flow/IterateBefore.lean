module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.TimeIntegral
import SinkhornGradientFlow.Flow.LipschitzNorm

/-! # The iteration follows the flow up to a fixed time

Manuscript, l. 18594–18609 and 18619: local tracking up to the time `T₂ + 1`, the continuity of the flow at `T₂`, and Chebyshev's
inequality for a Lipschitz function. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the `L²` size of a Lipschitz function under two laws -/
theorem sqrt_integral_lipschitz_sq_le {φ : V → ℝ} (hφ : LipschitzWith 1 φ) (q q' : PTwo V) :
    √(∫ x, φ x ^ 2 ∂q.meas) ≤ √(∫ x, φ x ^ 2 ∂q'.meas) + dist q q' := by
  have h := sqrt_integral_norm_sq_le hφ q q'
  simp only [Real.norm_eq_abs, sq_abs, NNReal.coe_one, one_mul] at h
  exact h

/-- Chebyshev's inequality for a Lipschitz function -/
theorem measureReal_lipschitz_gt_le {φ : V → ℝ} (hφ : LipschitzWith 1 φ) (q : PTwo V) {r s : ℝ} (hr : 0 < r)
    (h : √(∫ x, φ x ^ 2 ∂q.meas) ≤ s) : q.meas.real {x | r < φ x} ≤ (s / r) ^ 2 := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := q.meas) (f := fun x => φ x ^ 2) (ae_of_all _ fun x => sq_nonneg _)
    (memLp_of_lipschitz hφ q).integrable_sq (r ^ 2)
  have h2 : ∫ x, φ x ^ 2 ∂q.meas ≤ s ^ 2 := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).1 h
  have h3 : q.meas.real {x | r < φ x} ≤ q.meas.real {x | r ^ 2 ≤ φ x ^ 2} :=
    measureReal_mono (fun x (hx : r < φ x) => pow_le_pow_left₀ hr.le hx.le 2) (measure_ne_top _ _)
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith

namespace EndText

/-- **l. 18594–18609 and 18619**: the iteration follows the flow up to `T₂`, uniformly over the steps; if `φ` is
nonnegative and 1-Lipschitz with `‖φ(X(u))‖₂ ≤ r/20` for `u ≤ T₂`, then `φ ≤ r` outside a set of mass `1/100` -/
theorem iterate_before {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p)
    {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q) (T₂ : ℝ) (hT : 0 ≤ T₂) {η r : ℝ} (hη : 0 < η) (hηr : η ≤ r / 20) :
    ∃ δ₀ > 0, ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ q₀ p' : PTwo V, dist q₀ (q 0) + dist p' p < δ₀ →
      ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
        (time h k ≤ T₂ + 1 → dist (iterate ε p' h q₀ k) (q (time h k)) ≤ η) ∧
        (T₂ ≤ time h k → time h k ≤ T₂ + h₀ →
          dist (iterate ε p' h q₀ k) (q T₂) ≤ 2 * η) ∧
        ∀ φ : V → ℝ, LipschitzWith 1 φ → (∀ x, 0 ≤ φ x) → (∀ u ∈ Icc 0 T₂, √(∫ x, φ x ^ 2 ∂(q u).meas) ≤ r / 20) →
          time h k < T₂ → (iterate ε p' h q₀ k).meas.real {x | r < φ x} ≤ 1 / 100 := by
  obtain ⟨C, hC, H⟩ := hq.exists_local_tracking hm hp (T₂ + 1)
  have hc := hq.continuousOn T₂ hT
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousWithinAt_iff.1 hc η hη
  set κ := η ^ 2 / (4 * (C + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hCκ : C * (3 * κ) ≤ η ^ 2 := by
    rw [hκ, show C * (3 * (η ^ 2 / (4 * (C + 1)))) = (3 * C) / (4 * (C + 1)) * η ^ 2 by ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨min 1 κ, lt_min one_pos hκ0, min (min 1 κ) (δ₁ / 2), lt_min (lt_min one_pos hκ0) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), fun q₀ p' hd h hh k => ?_⟩
  have d1 := dist_nonneg (x := q₀) (y := q 0)
  have d2 := dist_nonneg (x := p') (y := p)
  have b1 := min_le_left 1 κ
  have b2 := min_le_right 1 κ
  have key : time h k ≤ T₂ + 1 → dist (iterate ε p' h q₀ k) (q (time h k)) ≤ η := fun hk => by
    have h1 := H q₀ p' (by linarith) (by linarith) (min 1 κ) (lt_min one_pos hκ0) b1 h
      (fun j => ⟨(hh j).1.le, (hh j).2.trans (min_le_left _ _)⟩) k hk
    refine (pow_le_pow_iff_left₀ dist_nonneg hη.le two_ne_zero).1 (h1.trans (le_trans ?_ hCκ))
    refine mul_le_mul_of_nonneg_left ?_ hC
    nlinarith
  refine ⟨key, fun h1 h2 => ?_, fun φ hφ _ hu hk => ?_⟩
  · have h3 : min (min 1 κ) (δ₁ / 2) ≤ 1 := (min_le_left _ _).trans b1
    have h4 : min (min 1 κ) (δ₁ / 2) ≤ δ₁ / 2 := min_le_right _ _
    have h5 := hcont (hT.trans h1) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    linarith [dist_triangle (iterate ε p' h q₀ k) (q (time h k)) (q T₂), key (by linarith)]
  · have h1 := key (by linarith)
    have h2 := sqrt_integral_lipschitz_sq_le hφ (iterate ε p' h q₀ k) (q (time h k))
    have h3 := hu (time h k) ⟨time_nonneg (fun j => (hh j).1.le) k, hk.le⟩
    have hr : 0 < r := by linarith
    refine (measureReal_lipschitz_gt_le hφ _ hr (s := r / 10) (by linarith)).trans_eq ?_
    rw [div_div, mul_comm, ← div_div, div_self hr.ne']; norm_num

end EndText
end SGF
