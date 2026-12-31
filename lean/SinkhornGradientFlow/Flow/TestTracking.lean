module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.Oscillation

/-! # The iteration and the flow under a Lipschitz test

Manuscript, l. 8753–8759: `l` steps of size `u/l` against the flow at time `u`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : ℕ}

theorem abs_gap_le_mul_dist {φ : V → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (q p : PTwo V) : |gap φ q p| ≤ K * dist q p := by
  rcases eq_or_ne K 0 with rfl | hK
  · have h1 : ∀ x, φ x = φ 0 := fun x => by
      have := hφ.dist_le_mul x 0
      rw [NNReal.coe_zero, zero_mul] at this
      exact dist_le_zero.1 this
    have h2 : gap φ q p = 0 := by
      rw [gap, integral_congr_ae (ae_of_all _ h1), integral_congr_ae (μ := p.meas) (ae_of_all _ h1)]; simp
    simp [h2]
  · have hK0 : 0 < (K : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    have h1 : LipschitzWith 1 fun x => (K : ℝ)⁻¹ * φ x := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK0), NNReal.coe_one, one_mul, inv_mul_le_iff₀ hK0]
      exact hφ.dist_le_mul x y
    have h2 := abs_integral_sub_le_dist h1 q p
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK0), inv_mul_le_iff₀ hK0] at h2
    exact h2

/-- **l. 8753–8759**: comparison of `l` steps of size `u/l` with the flow at time `u` for a function with Lipschitz constant `K = 1/r`; `C`
depends on `u` and the flow only -/
theorem test_tracking {ε : Coeff} {m : ℝ} (hm : 0 < m) {p : PTwo V} (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q₀ p' : PTwo V, dist q₀ (q 0) ≤ 1 → dist p' p ≤ 1 → ∀ l : ℕ, u ≤ l →
      ∀ (K : ℝ≥0) (φ : V → ℝ), LipschitzWith K φ → (∃ B, ∀ x, |φ x| ≤ B) →
        |gap φ (iterate ε p' (fun _ => u / l) q₀ l) (q u)| ≤ C * K * √(dist q₀ (q 0) ^ 2 + u / l + dist p' p) := by
  obtain ⟨C, hC, H⟩ := hq.exists_local_tracking hm hp u
  refine ⟨√C, Real.sqrt_nonneg _, fun q₀ p' h1 h2 l hl K φ hφ _ => ?_⟩
  have hl0 : (0 : ℝ) < l := hu.trans_le hl
  have ht : time (fun _ : ℕ => u / l) l = u := by
    rw [time, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hl0.ne']
  have h3 := H q₀ p' h1 h2 (u / l) (by positivity) ((div_le_one hl0).2 hl) (fun _ => u / l) (fun _ => ⟨by positivity, le_rfl⟩) l ht.le
  rw [ht, add_right_comm] at h3
  have h4 := Real.le_sqrt_of_sq_le h3
  rw [Real.sqrt_mul hC] at h4
  refine (abs_gap_le_mul_dist hφ _ _).trans ((mul_le_mul_of_nonneg_left h4 K.coe_nonneg).trans_eq ?_)
  rw [mul_left_comm, mul_assoc]

end SGF.StartText
