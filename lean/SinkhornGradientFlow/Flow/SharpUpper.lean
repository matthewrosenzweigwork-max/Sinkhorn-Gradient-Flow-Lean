module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.HeatLaw
import SinkhornGradientFlow.Flow.LimitEnergy
import SinkhornGradientFlow.Flow.SmoothingScale
import SinkhornGradientFlow.Independent.SmoothingInverse

/-! # Theorem 2.13 (`s2:sharp`, l. 2147), the upper bound: l. 9471–9971 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ}

/-- removing the Gaussian convolution at the scale of the rate, l. 9945–9971 -/
theorem dist_le_sharpRate_of_heat (d : ℕ) {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ) (ε : Coeff) (q p : PTwo (E d)), 0 < m → m * ε.1 ≤ 1 →
    dist (PTwo.heat ε.1 q) (PTwo.heat ε.1 p) ≤ A * (ε.1 * √m) → dist q p ≤ C * sharpRate m ε.1 := by
  obtain ⟨C0, hC0⟩ := smoothing_inverse d
  set C1 := max C0 1
  have h1 : 1 ≤ C1 := le_max_right _ _
  set B := 2 * √C1
  have hB : 0 < B := by positivity
  obtain ⟨C2, hC2, hs⟩ := smoothing_scale (Cd := C1) (B := B) (by positivity) hB (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine ⟨C1 * B + C1 * A * C2 ^ 2 * B, by positivity, fun m ε q p hm hme hd => ?_⟩
  have hε := ε.2
  have he : 0 < m * ε.1 := by positivity
  set l := 1 + Real.log (1 / (m * ε.1)) with hl
  have hl1 : 0 < l := by have := Real.log_nonneg (show 1 ≤ 1 / (m * ε.1) by rw [le_div_iff₀ he]; linarith); linarith
  set r := sharpRate m ε.1 with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos hε hl1)
  have e1 : √m * r = √(m * ε.1 / l) := by rw [hr, sharpRate, ← Real.sqrt_mul hm.le, mul_div_assoc]
  obtain ⟨_, s1, s2⟩ := hs (m * ε.1) (B * (√m * r)) he hme (by rw [e1])
  have e2 : C1 * (m * ε.1) / (B * (√m * r)) ^ 2 = C1 * ε.1 / (B * r) ^ 2 := by
    rw [show (B * (√m * r)) ^ 2 = √m ^ 2 * (B * r) ^ 2 by ring, Real.sq_sqrt hm.le, mul_left_comm, mul_div_mul_left _ _ hm.ne']
  rw [e2] at s1
  have h2 := hC0 q p _ _ (B * r) ⟨ε.1, hε.le⟩ (by positivity) hε (PTwo.meas_heat ε.1 q) (PTwo.meas_heat ε.1 p)
  have h3 : C0 * Real.exp (C0 * ε.1 / (B * r) ^ 2) ≤ C1 * Real.exp (C1 * ε.1 / (B * r) ^ 2) := by
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    gcongr
    exact le_max_left _ _
  have h4 := h2.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left C0 1) (by positivity)) (mul_le_mul h3 hd dist_nonneg (by positivity)))
  set X := Real.exp (C1 * ε.1 / (B * r) ^ 2)
  -- `ε √m X ≤ C₂² B r`
  have h5 : ε.1 * √m * X ≤ C2 ^ 2 * B * r := by
    have h6 : m * ε.1 * X ≤ C2 ^ 2 * (B * (√m * r)) := by
      calc _ ≤ C2 * (m * ε.1) ^ (3 / 4 : ℝ) := s1
        _ ≤ C2 * (C2 * (B * (√m * r))) := mul_le_mul_of_nonneg_left s2 hC2.le
        _ = _ := by ring
    have h7 : √m * (ε.1 * √m * X) ≤ √m * (C2 ^ 2 * B * r) := by
      calc _ = √m * √m * ε.1 * X := by ring
        _ = m * ε.1 * X := by rw [Real.mul_self_sqrt hm.le]
        _ ≤ _ := h6
        _ = _ := by ring
    exact le_of_mul_le_mul_left h7 (Real.sqrt_pos.2 hm)
  have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ C1 * A)
  calc dist q p ≤ C1 * (B * r) + C1 * X * (A * (ε.1 * √m)) := h4
    _ = C1 * (B * r) + C1 * A * (ε.1 * √m * X) := by ring
    _ ≤ _ := by linarith

/-- **the upper bound of Theorem 2.13** -/
theorem sharp_upper (d : ℕ) [NeZero d] {Λ : ℝ} (hΛ : 0 ≤ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ (m L : ℝ) (ε : Coeff), 0 < m → m ≤ L → L / m = Λ → m * ε.1 ≤ 1 →
    ∀ p ∈ targetClass (V := E d) 2 m L, ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume →
      limsup (fun t => dist (q t) p) atTop ≤ C * sharpRate m ε.1 := by
  obtain ⟨C, hC, h⟩ := dist_le_sharpRate_of_heat d (A := smoothConst Λ * √(d * Λ)) (mul_nonneg (smoothConst_nonneg hΛ) (Real.sqrt_nonneg _))
  refine ⟨C, hC, fun m L ε hm hmL hL hme p ⟨U, hU, h1, h2, hp⟩ q hq hac => ?_⟩
  have hU : ContDiff ℝ 2 U := hU
  have hsc : IsStronglyLogConcave m p := ⟨U, hU, h1, hp⟩
  refine hq.limsup_le_of_limits (hsc.hasGaussianMoment hm) (F := fun s => dist s p) (by fun_prop) fun τ s hτ hs => h m ε s p hm hme ?_
  have h3 := dist_heat_heat_le_of_energy hm hmL hU h1 h2 hp hme s (hq.sinkhornDiv_limit_le hm hmL hU h1 h2 hp hac hτ hs)
  rw [hL] at h3
  refine h3.trans ?_
  have h4 : √(fisherInfo U p) ≤ √(d * Λ) * √m := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((fisherInfo_le hm hmL hU h1 h2 hp).trans (le_of_eq ?_))
    rw [← hL]; field_simp
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 ε.2.le) (smoothConst_nonneg hΛ)
  exact h5.trans (le_of_eq (by ring))

end SGF
