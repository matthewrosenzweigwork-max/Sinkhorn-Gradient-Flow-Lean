module
public import SinkhornGradientFlow.Scaling.Solution

/-! # Bounds for solutions, uniform in `θ`

`v(x) + θ v(αx) = O(|x|^{-1/2})` and `|v| ≤ B`, l. 7499–7525, for solutions of `v + θ log P e^v = f` with constants independent of `θ ∈ [0,1]`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {α s θ : ℝ} {f v : V → ℝ}

/-- iteration of `v(x) + θ v(αx) = O((A + |x|)^{-1/2})` until `αⁿ x` enters a ball -/
theorem bounded_of_recursion (hα : 0 < α) (hα1 : α < 1) {A C D : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : ∀ x, |v x + θ * v (α • x)| ≤ C * barrier A x) (h0 : ∀ x, ‖x‖ ≤ A → |v x| ≤ D) (x : V) :
    |v x| ≤ D + C / (√(2 / (1 + α)) - 1) * barrier A (0 : V) := by
  have hc : 0 < √(2 / (1 + α)) - 1 := by
    rw [sub_pos, Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by linarith)]; linarith
  set c := √(2 / (1 + α)) - 1
  set E := C / c with hE
  have hE0 : 0 ≤ E := by positivity
  have key : ∀ n : ℕ, ∀ x : V, α ^ n * ‖x‖ ≤ A → |v x| ≤ D + E * barrier A (0 : V) - E * barrier A x := fun n => by
    induction n with
    | zero =>
      intro x hx
      have := mul_le_mul_of_nonneg_left (barrier_le_zero hA x) hE0
      linarith [h0 x (by simpa using hx)]
    | succ n ih =>
      intro x hx
      by_cases hxA : ‖x‖ ≤ A
      · have := mul_le_mul_of_nonneg_left (barrier_le_zero hA x) hE0
        linarith [h0 x hxA]
      · have h1 := ih (α • x) (by rwa [norm_smul, Real.norm_of_nonneg hα.le, ← mul_assoc, ← pow_succ])
        have h2 := barrier_gain hα hα1 hA (not_le.1 hxA).le
        have h3 : |v x| ≤ |v (α • x)| + C * barrier A x := by
          have h4 := abs_sub_abs_le_abs_sub (v x) (-(θ * v (α • x)))
          rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg hθ.1] at h4
          linarith [h x, mul_le_of_le_one_left (abs_nonneg (v (α • x))) hθ.2]
        have h5 : C = E * c := by rw [hE, div_mul_cancel₀ _ hc.ne']
        have h6 : E * ((1 + c) * barrier A x) ≤ E * barrier A (α • x) := mul_le_mul_of_nonneg_left (by simpa [c] using h2) hE0
        rw [h5] at h3
        nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, α ^ n * ‖x‖ ≤ A := by
    have h1 : Tendsto (fun n : ℕ => α ^ n * ‖x‖) atTop (𝓝 (0 * ‖x‖)) := (tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα1).mul_const _
    rw [zero_mul] at h1
    exact (h1.eventually (Iic_mem_nhds hA)).exists
  linarith [key n x hn, mul_nonneg hE0 (barrier_pos hA x).le]

/-- **the uniform bounds**, l. 7430–7525 -/
theorem exists_uniform_bounds (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ A > 0, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v, IsSolution α s θ f v → (∀ x, ‖fderiv ℝ v x‖ ≤ C * barrier A x) ∧
      (∀ x, |v x + θ * v (α • x)| ≤ C * barrier A x) ∧ ∀ x, |v x| ≤ C := by
  obtain ⟨A, hA, C, hC, h1⟩ := exists_barrier_bound (V := V) hα hα1 hs hf hfc
  obtain ⟨F, hF⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have ha : 0 < 1 - α := by linarith
  set K := F / (1 - α)
  have hK0 : 0 ≤ K := by positivity
  -- the function `f` below the barrier
  obtain ⟨F₀, hF₀⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hF₀0 : 0 ≤ F₀ := (norm_nonneg _).trans (hF₀ 0)
  obtain ⟨R, hR⟩ := hfc.isBounded.exists_norm_le
  have hbR : 0 < (√(A + |R|))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  set C₀ := F₀ / (√(A + |R|))⁻¹ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hfB : ∀ x, |f x| ≤ C₀ * barrier A x := fun x => by
    have hB := barrier_pos hA x
    by_cases hx : x ∈ tsupport f
    · have h1 : (√(A + |R|))⁻¹ ≤ barrier A x :=
        inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by linarith [(hR x hx).trans (le_abs_self R)]))
      calc _ ≤ F₀ := hF₀ x
        _ = C₀ * (√(A + |R|))⁻¹ := by rw [hC₀, div_mul_cancel₀ _ hbR.ne']
        _ ≤ _ := by gcongr
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; positivity
  set S := √s * (1 + √s / A) * ∫ z : V, (1 + ‖z‖) ^ 2 * Real.exp (K * √s * ‖z‖) ∂stdGaussian V
  have hS : 0 ≤ S := mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)
  set C₁ := C₀ + C * (√α)⁻¹ * S
  have hC₁ : 0 ≤ C₁ := by positivity
  set b₀ := barrier A (0 : V)
  have hb₀ : 0 < b₀ := barrier_pos hA _
  set D := C₁ * b₀ + K * A
  have hD : 0 ≤ D := by positivity
  set B := D + C₁ / (√(2 / (1 + α)) - 1) * b₀
  refine ⟨A, hA, max C (max C₁ B), le_max_of_le_left hC, fun θ hθ v h => ?_⟩
  obtain ⟨M, hM⟩ := h.2.1
  have hK := h.norm_fderiv_le_div hθ hα hα1 hs hf hfc hF
  have hv1 : ContDiff ℝ 1 v := (h.contDiff hs hf).of_le (by simp)
  have h2 : ∀ x, |v x + θ * v (α • x)| ≤ C₁ * barrier A x := fun x => by
    have h3 := abs_log_avg_sub_le_barrier (s := s) hα hα1.le hv1 hK hM hA hC le_rfl (fun y => by simpa using h1 θ hθ v h y) x
    have e : v x + θ * v (α • x) = f x - θ * (Real.log (avg α s (fun y => Real.exp (v y)) x) - v (α • x)) := by linarith [h.2.2 x]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hθ.1]
    have h4 := (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans h3
    calc _ ≤ C₀ * barrier A x + (C * ((√α)⁻¹ * barrier A x) + 0) * S := add_le_add (hfB x) h4
      _ = _ := by simp only [C₁]; ring
  have h5 : |v 0| ≤ C₁ * b₀ := by
    have h6 := h2 0
    rw [smul_zero] at h6
    have e : v 0 + θ * v 0 = (1 + θ) * v 0 := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith [hθ.1])] at h6
    nlinarith [abs_nonneg (v 0), hθ.1]
  have h6 : ∀ x, ‖x‖ ≤ A → |v x| ≤ D := fun x hx => by
    have h7 := lipschitz_of_fderiv hv1 hK x 0
    rw [sub_zero] at h7
    have h8 := abs_sub_abs_le_abs_sub (v x) (v 0)
    have h9 : K * ‖x‖ ≤ K * A := by gcongr
    simp only [D]; linarith
  have h7 := bounded_of_recursion hα hα1 hA hC₁ hD hθ h2 h6
  exact ⟨fun x => (h1 θ hθ v h x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (barrier_pos hA x).le),
    fun x => (h2 x).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (barrier_pos hA x).le),
    fun x => (h7 x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end SGF.Scaling
