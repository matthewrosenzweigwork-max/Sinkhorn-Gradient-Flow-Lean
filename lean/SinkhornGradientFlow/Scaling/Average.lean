module
public import SinkhornGradientFlow.Scaling.Smoothing
import SinkhornGradientFlow.Strict.TargetBounds

/-! # The Gaussian average of `e^v` for a Lipschitz function `v`

Support for Lemma 5.11 (manuscript, l. 7461–7535): the barrier `(A + |x|)^{-1/2}`, the transition `Q`, and `log P e^v (x) = v(αx) + O(...)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### moments of the Gaussian -/

theorem integrable_poly_exp (n : ℕ) (c : ℝ) : Integrable (fun z : V => (1 + ‖z‖) ^ n * Real.exp (c * ‖z‖)) (stdGaussian V) := by
  have h0 : Integrable (fun z : V => Real.exp (1 / 4 * ‖z‖ ^ 2)) (stdGaussian V) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun z => (Real.exp_pos _).le)).1 lintegral_exp_sq_stdGaussian_lt_top.ne
  refine (h0.const_mul (n ! * Real.exp (1 + (c + 1) ^ 2))).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  have h1 : (1 + ‖z‖) ^ n ≤ n ! * Real.exp (1 + ‖z‖) := by
    have := Real.pow_div_factorial_le_exp (1 + ‖z‖) (by positivity) n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + ‖z‖) ^ n * Real.exp (c * ‖z‖) ≤ n ! * Real.exp (1 + ‖z‖) * Real.exp (c * ‖z‖) := by gcongr
    _ = n ! * Real.exp (1 + ‖z‖ + c * ‖z‖) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ n ! * Real.exp (1 + (c + 1) ^ 2 + 1 / 4 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖z‖ / 2 - (c + 1))])) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem integral_exp_norm_pos (c : ℝ) : 0 < ∫ z : V, Real.exp (c * ‖z‖) ∂stdGaussian V :=
  integral_exp_pos (by simpa using integrable_poly_exp (V := V) 0 c)

/-! ### the barrier -/

/-- `(A + |x|)^{-1/2}` -/
def barrier (A : ℝ) (x : V) : ℝ := (√(A + ‖x‖))⁻¹

theorem barrier_pos {A : ℝ} (hA : 0 < A) (x : V) : 0 < barrier A x := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem continuous_barrier {A : ℝ} (hA : 0 < A) : Continuous (barrier A : V → ℝ) :=
  Continuous.inv₀ (by fun_prop) fun x => (Real.sqrt_pos.2 (by positivity)).ne'

theorem barrier_anti {A : ℝ} (hA : 0 < A) {x y : V} (h : ‖x‖ ≤ ‖y‖) : barrier A y ≤ barrier A x :=
  inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by linarith))

theorem barrier_le_zero {A : ℝ} (hA : 0 < A) (x : V) : barrier A x ≤ barrier A (0 : V) := barrier_anti hA (by simp)

theorem barrier_shift {α A : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hA : 0 < A) (x z : V) :
    barrier A (α • x + z) ≤ (√α)⁻¹ * (1 + ‖z‖ / A) * barrier A x := by
  have h0 : 0 < A + ‖x‖ := by positivity
  have h1 : 0 < A + ‖α • x + z‖ := by positivity
  have h2 : α * ‖x‖ ≤ ‖α • x + z‖ + ‖z‖ := by
    have := norm_sub_le (α • x + z) z
    rwa [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hα.le] at this
  have h3 : α * (A + ‖x‖) ≤ (1 + ‖z‖ / A) ^ 2 * (A + ‖α • x + z‖) := by
    have h4 : 0 ≤ ‖z‖ / A := by positivity
    have h5 : ‖z‖ / A * A = ‖z‖ := div_mul_cancel₀ _ hA.ne'
    have h6 : α * A ≤ A := by nlinarith
    have h7 := mul_nonneg h4 (norm_nonneg (α • x + z))
    have h8 := mul_nonneg (sq_nonneg (‖z‖ / A)) h1.le
    nlinarith
  have h4 : √α * √(A + ‖x‖) ≤ (1 + ‖z‖ / A) * √(A + ‖α • x + z‖) := by
    rw [← Real.sqrt_mul hα.le]
    refine (Real.sqrt_le_sqrt h3).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have p1 := Real.sqrt_pos.2 h0
  have p2 := Real.sqrt_pos.2 h1
  have p3 := Real.sqrt_pos.2 hα
  rw [barrier, barrier, inv_mul_eq_div, ← div_eq_mul_inv, div_div, inv_le_iff_one_le_mul₀ p2, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact h4

theorem barrier_gain {α A : ℝ} (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) {x : V} (hx : A ≤ ‖x‖) :
    √(2 / (1 + α)) * barrier A x ≤ barrier A (α • x) := by
  have h0 : 0 < A + ‖x‖ := by positivity
  have h1 : 0 < A + ‖α • x‖ := by positivity
  have p1 := Real.sqrt_pos.2 h0
  have p2 := Real.sqrt_pos.2 h1
  rw [barrier, barrier, ← div_eq_mul_inv, div_le_iff₀ p1, inv_mul_eq_div, le_div_iff₀ p2, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_smul, Real.norm_of_nonneg hα.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem tendsto_barrier (A : ℝ) : Tendsto (barrier A : V → ℝ) (Bornology.cobounded V) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_norm_cobounded_atTop))

/-! ### averages of `e^v` -/

section
variable {α s : ℝ} {v w : V → ℝ}

theorem avg_eq (α s : ℝ) (h : V → ℝ) (x : V) : avg α s h x = ∫ z, h (α • x + √s • z) ∂stdGaussian V := rfl

theorem integrable_comp_of_bdd {h : V → ℝ} (hc : Continuous h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (y : V) (r : ℝ) :
    Integrable (fun z => h (y + r • z)) (stdGaussian V) :=
  (integrable_const M).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => hM _)

theorem exp_bdd {M : ℝ} (hM : ∀ x, |v x| ≤ M) (x : V) : |Real.exp (v x)| ≤ Real.exp M := by
  rw [Real.abs_exp]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hM x))

theorem avg_exp_mem (hc : Continuous v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) (x : V) :
    Real.exp (-M) ≤ avg α s (fun y => Real.exp (v y)) x ∧ avg α s (fun y => Real.exp (v y)) x ≤ Real.exp M := by
  have hi := integrable_comp_of_bdd (Real.continuous_exp.comp hc) (exp_bdd hM) (α • x) √s
  constructor
  · rw [avg_eq]
    refine (integral_mono (integrable_const _) hi fun z => Real.exp_le_exp.2 (abs_le.1 (hM _)).1).trans' (le_of_eq ?_)
    simp
  · rw [avg_eq]
    refine (integral_mono hi (integrable_const _) fun z => Real.exp_le_exp.2 (abs_le.1 (hM _)).2).trans (le_of_eq ?_)
    simp

theorem avg_exp_pos (hc : Continuous v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) (x : V) : 0 < avg α s (fun y => Real.exp (v y)) x :=
  (Real.exp_pos _).trans_le (avg_exp_mem hc hM x).1

theorem abs_log_avg_le (hc : Continuous v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) (x : V) : |Real.log (avg α s (fun y => Real.exp (v y)) x)| ≤ M := by
  obtain ⟨h1, h2⟩ := avg_exp_mem (α := α) (s := s) hc hM x
  have hp := avg_exp_pos (α := α) (s := s) hc hM x
  exact abs_le.2 ⟨(Real.le_log_iff_exp_le hp).2 h1, (Real.log_le_iff_le_exp hp).2 h2⟩

/-- `v ↦ log P e^v` is nonexpansive for the sup norm -/
theorem abs_log_avg_sub_le (hv : Continuous v) (hw : Continuous w) {M N D : ℝ} (hM : ∀ x, |v x| ≤ M) (hN : ∀ x, |w x| ≤ N) (hD : ∀ x, |v x - w x| ≤ D) (x : V) :
    |Real.log (avg α s (fun y => Real.exp (v y)) x) - Real.log (avg α s (fun y => Real.exp (w y)) x)| ≤ D := by
  have key : ∀ {v w : V → ℝ} {M N : ℝ}, Continuous v → Continuous w → (∀ x, |v x| ≤ M) → (∀ x, |w x| ≤ N) → (∀ x, v x - w x ≤ D) →
      Real.log (avg α s (fun y => Real.exp (v y)) x) ≤ D + Real.log (avg α s (fun y => Real.exp (w y)) x) := fun {v w M N} hv hw hM hN hD => by
    have p1 := avg_exp_pos (α := α) (s := s) hv hM x
    have p2 := avg_exp_pos (α := α) (s := s) hw hN x
    rw [Real.log_le_iff_le_exp p1, Real.exp_add, Real.exp_log p2, avg_eq, avg_eq, ← integral_const_mul]
    refine integral_mono (integrable_comp_of_bdd (Real.continuous_exp.comp hv) (exp_bdd hM) _ _)
      ((integrable_comp_of_bdd (Real.continuous_exp.comp hw) (exp_bdd hN) _ _).const_mul _) fun z => ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hD (α • x + √s • z)])
  have h1 := key hv hw hM hN fun x => (le_abs_self _).trans (hD x)
  have h2 := key hw hv hN hM fun x => by linarith [neg_abs_le (v x - w x), hD x]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- the transition `Q`: averages of functions of linear growth, for a Lipschitz `v` -/
theorem avg_exp_mul_le (hv : Continuous v) {K : ℝ} (hK : ∀ x y, |v x - v y| ≤ K * ‖x - y‖) {M : ℝ} (hM : ∀ x, |v x| ≤ M)
    {g : V → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {a b : ℝ} (hb : 0 ≤ b) (x : V) (h : ∀ z, g (α • x + √s • z) ≤ a + b * ‖z‖) :
    avg α s (fun y => Real.exp (v y) * g y) x ≤
      (a + b * ((∫ z : V, (1 + ‖z‖) ^ 1 * Real.exp (K * √s * ‖z‖) ∂stdGaussian V) / ∫ z : V, Real.exp (-(K * √s) * ‖z‖) ∂stdGaussian V)) *
        avg α s (fun y => Real.exp (v y)) x := by
  have hs : 0 ≤ √s := Real.sqrt_nonneg s
  set m₁ := ∫ z : V, (1 + ‖z‖) ^ 1 * Real.exp (K * √s * ‖z‖) ∂stdGaussian V
  set m₀ := ∫ z : V, Real.exp (-(K * √s) * ‖z‖) ∂stdGaussian V
  have hm0 : 0 < m₀ := integral_exp_norm_pos _
  have hz : ∀ z : V, |v (α • x + √s • z) - v (α • x)| ≤ K * √s * ‖z‖ := fun z => by
    refine (hK _ _).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs, mul_assoc]
  have ie : Integrable (fun z => Real.exp (v (α • x + √s • z))) (stdGaussian V) :=
    integrable_comp_of_bdd (Real.continuous_exp.comp hv) (exp_bdd hM) (α • x) √s
  have i1 : Integrable (fun z : V => (1 + ‖z‖) ^ 1 * Real.exp (K * √s * ‖z‖)) (stdGaussian V) := integrable_poly_exp 1 _
  have i0 : Integrable (fun z : V => Real.exp (-(K * √s) * ‖z‖)) (stdGaussian V) := by simpa using integrable_poly_exp (V := V) 0 (-(K * √s))
  have lo : Real.exp (v (α • x)) * m₀ ≤ avg α s (fun y => Real.exp (v y)) x := by
    rw [avg_eq, ← integral_const_mul]
    refine integral_mono (i0.const_mul _) ie fun z => ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hz z)).1])
  have hN : ∀ z : V, Real.exp (v (α • x + √s • z)) * ‖z‖ ≤ Real.exp (v (α • x)) * ((1 + ‖z‖) ^ 1 * Real.exp (K * √s * ‖z‖)) := fun z => by
    have h1 : Real.exp (v (α • x + √s • z)) ≤ Real.exp (v (α • x)) * Real.exp (K * √s * ‖z‖) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hz z)).2])
    calc _ ≤ Real.exp (v (α • x)) * Real.exp (K * √s * ‖z‖) * (1 + ‖z‖) := mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have iN : Integrable (fun z => Real.exp (v (α • x + √s • z)) * ‖z‖) (stdGaussian V) :=
    (i1.const_mul _).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hN z)
  have h2 : ∫ z, Real.exp (v (α • x + √s • z)) * ‖z‖ ∂stdGaussian V ≤ m₁ / m₀ * avg α s (fun y => Real.exp (v y)) x := by
    refine (integral_mono iN (i1.const_mul _) hN).trans ?_
    rw [integral_const_mul]
    have : 0 ≤ m₁ := integral_nonneg fun z => by positivity
    have e : ∀ c : ℝ, c * m₁ = m₁ / m₀ * (c * m₀) := fun c => by rw [div_mul_eq_mul_div, eq_div_iff hm0.ne']; ring
    exact (e _).trans_le (mul_le_mul_of_nonneg_left lo (by positivity))
  have i2 : Integrable (fun z => a * Real.exp (v (α • x + √s • z)) + b * (Real.exp (v (α • x + √s • z)) * ‖z‖)) (stdGaussian V) :=
    (ie.const_mul a).add (iN.const_mul b)
  have h3 : avg α s (fun y => Real.exp (v y) * g y) x ≤ ∫ z, a * Real.exp (v (α • x + √s • z)) + b * (Real.exp (v (α • x + √s • z)) * ‖z‖) ∂stdGaussian V := by
    rw [avg_eq]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (Real.exp_pos _).le (hg0 _)) i2 (ae_of_all _ fun z => ?_)
    calc _ ≤ Real.exp (v (α • x + √s • z)) * (a + b * ‖z‖) := mul_le_mul_of_nonneg_left (h z) (Real.exp_pos _).le
      _ = _ := by ring
  rw [integral_add (ie.const_mul a) (iN.const_mul b), integral_const_mul, integral_const_mul] at h3
  calc _ ≤ _ := h3
    _ ≤ a * avg α s (fun y => Real.exp (v y)) x + b * (m₁ / m₀ * avg α s (fun y => Real.exp (v y)) x) := by
        rw [avg_eq] at h2 ⊢; gcongr
    _ = _ := by ring

end
end SGF.Scaling
