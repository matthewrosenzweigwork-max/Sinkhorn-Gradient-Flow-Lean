module
public import SinkhornGradientFlow.Strict.MomentCompact

/-! # Tails of laws with a common Gaussian moment

Manuscript, Section 7.2, lines 8953–8960 and 9148–9152. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {a : ℝ} {M : ℝ≥0}

theorem one_add_sq_pow_le (ha : 0 < a) (j : ℕ) (s : ℝ) :
    (1 + s ^ 2) ^ j ≤ (1 + 2 * (j + 1) / a) ^ j * Real.exp (a / 2 * s ^ 2) := by
  set c := a / (2 * (j + 1)) with hc
  have hc0 : 0 < c := by positivity
  have h1 : 1 + s ^ 2 ≤ (1 + 2 * (j + 1) / a) * Real.exp (c * s ^ 2) := by
    have e : 2 * ((j : ℝ) + 1) / a = 1 / c := by rw [hc]; field_simp
    rw [e]
    calc 1 + s ^ 2 ≤ (1 + 1 / c) * (c * s ^ 2 + 1) := by
          have : (1 + 1 / c) * (c * s ^ 2 + 1) = 1 + s ^ 2 + c * s ^ 2 + 1 / c := by field_simp; ring
          rw [this]
          have : 0 ≤ c * s ^ 2 := by positivity
          have : 0 < 1 / c := by positivity
          linarith
      _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
  calc (1 + s ^ 2) ^ j ≤ ((1 + 2 * (j + 1) / a) * Real.exp (c * s ^ 2)) ^ j := by gcongr
    _ = (1 + 2 * (j + 1) / a) ^ j * Real.exp (j * (c * s ^ 2)) := by rw [mul_pow, Real.exp_nat_mul]
    _ ≤ _ := by
      gcongr ?_ * Real.exp ?_
      rw [← mul_assoc]
      gcongr
      rw [hc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

theorem integrable_exp_sq_of_mem (ha : 0 < a) {q : PTwo V} (hq : q ∈ gaussianSet V a M) :
    Integrable (fun x => Real.exp (a * ‖x‖ ^ 2)) q.meas ∧ ∫ x, Real.exp (a * ‖x‖ ^ 2) ∂q.meas ≤ M := by
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) ∂q.meas ≤ M := hq
  have h2 : Integrable (fun x => Real.exp (a * ‖x‖ ^ 2)) q.meas :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (ne_top_of_le_ne_top ENNReal.coe_ne_top h1)
  refine ⟨h2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 h1

/-- moments of the tail; `R = 0` gives the full moments -/
theorem exists_tail_bound (ha : 0 < a) (M : ℝ≥0) (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ gaussianSet V a M,
    Integrable (fun x => (1 + ‖x‖ ^ 2) ^ j) q.meas ∧
    ∀ R : ℝ, 0 ≤ R → ∫ x in {x | R ≤ ‖x‖}, (1 + ‖x‖ ^ 2) ^ j ∂q.meas ≤ C * Real.exp (-(a * R ^ 2 / 2)) := by
  set K := (1 + 2 * ((j : ℝ) + 1) / a) ^ j with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * (M + 1), by positivity, fun q hq => ?_⟩
  obtain ⟨i1, h1⟩ := integrable_exp_sq_of_mem ha hq
  have i2 : Integrable (fun x : V => (1 + ‖x‖ ^ 2) ^ j) q.meas := by
    refine (i1.const_mul K).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (one_add_sq_pow_le ha j ‖x‖).trans ?_
    gcongr
    linarith
  refine ⟨i2, fun R hR => ?_⟩
  have hS : MeasurableSet {x : V | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  calc _ ≤ ∫ x in {x : V | R ≤ ‖x‖}, K * Real.exp (-(a * R ^ 2 / 2)) * Real.exp (a * ‖x‖ ^ 2) ∂q.meas := by
        refine setIntegral_mono_on i2.integrableOn (i1.const_mul _).integrableOn hS fun x hx => ?_
        refine (one_add_sq_pow_le ha j ‖x‖).trans ?_
        rw [← hK, mul_assoc, ← Real.exp_add]
        gcongr
        have : R ^ 2 ≤ ‖x‖ ^ 2 := by have : R ≤ ‖x‖ := hx; gcongr
        nlinarith
    _ ≤ ∫ x, K * Real.exp (-(a * R ^ 2 / 2)) * Real.exp (a * ‖x‖ ^ 2) ∂q.meas :=
        setIntegral_le_integral (i1.const_mul _) (ae_of_all _ fun x => by positivity)
    _ ≤ K * Real.exp (-(a * R ^ 2 / 2)) * (M + 1) := by rw [integral_const_mul]; gcongr; linarith
    _ = _ := by ring

theorem exists_moment_bound (ha : 0 < a) (M : ℝ≥0) (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ gaussianSet V a M,
    Integrable (fun x => (1 + ‖x‖ ^ 2) ^ j) q.meas ∧ ∫ x, (1 + ‖x‖ ^ 2) ^ j ∂q.meas ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_tail_bound (V := V) ha M j
  refine ⟨C, hC, fun q hq => ⟨(h q hq).1, ?_⟩⟩
  have := (h q hq).2 0 le_rfl
  simpa [norm_nonneg] using this

/-- (ng:discard), one term: the mass outside the open ball -/
theorem measureReal_tail_le (ha : 0 < a) {q : PTwo V} (hq : q ∈ gaussianSet V a M) {R : ℝ} (hR : 0 ≤ R) :
    q.meas.real {x | R ≤ ‖x‖} ≤ M * Real.exp (-(a * R ^ 2)) := by
  obtain ⟨i1, h1⟩ := integrable_exp_sq_of_mem ha hq
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le) i1 (Real.exp (a * R ^ 2))
  have h3 : q.meas.real {x | R ≤ ‖x‖} ≤ q.meas.real {x | Real.exp (a * R ^ 2) ≤ Real.exp (a * ‖x‖ ^ 2)} := by
    refine measureReal_mono fun x (hx : R ≤ ‖x‖) => ?_
    exact Real.exp_le_exp.2 (by gcongr)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  nlinarith [Real.exp_pos (a * R ^ 2)]

end SGF
