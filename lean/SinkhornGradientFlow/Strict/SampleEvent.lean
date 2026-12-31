module
public import SinkhornGradientFlow.Strict.SampleBounds
public import SinkhornGradientFlow.Strict.MomentCompact

/-! # The sampling event of Theorem 5.2

Finitely many bounded continuous averages and one exponential moment stay close to their means for all sample sizes from
`N₀` on, outside an event of probability `C/N₀` with `C` independent of the law; manuscript l. 5887–5936. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- finitely many bounded continuous averages -/
theorem exists_sample_const_finset (Φ : Finset (V →ᵇ ℝ)) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : PTwo V) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → V),
      (∀ i, HasLaw (ξ i) q.meas P) → iIndepFun ξ P → ∀ N₀ : ℕ, 1 ≤ N₀ →
      P {w | ∃ φ ∈ Φ, ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧
        t ≤ |∫ x, φ x ∂(empirical fun i : Fin N => ξ i w).meas - ∫ x, φ x ∂q.meas|} ≤ ENNReal.ofReal (C / N₀) := by
  refine ⟨∑ φ ∈ Φ, 96 * ‖φ‖ ^ 4 / t ^ 4, Finset.sum_nonneg fun φ _ => by positivity, fun q Ω _ P _ ξ h1 h2 N₀ hN => ?_⟩
  have h3 : ∀ φ : V →ᵇ ℝ, ∀ x, φ x ^ 4 ≤ ‖φ‖ ^ 4 := fun φ x => by
    rw [← Even.pow_abs (by norm_num)]; exact pow_le_pow_left₀ (abs_nonneg _) (φ.norm_coe_le_norm x) 4
  have h4 : ∀ φ : V →ᵇ ℝ, Integrable (fun x => φ x ^ 4) q.meas := fun φ =>
    Integrable.of_bound (by fun_prop) (‖φ‖ ^ 4) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact h3 φ x)
  have h5 : ∀ φ : V →ᵇ ℝ, ∫ x, φ x ^ 4 ∂q.meas ≤ ‖φ‖ ^ 4 := fun φ =>
    (integral_mono (h4 φ) (integrable_const _) (h3 φ)).trans (by simp)
  have e : {w | ∃ φ ∈ Φ, ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧
      t ≤ |∫ x, φ x ∂(empirical fun i : Fin N => ξ i w).meas - ∫ x, φ x ∂q.meas|} =
      ⋃ φ ∈ Φ, {w | ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧
        t ≤ |∫ x, φ x ∂(empirical fun i : Fin N => ξ i w).meas - ∫ x, φ x ∂q.meas|} := by
    ext w; simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [e, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun φ _ => by positivity]
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun φ _ =>
    measure_exists_empirical_ge_le h1 h2 (by fun_prop) (h4 φ) (h5 φ) ht hN)

/-- the empirical laws of the target keep a Gaussian moment -/
theorem measure_moment_le {b : ℝ} (hb : 0 < b) (K : ℝ≥0) {p : PTwo V} (hp : p ∈ gaussianSet V b K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ζ : ℕ → Ω → V} (h1 : ∀ i, HasLaw (ζ i) p.meas P) (h2 : iIndepFun ζ P) {N₀ : ℕ}
    (hN : 1 ≤ N₀) :
    P {w | ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧ (empirical fun i : Fin N => ζ i w) ∉ gaussianSet V (b / 4) (K + 1 : ℝ≥0)} ≤
      ENNReal.ofReal (96 * K / N₀) := by
  have hpi : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) p.meas :=
    (integrable_iff_lintegral_ne_top b).2 (ne_top_of_le_ne_top ENNReal.coe_ne_top hp)
  have hpI : ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂p.meas ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop)]
    exact ENNReal.toReal_le_of_le_ofReal K.2 (by rw [ENNReal.ofReal_coe_nnreal]; exact hp)
  have e4 : ∀ y : V, Real.exp (b / 4 * ‖y‖ ^ 2) ^ 4 = Real.exp (b * ‖y‖ ^ 2) := fun y => by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 := measure_exists_empirical_ge_le h1 h2 (g := fun y => Real.exp (b / 4 * ‖y‖ ^ 2)) (by fun_prop) (B := K)
    (by simpa only [e4] using hpi) (by simpa only [e4] using hpI) one_pos hN
  rw [one_pow, div_one] at h3
  refine (measure_mono ?_).trans h3
  rintro w ⟨N, hN', hNN, hw⟩
  refine ⟨N, hN', hNN, ?_⟩
  have h5 : ∫ y, Real.exp (b / 4 * ‖y‖ ^ 2) ∂p.meas ≤ K :=
    (integral_mono_of_nonneg (ae_of_all _ fun y => (Real.exp_pos _).le) hpi (ae_of_all _ fun y =>
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hb.le (sq_nonneg ‖y‖)]))).trans hpI
  have hiE : Integrable (fun y => Real.exp (b / 4 * ‖y‖ ^ 2)) (empirical fun i : Fin N => ζ i w).meas := by
    rw [empirical_meas, empiricalMeasure]
    exact (integrable_finsetSum_measure.2 fun i _ => integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne N)))
  have h6 : (K : ℝ) + 1 < ∫ y, Real.exp (b / 4 * ‖y‖ ^ 2) ∂(empirical fun i : Fin N => ζ i w).meas := by
    by_contra hcon
    refine hw ?_
    change ∫⁻ y, ENNReal.ofReal (Real.exp (b / 4 * ‖y‖ ^ 2)) ∂(empirical fun i : Fin N => ζ i w).meas ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hiE (ae_of_all _ fun y => (Real.exp_pos _).le), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact not_lt.1 hcon)
  exact le_trans (by linarith) (le_abs_self _)

/-- the empirical laws of the target stay close to it, uniformly over laws with a common Gaussian moment -/
theorem exists_target_const {b : ℝ} (hb : 0 < b) (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ gaussianSet V b K, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ζ : ℕ → Ω → V), (∀ i, HasLaw (ζ i) p.meas P) → iIndepFun ζ P → ∀ N₀ : ℕ, 1 ≤ N₀ →
      P {w | ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧ ¬ ((empirical fun i : Fin N => ζ i w) ∈ gaussianSet V (b / 4) (K + 1 : ℝ≥0) ∧
        dist (empirical fun i : Fin N => ζ i w) p < δ)} ≤ ENNReal.ofReal (C / N₀) := by
  obtain ⟨Φ, t, ht, hΦ⟩ := exists_finset_dist_lt (V := V) (b := b / 4) (by positivity) (M := (K + 1 : ℝ≥0)) ENNReal.coe_ne_top hδ
  obtain ⟨C, hC, h1⟩ := exists_sample_const_finset Φ ht
  refine ⟨C + 96 * K, by positivity, fun p hp Ω _ P _ ζ h2 h3 N₀ hN => ?_⟩
  have hp' : p ∈ gaussianSet V (b / 4) (K + 1 : ℝ≥0) := by
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hp.trans ?_)
    · nlinarith [mul_nonneg hb.le (sq_nonneg ‖y‖)]
    · exact ENNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le_one)
  rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (h1 p Ω P ζ h2 h3 N₀ hN) (measure_moment_le hb K hp h2 h3 hN)))
  rintro w ⟨N, hN', hNN, hw⟩
  by_cases h4 : (empirical fun i : Fin N => ζ i w) ∈ gaussianSet V (b / 4) (K + 1 : ℝ≥0)
  · refine .inl ?_
    by_contra hcon
    refine hw ⟨h4, hΦ _ h4 p hp' fun φ hφ => ?_⟩
    by_contra h5
    exact hcon ⟨φ, hφ, N, hN', hNN, not_lt.1 h5⟩
  · exact .inr ⟨N, hN', hNN, h4⟩

end SGF
