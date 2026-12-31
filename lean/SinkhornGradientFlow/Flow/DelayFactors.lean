module
public import SinkhornGradientFlow.Flow.FactorTravel
public import SinkhornGradientFlow.Flow.ProductTarget
public import SinkhornGradientFlow.Flow.DelayTest

/-! # The factors of the delay example

Support for Proposition 2.4 (manuscript lines 4825–4830 and 4858–4892): the frequencies `ν₀ i^{1/6}`, the second half of
the coordinates, the laws with the given potentials and the comparison of means. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-! ## The frequencies -/

/-- the frequency of the `i`-th coordinate -/
def delayFreq (ν₀ : ℝ) (i : ℕ) : ℝ := ν₀ * ((i : ℝ) + 1) ^ (1 / 6 : ℝ)

theorem le_delayFreq {ν₀ : ℝ} (h : 1 ≤ ν₀) (i : ℕ) : ν₀ ≤ delayFreq ν₀ i :=
  le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by norm_num))

theorem delayFreq_cube (ν₀ : ℝ) (i : ℕ) : delayFreq ν₀ i ^ 3 = ν₀ ^ 3 * √((i : ℝ) + 1) := by
  have h0 : 0 ≤ (i : ℝ) + 1 := by positivity
  rw [delayFreq, mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ (1 / 6 : ℝ)), ← Real.rpow_mul h0, Real.sqrt_eq_rpow]
  norm_num

theorem le_delayFreq_sq {ν₀ : ℝ} {d i : ℕ} (h : d ≤ 2 * (i + 1)) :
    ν₀ ^ 2 * (d : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ delayFreq ν₀ i ^ 2 := by
  have h0 : 0 ≤ (i : ℝ) + 1 := by positivity
  have h1 : delayFreq ν₀ i ^ 2 = ν₀ ^ 2 * ((i : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    rw [delayFreq, mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ (1 / 6 : ℝ)), ← Real.rpow_mul h0]
    norm_num
  have h2 : (d : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * ((i : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    have h3 : (d : ℝ) ≤ 2 ^ (3 : ℝ) * ((i : ℝ) + 1) := by
      have : (d : ℝ) ≤ 2 * (i + 1) := by exact_mod_cast h
      norm_num; linarith
    refine (Real.rpow_le_rpow (Nat.cast_nonneg d) h3 (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) h0, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ν₀)]

/-- the second half of the coordinates -/
def upperHalf (d : ℕ) : Finset (Fin d) := Finset.univ.filter fun i => d ≤ 2 * ((i : ℕ) + 1)

theorem mem_upperHalf {d : ℕ} {i : Fin d} : i ∈ upperHalf d ↔ d ≤ 2 * ((i : ℕ) + 1) := by simp [upperHalf]

theorem le_card_upperHalf (d : ℕ) : (d : ℝ) / 2 ≤ (upperHalf d).card := by
  have h1 : (Finset.univ.filter fun i : Fin d => ¬ d ≤ 2 * ((i : ℕ) + 1)).card ≤ (upperHalf d).card := by
    refine Finset.card_le_card_of_injOn Fin.rev (fun i hi => ?_) fun i _ j _ h => Fin.rev_injective h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, upperHalf, Fin.val_rev] at hi ⊢
    have := i.2
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d))) fun i => d ≤ 2 * ((i : ℕ) + 1)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : d ≤ 2 * (upperHalf d).card := by unfold upperHalf at h1 ⊢; omega
  have h4 : (d : ℝ) ≤ 2 * (upperHalf d).card := by exact_mod_cast h3
  linarith

/-! ## The factors -/

/-- a normalised potential with a second moment defines a law -/
theorem exists_law_of_pot {U : ℝ → ℝ} (h1 : ∫ x, Real.exp (-U x) = 1) (h2 : ∫ x, x ^ 2 * Real.exp (-U x) = 1) :
    ∃ p : PTwo ℝ, HasPotential p U := by
  have i1 : Integrable fun x => Real.exp (-U x) := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have i2 : Integrable fun x => x ^ 2 * Real.exp (-U x) := Integrable.of_integral_ne_zero (by rw [h2]; exact one_ne_zero)
  have hP : IsProbabilityMeasure ((volume : Measure ℝ).tilted fun x => -U x) := isProbabilityMeasure_tilted i1
  have h : MemLp (id : ℝ → ℝ) 2 ((volume : Measure ℝ).tilted fun x => -U x) := by
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 ?_
    refine (integrable_tilted_iff i1 _).2 (i2.congr (ae_of_all _ fun x => ?_))
    simp [mul_comm]
  exact ⟨lawOf (h.toLp id), (lawOf_meas _).trans ((Measure.map_congr h.coeFn_toLp).trans Measure.map_id)⟩

theorem hasPotential_standard {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) : HasPotential γ (delayPot 0 0 0) := by
  have h0 : 2 * |(0 : ℝ)| + 2 * |(0 : ℝ)| ≤ 1 / 5 := by norm_num
  obtain ⟨p, hp⟩ := exists_law_of_pot (integral_exp_neg_delayPot (n := 0) h0)
    (integral_sq_mul_exp_neg_delayPot (n := 0) h0 (by simp))
  have h1 := meas_of_delayPot h0 hp hγ
  have h2 : p = γ := PTwo.ext_meas (h1.trans (by simp [delayDensity]))
  exact h2 ▸ hp

theorem one_le_deriv_standard (x : ℝ) : 1 ≤ iteratedDeriv 2 (delayPot 0 0 0) x := by
  have h := abs_iteratedDeriv_two_delayPot_le (a := 0) (c := 0) (n := 0) (A := 0) (by norm_num) (by simp) (by simp)
    (by simp) (by simp) x
  have := abs_le.1 h
  linarith

theorem contDiff_of_analytic {U : ℝ → ℝ} (hU : AnalyticOnNhd ℝ U univ) : ContDiff ℝ 2 U :=
  contDiffOn_univ.1 (hU.contDiffOn uniqueDiffOn_univ)

/-! ## Means of the sum of cosines -/

variable {d : ℕ} {J : Finset (Fin d)} {n e : Fin d → ℝ}

theorem abs_testMean_sub_le (hn : ∀ i, 0 < n i) {A B : Fin d → PTwo ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ J, dist (A i) (B i) ≤ D) : |testMean J n e A - testMean J n e B| ≤ √d * D := by
  have key (i : Fin d) (hi : i ∈ J) : |(√d)⁻¹ * ((∫ y, Real.cos (n i * y) ∂(A i).meas - e i) / n i) -
      (√d)⁻¹ * ((∫ y, Real.cos (n i * y) ∂(B i).meas - e i) / n i)| ≤ (√d)⁻¹ * D := by
    have hL : LipschitzWith 1 fun y : ℝ => 1 * ((Real.cos (n i * y) - e i) / n i) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_cos_div_sub_le (hn i) x y (e i)
    have h1 := abs_integral_sub_le_dist hL (A i) (B i)
    rw [integral_testTerm, integral_testTerm, one_mul, one_mul] at h1
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√(d : ℝ))⁻¹)]
    exact mul_le_mul_of_nonneg_left (h1.trans (h i hi)) (by positivity)
  rw [testMean, testMean, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (J.card : ℝ) ≤ d := by exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin d)
  calc (J.card : ℝ) * ((√d)⁻¹ * D) ≤ d * ((√d)⁻¹ * D) := by gcongr
    _ = √d * D := by
      rw [← mul_assoc]; congr 1
      rw [← div_eq_mul_inv, Real.div_sqrt]

/-- **separated means give a bounded test and a large total variation** -/
theorem delay_of_means (hJ : J.Nonempty) (hn : ∀ i, 0 < n i) {M : ℝ} (hM : 0 < M) (hnM : ∀ i ∈ J, M ≤ n i ^ 2)
    {r τ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hτ : Real.exp (-((r / 2) ^ 2 * M / 2)) ≤ τ) {A B : Fin d → PTwo ℝ}
    (hA : 7 * r / 2 ≤ testMean J n e A) (hB : testMean J n e B ≤ r / 2) :
    r - τ ≤ gap (clampHalf (delayTest J n e)) (piLaw A) (piLaw B) ∧
      1 - 2 * τ ≤ (piLaw A).meas.real {x | 2 * r < delayTest J n e x} -
        (piLaw B).meas.real {x | 2 * r < delayTest J n e x} := by
  refine separation (lipschitzWith_delayTest hn).continuous hr hr1 ?_ ?_
  · refine le_trans (measureReal_mono fun x hx => ?_)
      ((delayTest_tails (e := e) A hJ hM hn hnM (by positivity : 0 ≤ r / 2)).1.trans hτ)
    have hx' : delayTest J n e x < 3 * r := hx
    show delayTest J n e x ≤ testMean J n e A - r / 2
    linarith
  · refine le_trans (measureReal_mono fun x hx => ?_)
      ((delayTest_tails (e := e) B hJ hM hn hnM (by positivity : 0 ≤ r / 2)).2.trans hτ)
    have hx' : r < delayTest J n e x := hx
    show testMean J n e B + r / 2 ≤ delayTest J n e x
    linarith

end SGF
