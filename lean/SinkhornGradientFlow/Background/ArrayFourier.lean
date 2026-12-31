module
public import SinkhornGradientFlow.Background.WaveHeat

/-! # The Fourier form of a periodic array

Support for Proposition 5.5 (manuscript, Section 5.4, "The periodic array", from line 6290). Finitely many nodes with
shares `q` are continued periodically with respect to `T 𝓛`. The heat integral of `u` times this array is a superposition
of plane waves with frequencies `(2π/T) 𝓛^∨ + supp û`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I]

/-- the frequency `(2π/T) m` -/
def freqOf (T : ℝ) (m : V) : V := (2 * π / T) • m

/-- the Fourier coefficient of the array with shares `q` at the nodes `z` -/
def coef (q : I → ℝ) (z : I → V) (k : V) : ℂ := ∑ i, (q i : ℂ) * cexp (-(Complex.I * ⟪k, z i⟫))

theorem norm_cexp_neg (k x : V) : ‖cexp (-(Complex.I * ⟪k, x⟫))‖ = 1 := by
  rw [show -(Complex.I * (⟪k, x⟫ : ℂ)) = ((-⟪k, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem norm_coef_le {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (z : I → V) (k : V) : ‖coef q z k‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp_rw [norm_mul, norm_cexp_neg, mul_one, norm_real, Real.norm_of_nonneg (hq _), hq1]

/-- moving the nodes by at most `r` changes the coefficient at `k` by at most `|k| r` -/
theorem norm_coef_sub_le {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {z z' : I → V} {r : ℝ}
    (h : ∀ i, ‖z i - z' i‖ ≤ r) (k : V) : ‖coef q z k - coef q z' k‖ ≤ ‖k‖ * r := by
  rw [coef, coef, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← one_mul (‖k‖ * r), ← hq1, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (hq i)]
  refine mul_le_mul_of_nonneg_left ?_ (hq i)
  have e : cexp (-(Complex.I * ⟪k, z i⟫)) - cexp (-(Complex.I * ⟪k, z' i⟫)) =
      cexp (-(Complex.I * ⟪k, z' i⟫)) * (cexp (Complex.I * ((⟪k, z' i - z i⟫ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]; congr 2; push_cast; ring
  rw [e, norm_mul, norm_cexp_neg, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_inner_le_norm _ _).trans ?_)
  rw [norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

variable (𝓛 : Submodule ℤ V)

/-- the frequencies of the array times `u`, indexed by a dual lattice vector and a frequency of `u` -/
def arrayFreq (T : ℝ) (p : ZLattice.dual 𝓛 × V) : V := freqOf T (p.1 : V) + p.2

/-- the amplitudes of the array times `u` -/
def arrayAmp (T : ℝ) (q : I → ℝ) (z : I → V) (θ : V → ℂ) (p : ZLattice.dual 𝓛 × V) : ℂ :=
  coef q z (freqOf T (p.1 : V)) * θ p.2

/-- the positions of the periodic array -/
def arraySite (T : ℝ) (z : I → V) (j : I × 𝓛) : V := z j.1 + T • (j.2 : V)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the masses of the periodic array, times `u` at the site -/
def arrayWeight (T : ℝ) (q : I → ℝ) (z : I → V) (u : V → ℝ) (j : I × 𝓛) : ℝ :=
  latticeMass 𝓛 T * q j.1 * u (arraySite 𝓛 T z j)

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem measurable_arrayFreq (T : ℝ) : Measurable (arrayFreq 𝓛 T) := by unfold arrayFreq freqOf; fun_prop

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem measurable_arrayAmp (T : ℝ) (q : I → ℝ) (z : I → V) {θ : V → ℂ} (hθ : Measurable θ) :
    Measurable (arrayAmp 𝓛 T q z θ) := by unfold arrayAmp coef freqOf; fun_prop

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem summable_array {T : ℝ} (hT : 1 ≤ T) (z : I → V) {c : ℝ} (hc : 0 < c) :
    Summable fun j : I × 𝓛 => Real.exp (-(c * ‖arraySite 𝓛 T z j‖ ^ 2)) := by
  obtain ⟨C, -, h⟩ := exists_tsum_translate_le 𝓛 hc
  exact (summable_prod_of_nonneg fun j => (Real.exp_pos _).le).2 ⟨fun i => (h T hT (z i)).1, .of_finite⟩

theorem hasTail_array {T : ℝ} (hT : 1 ≤ T) (z : I → V) {w : I × 𝓛 → ℝ} {B : ℝ} (hB : ∀ j, |w j| ≤ B) :
    HasTail Measure.count (arraySite 𝓛 T z) w := by
  refine ⟨.of_discrete, .of_discrete, fun r => integrable_count_iff.2 ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_array 𝓛 hT z (c := 1 / 4) (by norm_num)).mul_left (Real.exp (r ^ 2) * B))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB j)
  set x := ‖arraySite 𝓛 T z j‖
  have h1 : Real.exp (r * x) * gauss (arraySite 𝓛 T z j) ≤ Real.exp (r ^ 2) * Real.exp (-(1 / 4 * x ^ 2)) := by
    rw [gauss, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (r - x / 2)]
  have := gauss_pos (arraySite 𝓛 T z j)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, ← mul_assoc]
  calc _ ≤ Real.exp (r ^ 2) * Real.exp (-(1 / 4 * x ^ 2)) * B := by gcongr; exact hB j
    _ = _ := by ring

theorem integral_count_eq_tsum {J E : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : J → E} (hf : Summable fun j => ‖f j‖) :
    ∫ j, f j ∂Measure.count = ∑' j, f j := by
  rw [MeasureTheory.integral_countable (integrable_count_iff.2 hf)]; simp

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem summable_gauss_array {T : ℝ} (hT : 1 ≤ T) (z : I → V) (y : V) :
    Summable fun j : I × 𝓛 => gauss (y - arraySite 𝓛 T z j) := by
  have h := summable_array 𝓛 hT (fun i => z i - y) (c := 1 / 2) (by norm_num)
  refine h.congr fun j => ?_
  rw [gauss_sub_comm, gauss, arraySite, arraySite, add_sub_right_comm]; congr 1; ring

/-- the heat integral of `u` times the periodic array, as a superposition of plane waves -/
theorem gconv_array_eq_rwave {T : ℝ} (hT : 1 ≤ T) {q : I → ℝ} {z : I → V} {u : V → ℝ} {ν : Measure V}
    [IsFiniteMeasure ν] {θ : V → ℂ} (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ ≤ 1)
    (hu : ∀ w, (u w : ℂ) = ∫ x, cexp (Complex.I * (⟪x, w⟫ : ℝ)) * θ x ∂ν)
    (hint : Integrable (fun p => arrayAmp 𝓛 T q z θ p * gauss (arrayFreq 𝓛 T p)) (Measure.count.prod ν)) (y : V) :
    gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y =
      rwave (Measure.count.prod ν) (arrayFreq 𝓛 T) (fun p => arrayAmp 𝓛 T q z θ p * gauss (arrayFreq 𝓛 T p)) y := by
  have hS := measurable_arrayFreq 𝓛 T
  have hsum := summable_gauss_array 𝓛 hT z y
  have hM : ∀ j : I × 𝓛, ‖(latticeMass 𝓛 T * q j.1 : ℝ)‖ ≤ ‖latticeMass 𝓛 T‖ * ∑ i, ‖q i‖ := fun j => by
    rw [norm_mul]; gcongr
    exact Finset.single_le_sum (f := fun i => ‖q i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j.1)
  -- the lattice side as a double integral
  let G : I × 𝓛 → V → ℂ := fun j η => (((latticeMass 𝓛 T * q j.1 * gauss (y - arraySite 𝓛 T z j) : ℝ) : ℂ)) *
    (cexp (Complex.I * ⟪η, arraySite 𝓛 T z j⟫) * θ η)
  have hsG : Summable fun j => ‖((latticeMass 𝓛 T * q j.1 * gauss (y - arraySite 𝓛 T z j) : ℝ) : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      (hsum.mul_left (‖latticeMass 𝓛 T‖ * ∑ i, ‖q i‖))
    rw [norm_real, norm_mul, Real.norm_of_nonneg (gauss_pos _).le]
    exact mul_le_mul_of_nonneg_right (hM j) (gauss_pos _).le
  have hG : Integrable (Function.uncurry G) (Measure.count.prod ν) := by
    have h1 : Integrable (fun p : (I × 𝓛) × V =>
        ((latticeMass 𝓛 T * q p.1.1 * gauss (y - arraySite 𝓛 T z p.1) : ℝ) : ℂ) * (1 : ℂ)) (Measure.count.prod ν) :=
      Integrable.mul_prod (integrable_count_iff.2 hsG) (integrable_const _)
    have hm : Measurable (Function.uncurry G) := by
      have : Measurable fun j : I × 𝓛 => arraySite 𝓛 T z j := .of_discrete
      have h2 : Measurable fun j : I × 𝓛 => ((latticeMass 𝓛 T * q j.1 * gauss (y - arraySite 𝓛 T z j) : ℝ) : ℂ) :=
        .of_discrete
      have h3 : Measurable fun p : (I × 𝓛) × V => cexp (Complex.I * ⟪p.2, arraySite 𝓛 T z p.1⟫) := by fun_prop
      exact (h2.comp measurable_fst).mul (h3.mul (hθ.comp measurable_snd))
    refine h1.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Function.uncurry, norm_mul, norm_mul, norm_mul _ (1 : ℂ), norm_one, mul_comm Complex.I, norm_exp_ofReal_mul_I,
      one_mul]
    exact mul_le_mul_of_nonneg_left (hθ1 _) (norm_nonneg _)
  have h1 : ((gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y : ℝ) : ℂ) =
      ∫ j, ∫ η, G j η ∂ν ∂Measure.count := by
    rw [gconv, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun j => ?_)
    simp only [G, arrayWeight]
    rw [integral_const_mul, ← hu]; push_cast; ring
  -- the frequency side
  have h2 : wave (Measure.count.prod ν) (arrayFreq 𝓛 T) (fun p => arrayAmp 𝓛 T q z θ p * gauss (arrayFreq 𝓛 T p)) y =
      ∫ η, ∫ m, cexp (Complex.I * ⟪arrayFreq 𝓛 T (m, η), y⟫) *
        (arrayAmp 𝓛 T q z θ (m, η) * gauss (arrayFreq 𝓛 T (m, η))) ∂Measure.count ∂ν :=
    integral_prod_symm _ (integrable_wave_integrand hS.aestronglyMeasurable hint y)
  rw [rwave, h2, ← ofReal_re (gconv _ _ _ y), h1, integral_integral_swap hG]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  -- Poisson summation at the frequency `η` of `u`
  have hP := fun i => poisson_modulated 𝓛 (zero_lt_one.trans_le hT) y (z i) η
  have hGη : Summable fun j => ‖G j η‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsG
    simp only [G]
    rw [norm_mul, norm_mul (cexp _), mul_comm Complex.I, norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hθ1 _)
  have hL : ∑' j, G j η = ∑ i, (q i * θ η) * ((latticeMass 𝓛 T : ℂ) * ∑' l : 𝓛,
      (gauss (y - (z i + T • (l : V))) : ℂ) * cexp (Complex.I * ⟪η, z i + T • (l : V)⟫)) := by
    rw [hGη.of_norm.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [G, arraySite]; push_cast; ring
  have hR : ∀ m : ZLattice.dual 𝓛, cexp (Complex.I * ⟪arrayFreq 𝓛 T (m, η), y⟫) *
      (arrayAmp 𝓛 T q z θ (m, η) * gauss (arrayFreq 𝓛 T (m, η))) =
      ∑ i, (q i * θ η) * (cexp (-(Complex.I * ⟪(2 * π / T) • (m : V), z i⟫)) *
        (cexp (Complex.I * ⟪η + (2 * π / T) • (m : V), y⟫) * gauss (η + (2 * π / T) • (m : V)))) := by
    intro m
    simp only [arrayFreq, arrayAmp, freqOf, coef, add_comm ((2 * π / T) • (m : V)) η, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsR : Summable fun m : ZLattice.dual 𝓛 => ∑ i, (q i * θ η) * (cexp (-(Complex.I * ⟪(2 * π / T) • (m : V), z i⟫)) *
        (cexp (Complex.I * ⟪η + (2 * π / T) • (m : V), y⟫) * gauss (η + (2 * π / T) • (m : V)))) :=
    summable_sum fun i _ => (hP i).2.1.mul_left _
  beta_reduce
  rw [integral_count_eq_tsum hGη, hL]
  simp_rw [hR]
  rw [integral_count_eq_tsum hsR.norm, Summable.tsum_finsetSum fun i _ => (hP i).2.1.mul_left _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hP i).2.2, tsum_mul_left]
end SGF
