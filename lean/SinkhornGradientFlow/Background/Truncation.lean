module
public import SinkhornGradientFlow.Background.Correction

/-! # Truncation of the periodic array

Support for Proposition 5.5 (manuscript, Section 5.4, "Truncation of the self factor", from line 6480). Omitting the
sites outside a ball changes the heat integral by an exponentially small amount well inside the ball, together with all
derivatives. Outside, the heat integral of the retained sites is bounded below by a single site near the projection. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF

theorem one_add_pow_le_exp (n : ℕ) {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ n ≤ Real.exp (n ^ 2 / (4 * ε)) * Real.exp (ε * x ^ 2) := by
  have h1 : (1 + x) ^ n ≤ Real.exp (n * x) := by
    rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
    gcongr; linarith [Real.add_one_le_exp x]
  refine h1.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (n - 2 * ε * x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type} [Fintype I]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (𝓛 : Submodule ℤ V)
  [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [MeasurableSpace I] [MeasurableSingletonClass I] {T : ℝ} {q : I → ℝ} {z : I → V}
  {u : V → ℝ} {U : ℝ}

theorem abs_arrayWeight_le (hT : 0 < T) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hU : ∀ w, |u w| ≤ U)
    (j : I × 𝓛) : |arrayWeight 𝓛 T q z u j| ≤ latticeMass 𝓛 T * U := by
  have hM := latticeMass_pos 𝓛 hT
  have h1 : q j.1 ≤ 1 := hq1 ▸ Finset.single_le_sum (f := q) (fun i _ => hq i) (Finset.mem_univ j.1)
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  rw [arrayWeight, abs_mul, abs_mul, abs_of_pos hM, abs_of_nonneg (hq _)]
  have h2 := mul_nonneg hM.le (hq j.1)
  calc _ ≤ latticeMass 𝓛 T * 1 * U := by gcongr; exact hU _
    _ = _ := by ring

/-- the array restricted to a set of sites has all exponential moments -/
theorem hasTail_indicator (hT : 1 ≤ T) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hU : ∀ w, |u w| ≤ U)
    (R : Set (I × 𝓛)) : HasTail Measure.count (arraySite 𝓛 T z) (R.indicator (arrayWeight 𝓛 T q z u)) :=
  hasTail_array 𝓛 hT z (B := latticeMass 𝓛 T * U) fun j =>
    (norm_indicator_le_norm_self (arrayWeight 𝓛 T q z u) j).trans
      (abs_arrayWeight_le 𝓛 (zero_lt_one.trans_le hT) hq hq1 hU j)

/-- omitting sites at distance at least `δ` from `y` is exponentially cheap, with all derivatives -/
theorem exists_truncation_le (n : ℕ) : ∃ B > 0, ∀ (I : Type) [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (q : I → ℝ) (z : I → V), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∀ T ≥ 1, ∀ (u : V → ℝ) (U : ℝ),
      (∀ w, |u w| ≤ U) → ∀ (R : Set (I × 𝓛)) (δ : ℝ), 0 ≤ δ → ∀ y : V, (∀ j ∉ R, δ ≤ ‖arraySite 𝓛 T z j - y‖) →
        ‖iteratedFDeriv ℝ n (gconv Measure.count (arraySite 𝓛 T z) (Rᶜ.indicator (arrayWeight 𝓛 T q z u))) y‖ ≤
          B * latticeMass 𝓛 T * U * Real.exp (-(δ ^ 2 / 8)) := by
  obtain ⟨B₁, hB₁, h1⟩ := exists_tsum_translate_le 𝓛 (c := 1 / 8) (by norm_num)
  refine ⟨2 ^ n * n ! * (Real.exp (n ^ 2 / (4 * (1 / 4))) * B₁), by positivity,
    fun I _ _ _ q z hq hq1 T hT u U hU R δ hδ y hR => ?_⟩
  have hT0 : 0 < T := by linarith
  have hM := latticeMass_pos 𝓛 hT0
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have htail := hasTail_indicator (z := z) 𝓛 hT hq hq1 hU Rᶜ
  refine (norm_iteratedFDeriv_gconv_le htail n y).trans ?_
  -- the bound of one site
  let b : I × 𝓛 → ℝ := fun j => q j.1 * Real.exp (-(1 / 8 * ‖arraySite 𝓛 T (fun i => z i - y) j‖ ^ 2))
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hq _) (Real.exp_pos _).le) (fun j => ?_)
      (summable_array 𝓛 hT (fun i => z i - y) (c := 1 / 8) (by norm_num))
    have h1 : q j.1 ≤ 1 := hq1 ▸ Finset.single_le_sum (f := q) (fun i _ => hq i) (Finset.mem_univ j.1)
    exact mul_le_of_le_one_left (Real.exp_pos _).le h1
  have hbsum : ∑' j, b j ≤ B₁ := by
    rw [hbs.tsum_prod, tsum_fintype]
    calc _ ≤ ∑ i, q i * B₁ := Finset.sum_le_sum fun i _ => by
          simp only [b, tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (h1 T hT (z i - y)).2 (hq i)
      _ = B₁ := by rw [← Finset.sum_mul, hq1, one_mul]
  have hpt : ∀ j, (1 + ‖arraySite 𝓛 T z j - y‖) ^ n * (gauss (y - arraySite 𝓛 T z j) *
      ‖Rᶜ.indicator (arrayWeight 𝓛 T q z u) j‖) ≤
      Real.exp (n ^ 2 / (4 * (1 / 4))) * (latticeMass 𝓛 T * U * Real.exp (-(δ ^ 2 / 8))) * b j := by
    intro j
    have hb0 : 0 ≤ b j := mul_nonneg (hq _) (Real.exp_pos _).le
    by_cases hj : j ∈ R
    · have hj' : j ∉ Rᶜ := fun h => h hj
      rw [indicator_of_notMem hj', norm_zero, mul_zero, mul_zero]; positivity
    · rw [indicator_of_mem (by exact hj)]
      set x := ‖arraySite 𝓛 T z j - y‖ with hx
      have h2 := one_add_pow_le_exp n (ε := 1 / 4) (by norm_num) (x := x) (norm_nonneg _)
      have h3 : arraySite 𝓛 T (fun i => z i - y) j = arraySite 𝓛 T z j - y := by
        simp only [arraySite]; abel
      have h4 : gauss (y - arraySite 𝓛 T z j) = Real.exp (-(x ^ 2 / 2)) := by rw [gauss_sub_comm, gauss]
      have h5 : ‖arrayWeight 𝓛 T q z u j‖ ≤ latticeMass 𝓛 T * q j.1 * U := by
        rw [Real.norm_eq_abs, arrayWeight, abs_mul, abs_mul, abs_of_pos hM, abs_of_nonneg (hq _)]
        have := mul_nonneg hM.le (hq j.1)
        gcongr; exact hU _
      have h6 : Real.exp (1 / 4 * x ^ 2) * Real.exp (-(x ^ 2 / 2)) ≤
          Real.exp (-(δ ^ 2 / 8)) * Real.exp (-(1 / 8 * x ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have : δ ^ 2 ≤ x ^ 2 := by gcongr; exact hR j hj
        linarith
      have hqU : 0 ≤ latticeMass 𝓛 T * q j.1 * U := mul_nonneg (mul_nonneg hM.le (hq _)) hU0
      simp only [b]
      rw [h4, h3]
      calc _ ≤ (Real.exp (n ^ 2 / (4 * (1 / 4))) * Real.exp (1 / 4 * x ^ 2)) *
            (Real.exp (-(x ^ 2 / 2)) * (latticeMass 𝓛 T * q j.1 * U)) := by gcongr
        _ = Real.exp (n ^ 2 / (4 * (1 / 4))) * (latticeMass 𝓛 T * q j.1 * U) *
            (Real.exp (1 / 4 * x ^ 2) * Real.exp (-(x ^ 2 / 2))) := by ring
        _ ≤ Real.exp (n ^ 2 / (4 * (1 / 4))) * (latticeMass 𝓛 T * q j.1 * U) *
            (Real.exp (-(δ ^ 2 / 8)) * Real.exp (-(1 / 8 * x ^ 2))) := by gcongr
        _ = _ := by ring
  have hsum := hbs.mul_left (Real.exp (n ^ 2 / (4 * (1 / 4))) * (latticeMass 𝓛 T * U * Real.exp (-(δ ^ 2 / 8))))
  have hsum' : Summable fun j => (1 + ‖arraySite 𝓛 T z j - y‖) ^ n * (gauss (y - arraySite 𝓛 T z j) *
      ‖Rᶜ.indicator (arrayWeight 𝓛 T q z u) j‖) := Summable.of_nonneg_of_le
    (fun j => by have := gauss_pos (y - arraySite 𝓛 T z j); positivity) hpt hsum
  rw [integral_count_eq_tsum hsum'.norm]
  have h7 := hsum'.tsum_le_tsum hpt hsum
  rw [tsum_mul_left] at h7
  calc _ ≤ 2 ^ n * n ! * (Real.exp (n ^ 2 / (4 * (1 / 4))) * (latticeMass 𝓛 T * U * Real.exp (-(δ ^ 2 / 8))) * B₁) := by
        gcongr; exact h7.trans (by gcongr)
    _ = _ := by ring

theorem gconv_split (hT : 1 ≤ T) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hU : ∀ w, |u w| ≤ U) (R : Set (I × 𝓛))
    (y : V) : gconv Measure.count (arraySite 𝓛 T z) (arrayWeight 𝓛 T q z u) y =
      gconv Measure.count (arraySite 𝓛 T z) (R.indicator (arrayWeight 𝓛 T q z u)) y +
      gconv Measure.count (arraySite 𝓛 T z) (Rᶜ.indicator (arrayWeight 𝓛 T q z u)) y := by
  have h : ∀ R : Set (I × 𝓛), Integrable (fun j => gauss (y - arraySite 𝓛 T z j) *
      R.indicator (arrayWeight 𝓛 T q z u) j) Measure.count := fun R => by
    have h1 := (hasTail_indicator (z := z) 𝓛 hT hq hq1 hU R).integrable y 0
    simp only [zero_mul, Real.exp_zero, one_mul] at h1
    refine h1.mono' .of_discrete (ae_of_all _ fun j => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gauss_pos _).le]
  rw [gconv, gconv, gconv, ← integral_add (h R) (h Rᶜ)]
  congr 1; funext j
  rw [← mul_add]; congr 1
  by_cases hj : j ∈ R
  · have hj' : j ∉ Rᶜ := fun h => h hj
    rw [indicator_of_mem hj, indicator_of_notMem hj', add_zero]
  · rw [indicator_of_notMem hj, indicator_of_mem (by exact hj), zero_add]

/-- lower bound of the retained heat integral by one site -/
theorem le_gconv_of_site (hT : 1 ≤ T) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hU : ∀ w, |u w| ≤ U) {cu : ℝ}
    (hcu : 0 < cu) (hu : ∀ w, cu ≤ u w) {R : Set (I × 𝓛)} {y : V} {j : I × 𝓛} (hj : j ∈ R) {d m₀ : ℝ}
    (hd : ‖arraySite 𝓛 T z j - y‖ ≤ d) (hm₀ : 0 ≤ m₀) (hm : m₀ ≤ latticeMass 𝓛 T * q j.1) :
    m₀ * cu * Real.exp (-(d ^ 2 / 2)) ≤
      gconv Measure.count (arraySite 𝓛 T z) (R.indicator (arrayWeight 𝓛 T q z u)) y := by
  have hM := latticeMass_pos 𝓛 (zero_lt_one.trans_le hT)
  have h1 := (hasTail_indicator (z := z) 𝓛 hT hq hq1 hU R).integrable y 0
  simp only [zero_mul, Real.exp_zero, one_mul] at h1
  have h0 : ∀ j, 0 ≤ R.indicator (arrayWeight 𝓛 T q z u) j := fun j =>
    indicator_nonneg (fun j _ => mul_nonneg (mul_nonneg hM.le (hq _)) (hcu.le.trans (hu _))) j
  have h2 : Summable fun j => gauss (y - arraySite 𝓛 T z j) * R.indicator (arrayWeight 𝓛 T q z u) j := by
    refine (integrable_count_iff.1 h1).congr fun j => ?_
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (gauss_pos _).le, Real.norm_of_nonneg (h0 j)]
  have h3 : ∀ j, 0 ≤ gauss (y - arraySite 𝓛 T z j) * R.indicator (arrayWeight 𝓛 T q z u) j := fun j =>
    mul_nonneg (gauss_pos _).le (h0 j)
  rw [gconv, integral_count_eq_tsum h2.norm]
  refine le_trans ?_ (h2.le_tsum j fun i _ => h3 i)
  rw [indicator_of_mem hj, mul_comm]
  have h4 : Real.exp (-(d ^ 2 / 2)) ≤ gauss (y - arraySite 𝓛 T z j) := by
    rw [gauss_sub_comm, gauss, Real.exp_le_exp]
    have : ‖arraySite 𝓛 T z j - y‖ ^ 2 ≤ d ^ 2 := by gcongr
    linarith
  have := (gauss_pos (y - arraySite 𝓛 T z j)).le
  gcongr
  exact mul_le_mul hm (hu _) hcu.le (hm₀.trans hm)
end SGF
