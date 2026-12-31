module
public import SinkhornGradientFlow.Violation.Excess
import SinkhornGradientFlow.Admissible.FactorIntervals
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The empirical law beyond the largest target observation

Manuscript, Appendix B, lines 12400–12421: (sc:empOuter), and the tail of a weighted average of self displacements. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 12406–12410**: the tail of a weighted average of self displacements -/
theorem average_tail : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (j : ℕ) (q : Fin j → PTwo ℝ) (Z : Fin j → Ω → ℝ)
    (a : Fin j → ℝ), (∀ i, HasLaw (Z i) (q i).meas Pr) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 → ∀ v : ℝ, 2 ≤ v →
      Pr.real {w | v ≤ ∑ i, a i * selfDisp (q i) (Z i w)} ≤ C * Real.exp (-v ^ 2) := by
  obtain ⟨K, K0, hK⟩ := exists_exc_selfDisp
  refine ⟨2 * K * Real.exp 2, by positivity, fun Ω _ Pr _ j q Z a hZ ha hs v hv => ?_⟩
  have v0 : 0 < v := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / v := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have uv : u * v = 1 := by rw [hu]; field_simp
  have w1 : v / 2 ≤ v - u := by nlinarith
  have w0 : 0 < v - u := by linarith
  have mX : ∀ i, AEMeasurable (fun w => selfDisp (q i) (Z i w)) Pr := fun i => (measurable_selfDisp (q i)).comp_aemeasurable (hZ i).aemeasurable
  have h1 : ENNReal.ofReal u * Pr {w | v ≤ ∑ i, a i * selfDisp (q i) (Z i w)} ≤ ∫⁻ w, ENNReal.ofReal (∑ i, a i * selfDisp (q i) (Z i w) - (v - u)) ∂Pr := by
    refine le_trans (mul_le_mul_right (measure_mono fun w hw => ?_) _)
      (mul_meas_ge_le_lintegral₀ (f := fun w => ENNReal.ofReal (∑ i, a i * selfDisp (q i) (Z i w) - (v - u))) ?_ (ENNReal.ofReal u))
    · have hw : v ≤ ∑ i, a i * selfDisp (q i) (Z i w) := hw
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact ((Finset.aemeasurable_fun_sum _ fun i _ => (mX i).const_mul _).sub_const _).ennreal_ofReal
  have h2 : ∫⁻ w, ENNReal.ofReal (∑ i, a i * selfDisp (q i) (Z i w) - (v - u)) ∂Pr ≤ ENNReal.ofReal (K * Real.exp (-(v - u) ^ 2) / (v - u)) := by
    calc _ ≤ ∫⁻ w, ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (selfDisp (q i) (Z i w) - (v - u)) ∂Pr := by
          refine lintegral_mono fun w => ?_
          have e : ∑ i, a i * selfDisp (q i) (Z i w) - (v - u) = ∑ i, a i * (selfDisp (q i) (Z i w) - (v - u)) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
          rw [e]
          refine (Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (ha i)
      _ = ∑ i, ENNReal.ofReal (a i) * ∫⁻ x, ENNReal.ofReal (selfDisp (q i) x - (v - u)) ∂(q i).meas := by
          rw [lintegral_finsetSum' _ fun i _ => (((mX i).sub_const _).ennreal_ofReal.const_mul _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have m := (measurable_selfDisp (q i)).sub_const (v - u)
          rw [lintegral_const_mul'' _ ((mX i).sub_const _).ennreal_ofReal, ← (hZ i).map_eq, lintegral_map' m.ennreal_ofReal.aemeasurable (hZ i).aemeasurable]
      _ ≤ ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (K * Real.exp (-(v - u) ^ 2) / (v - u)) := Finset.sum_le_sum fun i _ => mul_le_mul_right (hK _ _ w0) _
      _ = _ := by rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => ha i, hs, ENNReal.ofReal_one, one_mul]
  have h3 : u * Pr.real {w | v ≤ ∑ i, a i * selfDisp (q i) (Z i w)} ≤ K * Real.exp (-(v - u) ^ 2) / (v - u) := by
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans h2)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal u0.le] at this
  have h4 : Real.exp (-(v - u) ^ 2) ≤ Real.exp 2 * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
  have h5 : K * Real.exp (-(v - u) ^ 2) / (v - u) ≤ K * (Real.exp 2 * Real.exp (-v ^ 2)) / (v / 2) := by gcongr
  calc Pr.real {w | v ≤ ∑ i, a i * selfDisp (q i) (Z i w)} = v * (u * Pr.real {w | v ≤ ∑ i, a i * selfDisp (q i) (Z i w)}) := by rw [← mul_assoc, mul_comm v u, uv, one_mul]
    _ ≤ v * (K * (Real.exp 2 * Real.exp (-v ^ 2)) / (v / 2)) := mul_le_mul_of_nonneg_left (h3.trans h5) v0.le
    _ = _ := by field_simp

/-- **l. 12412–12414 and 12506**: `(1-h)^j ≤ 2 τ² (1-h)` for `j ≥ J_τ` -/
theorem pow_firstTime {τ h : ℝ} (τ0 : 0 < τ) (hh : h ∈ Icc (1 / 2 : ℝ) 1) {j : ℕ} (hj : firstTime τ ≤ j) : (1 - h) ^ j ≤ 2 * τ ^ 2 * (1 - h) := by
  have h1 : 1 / τ ^ 2 ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have j0 : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) h1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at j0)
  have a0 : 0 ≤ 1 - h := sub_nonneg.2 hh.2
  have h2 : (1 - h) ^ i ≤ (1 / 2) ^ i := pow_le_pow_left₀ a0 (by linarith [hh.1]) i
  have h3 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ (i + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := i + 1)).le
  have h4 : (1 / 2 : ℝ) ^ i ≤ 2 * τ ^ 2 := by
    have h5 : (1 : ℝ) ≤ τ ^ 2 * 2 ^ (i + 1) := by
      rw [div_le_iff₀ (by positivity)] at h1
      nlinarith [sq_nonneg τ]
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ _ := h5
      _ = _ := by rw [pow_succ]; ring
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (h2.trans h4) a0

theorem hasGaussianMoment_of_le {a C : ℝ} (ha : 0 < a) {q : Measure ℝ} (h : GaussianMomentLE a C q) : HasGaussianMoment q := by
  refine ⟨a, ha, (by fun_prop : Measurable fun x : ℝ => Real.exp (a * ‖x‖ ^ 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact h.trans_lt ENNReal.ofReal_lt_top

theorem exc_top {ν : Measure ℝ} {b : ℝ} (h : ν (Ioi b) = 0) : exc ν b = 0 := by
  rw [exc, lintegral_eq_zero_iff (by fun_prop)]
  have : ∀ᵐ x ∂ν, x ∉ Ioi b := measure_eq_zero_iff_ae_notMem.1 h
  exact this.mono fun x hx => ENNReal.ofReal_eq_zero.2 (by simp only [mem_Ioi, not_lt] at hx; linarith)

theorem real_tail_le {μ : Measure ℝ} {a d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (h : exc μ a ≤ ENNReal.ofReal y) : μ.real (Ici (a + d)) ≤ y / d := by
  have := ENNReal.toReal_le_of_le_ofReal hy ((mul_meas_le_exc μ a d).trans h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le] at this
  rw [le_div_iff₀ hd, mul_comm]; exact this

/-- summation over unit intervals: a Gaussian tail of the law gives one for the self factor, l. 12441–12446 -/
theorem factor_tail (q : PTwo ℝ) {x r t C₁ : ℝ} (hC : 0 ≤ C₁) (hr : 1 ≤ r ^ 2 * t) (h : ∀ n : ℕ, q.meas.real (Ici (x + n)) ≤ C₁ * Real.exp (-(r ^ 2 * (t + n) ^ 2))) :
    rowFactor q (Ici x) ≤ ENNReal.ofReal (√(Real.exp (1 / 2) * C₁) * (1 - Real.exp (-1))⁻¹ * Real.exp (-(r ^ 2 * t ^ 2 / 2))) := by
  have e1 : Ici x ⊆ ⋃ n : ℕ, Ico (x + n) (x + n + 1) := fun z hz => by
    have hz : x ≤ z := hz
    refine mem_iUnion.2 ⟨⌊z - x⌋₊, ?_, ?_⟩
    · linarith [Nat.floor_le (sub_nonneg.2 hz)]
    · linarith [Nat.lt_floor_add_one (z - x)]
  have ex : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  set M := √(Real.exp (1 / 2) * C₁) * Real.exp (-(r ^ 2 * t ^ 2 / 2)) with hM
  have M0 : 0 ≤ M := by positivity
  have cell (n : ℕ) : rowFactor q (Ico (x + n) (x + n + 1)) ≤ ENNReal.ofReal (M * Real.exp (-1) ^ n) := by
    have k := factor_sq_le q (measurableSet_Ico (a := x + n) (b := x + n + 1)) fun u hu z hz => by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hz.1, hz.2]
    have k1 : q.meas (Ico (x + n) (x + n + 1)) ≤ ENNReal.ofReal (C₁ * Real.exp (-(r ^ 2 * (t + n) ^ 2))) := by
      refine (measure_mono Ico_subset_Ici_self).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h n))
    have k2 : rowFactor q (Ico (x + n) (x + n + 1)) ^ 2 ≤ ENNReal.ofReal (√(Real.exp (1 / 2) * C₁) * Real.exp (-(r ^ 2 * (t + n) ^ 2 / 2))) ^ 2 := by
      refine (k.trans (mul_le_mul_right k1 _)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
      congr 1
      rw [← mul_assoc]; congr 2; push_cast; ring
    refine ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 k2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hM, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_right hr n0, mul_nonneg (sq_nonneg r) (sq_nonneg (n : ℝ))]
  calc rowFactor q (Ici x) ≤ ∑' n : ℕ, rowFactor q (Ico (x + n) (x + n + 1)) := (measure_mono e1).trans (measure_iUnion_le _)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (M * Real.exp (-1) ^ n) := tsum_le_tsum cell
    _ = ENNReal.ofReal (∑' n : ℕ, M * Real.exp (-1) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((summable_geometric_of_lt_one (Real.exp_pos _).le ex).mul_left M)).symm
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le ex, hM]; congr 1; ring

/-- the tail at one time: `H = C_*/τ`, `l = (1-h)^j`, `r = 1 - H l` -/
theorem emp_tail {c C K Cs C₁ τ H h l r : ℝ} (hc : 0 < c) (K0 : 0 < K)
    (hK : ∀ (q : PTwo ℝ) (r : ℝ), 0 < r → ∫⁻ x, ENNReal.ofReal (selfDisp q x - r) ∂q.meas ≤ ENNReal.ofReal (K * Real.exp (-r ^ 2) / r)) (cCs : c * Cs = c + 1)
    (cCs2 : 1 ≤ c * Cs ^ 2) (hC₁ : C₁ = max C 0 + 2 * K * Real.exp 2) (τ0 : 0 < τ) (H0 : 0 < H) (Hτ : H * τ = Cs) {q₀ ν : PTwo ℝ} {b : ℝ}
    (hq : GaussianMomentLE (c * τ ^ 2) C q₀.meas) (hν : HasGaussianMoment ν.meas) (hb : 0 ≤ b) (htop : ν.meas (Ioi b) = 0) (hh : h ∈ Icc (1 / 2 : ℝ) 1) {j : ℕ}
    (hl : l = (1 - h) ^ j) (l0 : 0 ≤ l) (l2 : l ≤ τ) (hr : r = 1 - H * l) (r0 : 31 / 32 ≤ r) (r1 : r ≤ 1) {t : ℝ} (ht : 4 ≤ t) :
    (orbit ν q₀ h j).meas.real (Ici (b + t)) ≤ C₁ * Real.exp (-(r ^ 2 * t ^ 2)) := by
  have m0 : 0 ≤ max C 0 := le_max_right _ _
  have C10 : 0 < C₁ := by rw [hC₁]; positivity
  have t0 : 0 < t := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / t := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have ut : u * t = 1 := by rw [hu]; field_simp
  have s1 : t / 2 ≤ r * t - u := by nlinarith
  have s0 : 0 < r * t - u := by linarith
  have E := exc_orbit hK hν q₀ (h := h) ⟨by linarith [hh.1], hh.2⟩ (H * t) b s0 j
  rw [← hl, exc_top htop, zero_add] at E
  have g1 := exc_gauss (a := c * τ ^ 2) (by positivity) (mul_pos H0 t0) hq
  have g2 : Real.exp (-(c * τ ^ 2 * (H * t) ^ 2)) ≤ Real.exp (-(r ^ 2 * t ^ 2)) := by
    have e : c * τ ^ 2 * (H * t) ^ 2 = c * Cs ^ 2 * t ^ 2 := by rw [← Hτ]; ring
    rw [e]
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)))
    nlinarith
  have g3 : Real.exp (-(r * t - u) ^ 2) ≤ Real.exp 2 * Real.exp (-(r ^ 2 * t ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (r * t - u) ^ 2 = r ^ 2 * t ^ 2 - 2 * r * (u * t) + u ^ 2 := by ring
    rw [this, ut]; nlinarith [sq_nonneg u]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(r ^ 2 * t ^ 2)) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  rw [← hX] at g2 g3 ⊢
  have g4 : l * (max C 0 * Real.exp (-(c * τ ^ 2 * (H * t) ^ 2)) / (2 * (c * τ ^ 2) * (H * t))) ≤ max C 0 * X * u := by
    have e : l * (max C 0 * Real.exp (-(c * τ ^ 2 * (H * t) ^ 2)) / (2 * (c * τ ^ 2) * (H * t))) = max C 0 * Real.exp (-(c * τ ^ 2 * (H * t) ^ 2)) * (l / (2 * (c * τ ^ 2) * (H * t))) := by ring
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_left g2 m0) ?_ (by positivity) (by positivity)
    have e2 : 2 * (c * τ ^ 2) * (H * t) = 2 * (c * Cs) * τ * t := by rw [← Hτ]; ring
    rw [e2, cCs, div_le_iff₀ (by positivity)]
    have : u * (2 * (c + 1) * τ * t) = 2 * (c + 1) * τ * (u * t) := by ring
    rw [this, ut]
    nlinarith [mul_pos hc τ0]
  have g5 : K * Real.exp (-(r * t - u) ^ 2) / (r * t - u) ≤ 2 * K * Real.exp 2 * X * u := by
    calc _ ≤ K * (Real.exp 2 * X) / (t / 2) := by gcongr
      _ = _ := by rw [hu]; field_simp
  have E2 : exc (orbit ν q₀ h j).meas (l * (H * t) + (1 - l) * (b + (r * t - u))) ≤ ENNReal.ofReal (C₁ * X * u) := by
    refine E.trans ?_
    calc _ ≤ ENNReal.ofReal l * ENNReal.ofReal (max C 0 * Real.exp (-(c * τ ^ 2 * (H * t) ^ 2)) / (2 * (c * τ ^ 2) * (H * t))) + 1 * ENNReal.ofReal (K * Real.exp (-(r * t - u) ^ 2) / (r * t - u)) := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (by linarith)
      _ ≤ ENNReal.ofReal (max C 0 * X * u) + ENNReal.ofReal (2 * K * Real.exp 2 * X * u) := by
          rw [one_mul, ← ENNReal.ofReal_mul l0]
          exact add_le_add (ENNReal.ofReal_le_ofReal g4) (ENNReal.ofReal_le_ofReal g5)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), hC₁]; congr 1; ring
  have lev : l * (H * t) + (1 - l) * (b + (r * t - u)) + u ≤ b + t := by
    have : l * (H * t) + (1 - l) * (b + (r * t - u)) + u = b + t - l * (b + (r * t - u)) := by rw [hr]; ring
    rw [this]
    nlinarith [mul_nonneg l0 (add_nonneg hb s0.le)]
  calc _ ≤ (orbit ν q₀ h j).meas.real (Ici (l * (H * t) + (1 - l) * (b + (r * t - u)) + u)) := measureReal_mono (Ici_subset_Ici.2 lev)
    _ ≤ C₁ * X * u / u := real_tail_le u0 (by positivity) E2
    _ = _ := by field_simp

/-- **l. 12400–12421, (sc:empOuter)**, for every step in `[1/2, 1]` and every target law that lies below `b ≥ 0`. `H = H_* = C_*/τ` -/
theorem emp_outer {c C : ℝ} (hc : 0 < c) : ∃ Cs C' : ℝ, 0 < Cs ∧ 0 < C' ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (q₀ ν : PTwo ℝ) (b : ℝ),
    GaussianMomentLE (c * τ ^ 2) C q₀.meas → HasGaussianMoment ν.meas → 0 ≤ b → ν.meas (Ioi b) = 0 → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
      Cs / τ * (1 - h) ^ j ≤ (1 - h) / 16 ∧ ∀ t : ℝ, 4 ≤ t →
        (orbit ν q₀ h j).meas.real (Ici (b + t)) ≤ C' * Real.exp (-((1 - Cs / τ * (1 - h) ^ j) ^ 2 * t ^ 2)) ∧
        rowFactor (orbit ν q₀ h j) (Ici (b + t)) ≤ ENNReal.ofReal (C' * Real.exp (-((1 - Cs / τ * (1 - h) ^ j) ^ 2 * t ^ 2 / 2))) := by
  obtain ⟨K, K0, hK⟩ := exists_exc_selfDisp
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = 1 + 1 / c := ⟨_, rfl⟩
  have Cs1 : 1 ≤ Cs := by rw [hCs]; have : 0 < 1 / c := by positivity
                          linarith
  have Cs0 : 0 < Cs := by linarith
  have cCs : c * Cs = c + 1 := by rw [hCs]; field_simp
  have cCs2 : 1 ≤ c * Cs ^ 2 := by nlinarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C 0 + 2 * K * Real.exp 2 := ⟨_, rfl⟩
  have m0 : 0 ≤ max C 0 := le_max_right _ _
  have C10 : 0 < C₁ := by rw [hC₁]; positivity
  have ex : 0 < (1 - Real.exp (-1))⁻¹ := inv_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num)))
  refine ⟨Cs, C₁ + √(Real.exp (1 / 2) * C₁) * (1 - Real.exp (-1))⁻¹, Cs0, by positivity, min 1 (1 / (32 * Cs)), by positivity, fun τ τ0 hτ q₀ ν b hq hν hb htop h hh j hj => ?_⟩
  have τ1 : τ ≤ 1 := hτ.trans (min_le_left _ _)
  have τ2 : Cs * τ ≤ 1 / 32 := by
    have := (le_div_iff₀ (by positivity)).1 (hτ.trans (min_le_right _ _))
    linarith
  have a0 : 0 ≤ 1 - h := sub_nonneg.2 hh.2
  have hlam := pow_firstTime τ0 hh hj
  obtain ⟨l, hl⟩ : ∃ l, l = (1 - h) ^ j := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; positivity
  rw [← hl] at hlam ⊢
  obtain ⟨H, hH⟩ : ∃ H, H = Cs / τ := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; positivity
  have Hτ : H * τ = Cs := by rw [hH]; field_simp
  have Hl : H * l ≤ (1 - h) / 16 := by
    calc H * l ≤ H * (2 * τ ^ 2 * (1 - h)) := mul_le_mul_of_nonneg_left hlam H0.le
      _ = 2 * (Cs * τ) * (1 - h) := by rw [← Hτ]; ring
      _ ≤ _ := by nlinarith
  rw [← hH]
  refine ⟨Hl, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - H * l := ⟨_, rfl⟩
  rw [← hr]
  have r1 : r ≤ 1 := by rw [hr]; linarith [mul_nonneg H0.le l0]
  have r0 : 31 / 32 ≤ r := by rw [hr]; linarith [hh.1]
  have l2 : l ≤ τ := by
    have h1 : 2 * τ ^ 2 * (1 - h) ≤ 2 * τ ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hh.1]) (by positivity)
    nlinarith
  have tail := fun t ht => emp_tail (t := t) hc K0 hK cCs cCs2 hC₁ τ0 H0 Hτ hq hν hb htop hh hl l0 l2 hr r0 r1 ht
  refine fun t ht => ⟨(tail t ht).trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith [mul_nonneg (Real.sqrt_nonneg (Real.exp (1 / 2) * C₁)) ex.le]
  · refine (factor_tail _ C10.le (r := r) (t := t) (by nlinarith) fun n => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [add_assoc]; exact tail (t + n) (by linarith [n.cast_nonneg (α := ℝ)])
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end RankData
end SGF
