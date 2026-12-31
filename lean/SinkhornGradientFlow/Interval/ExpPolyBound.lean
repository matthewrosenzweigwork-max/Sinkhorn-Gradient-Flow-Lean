module
public import SinkhornGradientFlow.Interval.FeketePoints
import SinkhornGradientFlow.Determinants.ZeroCount
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # A derivative estimate independent of the sites

(sc:eq:det-aux) and (sc:eq:det-deriv), manuscript lines 11736-11780. -/

public section
open MeasureTheory Set Polynomial
namespace SGF

/-- the integral of `|H' + b H|` over an interval with at most `m` interior zeros -/
theorem integral_abs_le_of_zeros {H H' b : ℝ → ℝ} (hH : ∀ y, HasDerivAt H (H' y) y) (hH' : Continuous H') (hb : Continuous b) {S : ℝ}
    (m : ℕ) : ∀ {α β : ℝ}, α ≤ β → (∀ y ∈ Icc α β, |H y| ≤ S) → {y ∈ Ioo α β | H' y + b y * H y = 0}.Finite →
      {y ∈ Ioo α β | H' y + b y * H y = 0}.ncard ≤ m →
      ∫ y in α..β, |H' y + b y * H y| ≤ (2 * (m + 1) + ∫ y in α..β, |b y|) * S := by
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun y => (hH y).continuousAt
  have hF : Continuous fun y => H' y + b y * H y := hH'.add (hb.mul hHc)
  -- no interior zero
  have h0 {α β : ℝ} (hαβ : α ≤ β) (hS : ∀ y ∈ Icc α β, |H y| ≤ S) (hz : ∀ y ∈ Ioo α β, H' y + b y * H y ≠ 0) :
      ∫ y in α..β, |H' y + b y * H y| ≤ (2 + ∫ y in α..β, |b y|) * S := by
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS α ⟨le_rfl, hαβ⟩)
    have h1 : ∫ y in α..β, |H' y + b y * H y| = |∫ y in α..β, (H' y + b y * H y)| := by
      have hsgn : (∀ y ∈ Ioo α β, 0 ≤ H' y + b y * H y) ∨ ∀ y ∈ Ioo α β, H' y + b y * H y ≤ 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨y₁, h1, h1'⟩, y₂, h2, h2'⟩ := hcon
        obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value h1 h2 hF.continuousOn ⟨h1'.le, h2'.le⟩
        exact hz y hy hy0
      rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      rcases hsgn with h | h
      · rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo h)]
        exact setIntegral_congr_fun measurableSet_Ioo fun y hy => abs_of_nonneg (h y hy)
      · rw [abs_of_nonpos (setIntegral_nonpos measurableSet_Ioo h), ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioo fun y hy => abs_of_nonpos (h y hy)
    have h2 : ∫ y in α..β, (H' y + b y * H y) = H β - H α + ∫ y in α..β, b y * H y := by
      have hi : IntervalIntegrable (fun y => b y * H y) volume α β := (hb.mul hHc).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hH'.intervalIntegrable _ _) hi,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hH y) (hH'.intervalIntegrable _ _)]
    have h3 : |∫ y in α..β, b y * H y| ≤ (∫ y in α..β, |b y|) * S := by
      refine (intervalIntegral.abs_integral_le_integral_abs hαβ).trans ?_
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hαβ ((hb.mul hHc).abs.intervalIntegrable _ _)
        ((hb.abs.mul continuous_const).intervalIntegrable _ _) fun y hy => ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS y hy) (abs_nonneg _)
    rw [h1, h2]
    have h4 := hS α ⟨le_rfl, hαβ⟩
    have h5 := hS β ⟨hαβ, le_rfl⟩
    calc _ ≤ |H β| + |H α| + |∫ y in α..β, b y * H y| := (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ S + S + (∫ y in α..β, |b y|) * S := by gcongr
      _ = _ := by ring
  have hbi (α β : ℝ) : IntervalIntegrable (fun y => |b y|) volume α β := hb.abs.intervalIntegrable _ _
  induction m with
  | zero =>
    intro α β hαβ hS hfin hcard
    have he := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
    have := h0 hαβ hS fun y hy h => (he ▸ (show y ∈ {y ∈ Ioo α β | H' y + b y * H y = 0} from ⟨hy, h⟩) : y ∈ (∅ : Set ℝ))
    simpa using this
  | succ m ih =>
    intro α β hαβ hS hfin hcard
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS α ⟨le_rfl, hαβ⟩)
    by_cases hne : {y ∈ Ioo α β | H' y + b y * H y = 0}.Nonempty
    · obtain ⟨c, hc, hmin⟩ := hfin.exists_minimal hne
      have hmin' (y : ℝ) (hy : y ∈ {y ∈ Ioo α β | H' y + b y * H y = 0}) : c ≤ y := by
        rcases le_total c y with h | h
        · exact h
        · exact hmin hy h
      have hsub : {y ∈ Ioo c β | H' y + b y * H y = 0} ⊆ {y ∈ Ioo α β | H' y + b y * H y = 0} \ {c} :=
        fun y hy => ⟨⟨⟨hc.1.1.trans hy.1.1, hy.1.2⟩, hy.2⟩, hy.1.1.ne'⟩
      have h1 := h0 hc.1.1.le (fun y hy => hS y ⟨hy.1, hy.2.trans hc.1.2.le⟩) fun y hy h =>
        (hmin' y ⟨⟨hy.1, hy.2.trans hc.1.2⟩, h⟩).not_gt hy.2
      have h2 := ih hc.1.2.le (fun y hy => hS y ⟨hc.1.1.le.trans hy.1, hy.2⟩) ((hfin.subset diff_subset).subset hsub) (by
        have := Set.ncard_le_ncard hsub (hfin.subset diff_subset)
        rw [Set.ncard_diff_singleton_of_mem hc] at this
        lia)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hF.abs.intervalIntegrable α c) (hF.abs.intervalIntegrable c β),
        ← intervalIntegral.integral_add_adjacent_intervals (hbi α c) (hbi c β)]
      push_cast
      calc _ ≤ _ := add_le_add h1 h2
        _ = _ := by ring
    · have h1 := h0 hαβ hS fun y hy h => hne ⟨y, hy, h⟩
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hS0)
      push_cast
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith

/-- **(sc:eq:det-deriv)**: for `e^{y²/2} (H' + b H) = ∑ p_i(y) e^{λ_i y}` with `∑ (1 + deg p_i) ≤ n` and `|b(y)| ≤ K (1 + |y|)`,
`|(H' + b H)(y₀)| ≤ e (2 + 3 K) L n² sup_{|y - y₀| ≤ 1/L} |H|`, for `L ≥ 2`, `|y₀| ≤ L - 1` -/
theorem abs_deriv_add_le {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} {l : ι → ℝ} (hl : Set.InjOn l s) {d : ι → ℕ}
    (hp : ∀ i ∈ s, p i = 0 ∨ (p i).natDegree < d i) {n : ℕ} (hn : ∑ i ∈ s, d i ≤ n)
    {H H' b : ℝ → ℝ} (hH : ∀ y, HasDerivAt H (H' y) y) (hH' : Continuous H') (hb : Continuous b) {K : ℝ} (hK : ∀ y, |b y| ≤ K * (1 + |y|))
    (hP : ∀ y, Real.exp (y ^ 2 / 2) * (H' y + b y * H y) = ∑ i ∈ s, (p i).eval y * Real.exp (l i * y))
    {L : ℝ} (hL : 2 ≤ L) {y₀ : ℝ} (hy₀ : |y₀| ≤ L - 1) {S : ℝ} (hS : ∀ y, |y - y₀| ≤ 1 / L → |H y| ≤ S) :
    |H' y₀ + b y₀ * H y₀| ≤ Real.exp 1 * (2 + 3 * K) * L * n ^ 2 * S := by
  classical
  have hL0 : 0 < L := by linarith
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0); simpa using this
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS y₀ (by rw [sub_self, abs_zero]; positivity))
  set F : ℝ → ℝ := fun y => H' y + b y * H y with hF
  set P : ℝ → ℝ := fun y => ∑ i ∈ s, (p i).eval y * Real.exp (l i * y) with hPdef
  have hPc : Continuous P := by
    refine continuous_finsetSum _ fun i _ => ?_
    have := Polynomial.continuous (p i)
    fun_prop
  have hFP (y : ℝ) : F y = Real.exp (-(y ^ 2 / 2)) * P y := by
    rw [hPdef]; simp only; rw [← hP y, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hFc : Continuous F := by rw [show F = _ from funext hFP]; fun_prop
  by_cases hall : ∀ i ∈ s, p i = 0
  · have : F y₀ = 0 := by
      rw [hFP, hPdef]; simp only
      rw [Finset.sum_eq_zero fun i hi => by rw [hall i hi]; simp, mul_zero]
    change |F y₀| ≤ _
    rw [this, abs_zero]; positivity
  -- the number of zeros
  have hzero (Z : Finset ℝ) (hZ : ∀ x ∈ Z, F x = 0) : Z.card < n := by
    by_contra hcon
    refine hall (expPoly_eq_zero hl hp (Z := Z) (μ := fun _ => 1) (by simp; lia) fun x hx j hj => ?_)
    obtain rfl : j = 0 := by lia
    have h1 := hZ x hx
    rw [hFP] at h1
    rw [iteratedDeriv_zero]
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  have hn1 : 1 ≤ n := (Nat.zero_le _).trans_lt (hzero ∅ (by simp))
  set δ := 1 / L with hδ
  have hδ0 : 0 < δ := by positivity
  have hδL : L * δ = 1 := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hL0]; linarith
  -- the pointwise estimate
  have h1 : δ * |P y₀| ≤ n * ∫ y in (y₀ - δ)..(y₀ + δ), |P y| := by
    let κ := (i : s) × Fin (d i)
    have hcard : Fintype.card κ ≤ n := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort s d]; exact hn
    refine (mul_abs_le_integral hPc (κ := κ) (fun k u => u ^ (k.2 : ℕ) * Real.exp (l k.1 * u)) (fun k => by fun_prop) (fun v => ?_) y₀ hδ0.le).trans ?_
    · refine ⟨fun k => ((p k.1).comp (X - C v)).coeff k.2 * Real.exp (-(l k.1 * v)), fun u => ?_⟩
      rw [Fintype.sum_sigma, hPdef]
      simp only
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (p i).eval (u - v) = ∑ r : Fin (d i), ((p i).comp (X - C v)).coeff r * u ^ (r : ℕ) := by
        have h3 : (p i).eval (u - v) = ((p i).comp (X - C v)).eval u := by simp
        rw [h3]
        rcases hp i i.2 with h | h
        · simp [h]
        · rw [Polynomial.eval_eq_sum_range' (n := d i) (by rw [natDegree_comp, natDegree_X_sub_C, mul_one]; exact h),
            Finset.sum_range]
      rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show l i * (u - v) = -(l i * v) + l i * u by ring, Real.exp_add]; ring
    · have : 0 ≤ ∫ y in (y₀ - δ)..(y₀ + δ), |P y| := intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
      gcongr
  have hy1 := abs_le.1 hy₀
  -- the Gaussian factor varies by at most `e`
  have h2 : ∫ y in (y₀ - δ)..(y₀ + δ), |P y| ≤ Real.exp (y₀ ^ 2 / 2 + 1) * ∫ y in (y₀ - δ)..(y₀ + δ), |F y| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hPc.abs.intervalIntegrable _ _) ((hFc.abs.const_mul _).intervalIntegrable _ _)
      fun y hy => ?_
    have e : P y = Real.exp (y ^ 2 / 2) * F y := by rw [hFP, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have h3 : |y - y₀| ≤ δ := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h4 : |y + y₀| ≤ 2 * L := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h5 : (y - y₀) * (y + y₀) ≤ δ * (2 * L) := by
      calc _ ≤ |y - y₀| * |y + y₀| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ _ := by gcongr
    linarith
  have h3 : ∫ y in (y₀ - δ)..(y₀ + δ), |F y| ≤ (2 * n + 3 * K) * S := by
    have hfin : {y ∈ Ioo (y₀ - δ) (y₀ + δ) | F y = 0}.Finite := by
      by_contra hinf
      obtain ⟨T, hT, hTn⟩ := Set.Infinite.exists_subset_card_eq hinf n
      exact (hzero T fun x hx => (hT hx).2).ne hTn
    have hcard : {y ∈ Ioo (y₀ - δ) (y₀ + δ) | F y = 0}.ncard ≤ n - 1 := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      have := hzero hfin.toFinset fun x hx => ((hfin.mem_toFinset).1 hx).2
      lia
    refine (integral_abs_le_of_zeros hH hH' hb (n - 1) (by linarith) (fun y hy => hS y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)) hfin hcard).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hS0
    have h4 : ∫ y in (y₀ - δ)..(y₀ + δ), |b y| ≤ ∫ _y in (y₀ - δ)..(y₀ + δ), K * (1 + L) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hb.abs.intervalIntegrable _ _) intervalIntegrable_const fun y hy => (hK y).trans ?_
      have : |y| ≤ L := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      gcongr
    rw [intervalIntegral.integral_const, smul_eq_mul] at h4
    have h5 : (y₀ + δ - (y₀ - δ)) * (K * (1 + L)) = 2 * K * δ + 2 * K * (L * δ) := by ring
    rw [h5, hδL] at h4
    have h6 : K * δ ≤ K / 2 := by
      have : δ ≤ 1 / 2 := by rw [hδ]; exact one_div_le_one_div_of_le two_pos hL
      nlinarith
    have h7 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn1
    rw [h7]
    linarith
  -- conclusion
  have h4 : δ * |P y₀| ≤ n * (Real.exp (y₀ ^ 2 / 2 + 1) * ((2 * n + 3 * K) * S)) :=
    h1.trans (by gcongr; exact h2.trans (by gcongr))
  have h5 : |P y₀| ≤ L * (n * (Real.exp (y₀ ^ 2 / 2 + 1) * ((2 * n + 3 * K) * S))) := by
    calc |P y₀| = L * (δ * |P y₀|) := by rw [← mul_assoc, hδL, one_mul]
      _ ≤ _ := by gcongr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  change |F y₀| ≤ _
  rw [hFP, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (-(y₀ ^ 2 / 2)) * (L * (n * (Real.exp (y₀ ^ 2 / 2 + 1) * ((2 * n + 3 * K) * S)))) := by gcongr
    _ = (Real.exp (-(y₀ ^ 2 / 2)) * Real.exp (y₀ ^ 2 / 2 + 1)) * (L * n * ((2 * n + 3 * K) * S)) := by ring
    _ = Real.exp 1 * (L * n * ((2 * n + 3 * K) * S)) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 1 * (L * n * ((2 * n + 3 * K * n) * S)) := by
        have : 3 * K ≤ 3 * K * n := le_mul_of_one_le_right (by positivity) hn'
        gcongr
    _ = _ := by ring

end SGF
