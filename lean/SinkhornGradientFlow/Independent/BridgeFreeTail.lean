module
public import SinkhornGradientFlow.Independent.Coalescing
public import SinkhornGradientFlow.Independent.Endpoint

/-! # The tails of the ordered free bridges

N246, (sc:free) (manuscript l. 11468–11487 and 11530–11537) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Real Polynomial Filter Topology Set SGF
open scoped ENNReal NNReal Nat unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

theorem tiltedLaw_zero {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    tiltedLaw (fun _ _ => 0) 0 X Y = orderedLaw X Y := by
  obtain ⟨-, pos, -⟩ := karlin_mcgregor isBridgePotential_zero hX hY
  have : IsProbabilityMeasure (orderedLaw X Y) := cond_isProbabilityMeasure pos.ne'
  simp [tiltedLaw]

/-- the comparison with lists that merge at `b` -/
theorem orderedLaw_le_limitLaw {X Y : Fin l → ℝ} {τ : I} (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) (b : ℝ)
    (S : Set (Fin l → C(I, ℝ))) (A : Set (Fin l → ℝ)) (mA : MeasurableSet A)
    (le : ∀ᶠ d : ℝ in 𝓝[>] 0, orderedLaw X Y S ≤ orderedLaw (fun i : Fin l => b + d * (i : ℕ))
      (fun i : Fin l => b + d * (i : ℕ)) {w | (fun i => (pathAt (fun i : Fin l => b + d * (i : ℕ))
        (fun i : Fin l => b + d * (i : ℕ)) w τ i - b) / √((τ : ℝ) * (1 - τ))) ∈ A}) :
    orderedLaw X Y S ≤ limitLaw l A := by
  have h := (coalescing_limit l hτ b).2.2 A mA
  have z : Tendsto (fun d : ℝ => fun i : Fin l => b + d * (i : ℕ)) (𝓝[>] 0)
      (𝓝[{Y | StrictMono Y}] fun _ => b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun d hd i j hij => ?_⟩
    · have t : Tendsto (fun d : ℝ => fun i : Fin l => b + d * (i : ℕ)) (𝓝 0)
          (𝓝 fun i : Fin l => b + 0 * (i : ℕ)) := Continuous.tendsto (by fun_prop) 0
      simp only [zero_mul, add_zero] at t
      exact t.mono_left nhdsWithin_le_nhds
    · have d0 : (0 : ℝ) < d := hd
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      have := mul_lt_mul_of_pos_left this d0
      linarith
  exact ge_of_tendsto (h.comp (z.prodMk z)) le

/-- **N246, (sc:free)**, the first inequality -/
theorem free_tail_le (l : ℕ) (X Y : Fin l → ℝ) (L : ℝ) (hL : 2 ≤ L) (hX : StrictMono X) (hY : StrictMono Y)
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (τ : I) (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) (r : ℝ) (hr : 0 ≤ r) :
    orderedLaw X Y {w | ∃ i, L + 1 + r < |pathAt X Y w τ i|} ≤ ∑ i, limitLaw l {w | r < |w i|} := by
  have τ0 := hτ.1
  have τ1' : 0 < 1 - (τ : ℝ) := sub_pos.2 hτ.2
  set s : ℝ := √((τ : ℝ) * (1 - τ)) with hs
  have s0 : 0 < s := sqrt_pos.2 (mul_pos τ0 τ1')
  have s1 : s ≤ 1 := sqrt_le_one.2 ((mul_le_of_le_one_left τ1'.le hτ.2.le).trans (by linarith))
  have rs : r ≤ r / s := le_div_self hr s0 s1
  have mU (c : ℝ) : MeasurableSet {w : Fin l → ℝ | ∃ i, c < w i} := by
    rw [ofPred_exists]
    exact .iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have mV (c : ℝ) : MeasurableSet {w : Fin l → ℝ | ∃ i, w i < c} := by
    rw [ofPred_exists]
    exact .iUnion fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  -- lists that merge at `b`, on the right side of `X` and `Y`
  set Z : ℝ → ℝ → Fin l → ℝ := fun b d i => b + d * (i : ℕ) with hZ
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d * l ≤ 1 := by
    have t : Tendsto (fun d : ℝ => d * l) (𝓝 0) (𝓝 (0 * l)) := tendsto_id.mul_const _
    rw [zero_mul] at t
    exact eventually_mem_nhdsWithin.and ((t.eventually_le_const one_pos).filter_mono nhdsWithin_le_nhds)
  have mono (b d : ℝ) (d0 : 0 < d) : StrictMono (Z b d) := fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have := mul_lt_mul_of_pos_left this d0
    simp only [hZ]
    linarith
  have upper : orderedLaw X Y {w | ∃ i, L + 1 + r < pathAt X Y w τ i} ≤ limitLaw l {w | ∃ i, r < w i} := by
    refine le_trans (orderedLaw_le_limitLaw hτ (L + 1) _ {w | ∃ i, r / s < w i} (mU _) (small.mono fun d hd => ?_))
      (measure_mono fun w ⟨i, hi⟩ => ⟨i, rs.trans_lt hi⟩)
    have m := mono (L + 1) d hd.1
    have le (U : Fin l → ℝ) (bU : ∀ i, |U i| ≤ L) : U ≤ Z (L + 1) d := fun i => by
      have h1 := (abs_le.1 (bU i)).2
      have h2 : 0 ≤ d * ((i : ℕ) : ℝ) := mul_nonneg hd.1.le (Nat.cast_nonneg _)
      simp only [hZ]
      linarith
    have c := (endpoint_comparison isBridgePotential_zero hX hY m m (le X bX) (le Y bY)
      (left_mem_Icc.2 zero_le_one) τ (L + 1 + r)).1
    rw [tiltedLaw_zero hX hY, tiltedLaw_zero m m] at c
    refine c.trans (le_of_eq (congrArg _ (Set.ext fun w => exists_congr fun i => ?_)))
    change _ < pathAt (Z (L + 1) d) (Z (L + 1) d) w τ i ↔ r / s < (pathAt (Z (L + 1) d) (Z (L + 1) d) w τ i - (L + 1)) / s
    rw [div_lt_div_iff_of_pos_right s0, lt_sub_iff_add_lt']
  have lower : orderedLaw X Y {w | ∃ i, pathAt X Y w τ i < -(L + 1 + r)} ≤ limitLaw l {w | ∃ i, w i < -r} := by
    refine le_trans (orderedLaw_le_limitLaw hτ (-(L + 1)) _ {w | ∃ i, w i < -(r / s)} (mV _)
      (small.mono fun d hd => ?_)) (measure_mono fun w ⟨i, hi⟩ => ⟨i, hi.trans_le (neg_le_neg rs)⟩)
    have m := mono (-(L + 1)) d hd.1
    have le (U : Fin l → ℝ) (bU : ∀ i, |U i| ≤ L) : Z (-(L + 1)) d ≤ U := fun i => by
      have h1 := (abs_le.1 (bU i)).1
      have h2 : d * ((i : ℕ) : ℝ) ≤ d * l := mul_le_mul_of_nonneg_left (by exact_mod_cast i.2.le) hd.1.le
      have := hd.2
      simp only [hZ]
      linarith
    have c := (endpoint_comparison isBridgePotential_zero m m hX hY (le X bX) (le Y bY)
      (left_mem_Icc.2 zero_le_one) τ (-(L + 1 + r))).2
    rw [tiltedLaw_zero hX hY, tiltedLaw_zero m m] at c
    refine c.trans (le_of_eq (congrArg _ (Set.ext fun w => exists_congr fun i => ?_)))
    change pathAt (Z (-(L + 1)) d) (Z (-(L + 1)) d) w τ i < _ ↔
      (pathAt (Z (-(L + 1)) d) (Z (-(L + 1)) d) w τ i - -(L + 1)) / s < -(r / s)
    rw [← neg_div, div_lt_div_iff_of_pos_right s0, sub_lt_iff_lt_add, neg_add (L + 1), add_comm (-r)]
  have split : {w : Fin l → C(I, ℝ) | ∃ i, L + 1 + r < |pathAt X Y w τ i|} ⊆
      {w | ∃ i, L + 1 + r < pathAt X Y w τ i} ∪ {w | ∃ i, pathAt X Y w τ i < -(L + 1 + r)} := by
    rintro w ⟨i, hi⟩
    rcases lt_abs.1 hi with h | h
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, lt_neg_of_lt_neg h⟩
  refine (measure_mono split).trans ((measure_union_le _ _).trans ((add_le_add upper lower).trans ?_))
  have mW (i : Fin l) : MeasurableSet {w : Fin l → ℝ | r < |w i|} :=
    measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have mI (i : Fin l) : Measurable ({w : Fin l → ℝ | r < |w i|}.indicator (1 : (Fin l → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator (mW i)
  have mIU : Measurable ({w : Fin l → ℝ | ∃ i, r < w i}.indicator (1 : (Fin l → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator (mU r)
  simp only [← lintegral_indicator_one (mU _), ← lintegral_indicator_one (mV _), ← lintegral_indicator_one (mW _)]
  rw [← lintegral_add_left mIU, ← lintegral_finsetSum _ fun i _ => mI i]
  refine lintegral_mono fun w => ?_
  have one (i : Fin l) (h : r < |w i|) :
      {w : Fin l → ℝ | r < |w i|}.indicator (1 : (Fin l → ℝ) → ℝ≥0∞) w = 1 :=
    indicator_of_mem (show w ∈ {w : Fin l → ℝ | r < |w i|} from h) _
  by_cases u : ∃ i, r < w i
  · obtain ⟨i, hi⟩ := u
    have hi' : r < |w i| := hi.trans_le (le_abs_self _)
    by_cases v : ∃ j, w j < -r
    · obtain ⟨j, hj⟩ := v
      have hj' : r < |w j| := (lt_neg_of_lt_neg hj).trans_le (neg_le_abs _)
      have ne : i ≠ j := fun e => by
        rw [e] at hi
        linarith
      rw [indicator_of_mem (show w ∈ {w : Fin l → ℝ | ∃ i, r < w i} from ⟨i, hi⟩),
        indicator_of_mem (show w ∈ {w : Fin l → ℝ | ∃ i, w i < -r} from ⟨j, hj⟩), Pi.one_apply]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset
        (f := fun k => {w : Fin l → ℝ | r < |w k|}.indicator (1 : (Fin l → ℝ) → ℝ≥0∞) w) (Finset.subset_univ {i, j}))
      rw [Finset.sum_pair ne]
      exact le_of_eq (congrArg₂ (· + ·) (one i hi').symm (one j hj').symm)
    · rw [indicator_of_mem (show w ∈ {w : Fin l → ℝ | ∃ i, r < w i} from ⟨i, hi⟩),
        indicator_of_notMem (show w ∉ {w : Fin l → ℝ | ∃ i, w i < -r} from v), add_zero, Pi.one_apply,
        ← one i hi']
      exact Finset.single_le_sum (f := fun i => {w : Fin l → ℝ | r < |w i|}.indicator (1 : (Fin l → ℝ) → ℝ≥0∞) w)
        (fun _ _ => zero_le) (Finset.mem_univ i)
  · rw [indicator_of_notMem (show w ∉ {w : Fin l → ℝ | ∃ i, r < w i} from u), zero_add]
    by_cases v : ∃ j, w j < -r
    · obtain ⟨j, hj⟩ := v
      have hj' : r < |w j| := (lt_neg_of_lt_neg hj).trans_le (neg_le_abs _)
      rw [indicator_of_mem (show w ∈ {w : Fin l → ℝ | ∃ i, w i < -r} from ⟨j, hj⟩), Pi.one_apply, ← one j hj']
      exact Finset.single_le_sum (f := fun i => {w : Fin l → ℝ | r < |w i|}.indicator (1 : (Fin l → ℝ) → ℝ≥0∞) w)
        (fun _ _ => zero_le) (Finset.mem_univ j)
    · rw [indicator_of_notMem (show w ∉ {w : Fin l → ℝ | ∃ i, w i < -r} from v)]
      exact zero_le

/-- **N246, (sc:free)**, the second inequality -/
theorem sum_limitLaw_le (l : ℕ) (r : ℝ) (hr : 0 ≤ r) : ∑ i, limitLaw l {w | r < |w i|} ≤
    ENNReal.ofReal (√2 * Real.exp (-r ^ 2 / 4) * ∑ j ∈ Finset.range l, (4 : ℝ) ^ j) := by
  set f : ℝ → ℝ≥0∞ := {x : ℝ | r < |x|}.indicator 1 with hf
  have mS : MeasurableSet {x : ℝ | r < |x|} := measurableSet_lt measurable_const measurable_id.abs
  have mf : Measurable f := measurable_const.indicator mS
  have e : ∑ i, limitLaw l {w | r < |w i|} = ∫⁻ w, ∑ i, f (w i) ∂limitLaw l := by
    have m (i : Fin l) : Measurable fun w : Fin l → ℝ => f (w i) := mf.comp (measurable_pi_apply i)
    rw [lintegral_finsetSum _ fun i _ => m i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have mW : MeasurableSet {w : Fin l → ℝ | r < |w i|} :=
      measurableSet_lt measurable_const (measurable_pi_apply i).abs
    rw [← lintegral_indicator_one mW]
    rfl
  obtain ⟨h1, h2⟩ := hermite_density l
  rw [e, h1 f mf]
  have each (j : ℕ) : ∫⁻ w, f w * ENNReal.ofReal ((aeval w (hermite j) : ℝ) ^ 2 / j !) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (√2 * Real.exp (-r ^ 2 / 4) * 4 ^ j) := by
    have fj : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    set c : ℝ := Real.exp (-r ^ 2 / 4) / j ! with hc
    have c0 : 0 ≤ c := div_nonneg (exp_pos _).le fj.le
    have pt (w : ℝ) : f w * ENNReal.ofReal ((aeval w (hermite j) : ℝ) ^ 2 / j !) ≤
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_mul c0, hf]
      by_cases hw : w ∈ {x : ℝ | r < |x|}
      · rw [indicator_of_mem hw, Pi.one_apply, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have sq : r ^ 2 ≤ w ^ 2 := by
          rw [← sq_abs w]
          exact pow_le_pow_left₀ hr (le_of_lt hw) 2
        have one : 1 ≤ Real.exp (-r ^ 2 / 4) * Real.exp (w ^ 2 / 4) := by
          rw [← exp_add]
          exact one_le_exp (by linarith)
        rw [hc, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ fj.le
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) one
      · rw [indicator_of_notMem hw, zero_mul]
        exact zero_le
    refine (lintegral_mono pt).trans ?_
    have m : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2) := by
      have c1 : Continuous fun w : ℝ => (aeval w (hermite j) : ℝ) := (hermite j).continuous_aeval
      exact ((by fun_prop : Continuous fun w : ℝ => Real.exp (w ^ 2 / 4)).mul (c1.pow 2)).measurable.ennreal_ofReal
    rw [lintegral_const_mul _ m]
    obtain ⟨i, h⟩ := h2 j
    have nn : 0 ≤ᵐ[gaussianReal 0 1] fun w => Real.exp (w ^ 2 / 4) * (aeval w (hermite j) : ℝ) ^ 2 :=
      .of_forall fun w => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal i nn, ← ENNReal.ofReal_mul c0]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h c0).trans_eq ?_)
    rw [hc]
    field_simp
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]

/-- **N246, (sc:free), l. 11468-11487 and 11530-11537**, with the bound before the constants are absorbed -/
theorem free_tail : (∀ (l : ℕ) (X Y : Fin l → ℝ) (L : ℝ), 2 ≤ L → StrictMono X → StrictMono Y → (∀ i, |X i| ≤ L) → (∀ i, |Y i| ≤ L) →
      ∀ τ : I, (τ : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ r ≥ 0,
      orderedLaw X Y {w | ∃ i, L + 1 + r < |pathAt X Y w τ i|} ≤ ∑ i, limitLaw l {w | r < |w i|} ∧
      ∑ i, limitLaw l {w | r < |w i|} ≤ ENNReal.ofReal (√2 * Real.exp (-r ^ 2 / 4) * ∑ j ∈ Finset.range l, (4 : ℝ) ^ j)) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n l : ℕ) (r : ℝ), l ≤ n → 0 ≤ r →
      √2 * Real.exp (-r ^ 2 / 4) * ∑ j ∈ Finset.range l, (4 : ℝ) ^ j ≤ C * Real.exp (C * n - c * r ^ 2) := by
  refine ⟨fun l X Y L hL hX hY bX bY τ hτ r hr =>
    ⟨free_tail_le l X Y L hL hX hY bX bY τ hτ r hr, sum_limitLaw_le l r hr⟩, 2, 1 / 4, two_pos, by norm_num,
    fun n l r hl _ => ?_⟩
  have s2 : √2 ≤ 2 := by
    rw [sqrt_le_left zero_le_two]
    norm_num
  have sum : ∑ j ∈ Finset.range l, (4 : ℝ) ^ j ≤ 4 ^ n := by
    have g := geom_sum_mul (4 : ℝ) l
    have s0 : 0 ≤ ∑ j ∈ Finset.range l, (4 : ℝ) ^ j := Finset.sum_nonneg fun _ _ => by positivity
    have p : (4 : ℝ) ^ l ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hl
    linarith
  have four : (4 : ℝ) ^ n ≤ Real.exp (2 * n) := by
    have e : (4 : ℝ) ≤ Real.exp 2 := by
      have h := add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith
    rw [mul_comm, exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) e n
  have e : Real.exp (2 * n - 1 / 4 * r ^ 2) = Real.exp (-r ^ 2 / 4) * Real.exp (2 * n) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right s2 (exp_pos _).le) (sum.trans four)
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

end SGF.BridgeText
