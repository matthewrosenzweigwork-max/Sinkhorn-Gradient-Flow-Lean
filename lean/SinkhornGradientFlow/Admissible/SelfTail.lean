module
public import SinkhornGradientFlow.Admissible.UnitIntervals

/-! # The tail of the self displacement over an interval of ranks

Manuscript, Appendix B, lines 13788–13822: (sc:selftail). The contribution of positions on both sides of an endpoint `y` of the interval is
bounded by `(∫ e^{-(y-z)²/4} b(dz))²`, which replaces the count of the ranks outside `(s,t)` in the text. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the weight `e^{-(x-z)²/4}` -/
@[expose] def wh (x z : ℝ) : ℝ := Real.exp (-(x - z) ^ 2 / 4)

theorem wh_pos (x z : ℝ) : 0 < wh x z := Real.exp_pos _
theorem measurable_wh : Measurable fun w : ℝ × ℝ => wh w.1 w.2 := by unfold wh; fun_prop
theorem measurable_wh_right (x : ℝ) : Measurable (wh x) := by unfold wh; fun_prop

variable (q : PTwo ℝ)

/-- the sums with the weight `(1+|x-z|)² e^{-(x-z)²/4}` converge for every law -/
theorem integrable_gauss (x : ℝ) : Integrable (fun z => (1 + |x - z|) ^ 2 * wh x z) (rowFactor q) := by
  obtain ⟨C, hC, h⟩ := RankData.exists_gauss_sum 1 le_rfl
  have hm : Measurable fun z => (1 + |x - z|) ^ 2 * wh x z := by unfold wh; fun_prop
  have h0 (z : ℝ) : 0 ≤ (1 + |x - z|) ^ 2 * wh x z := by have := wh_pos x z; positivity
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
  refine (h (rowFactor q) x (Real.exp (1 ^ 2 / 2)) (Real.exp_pos _).le fun j => ?_).trans_lt ENNReal.ofReal_lt_top
  refine (factor_le_of_near q (measurableSet_unitIco x j) (x := x + j) (d := 1) fun z hz => unitIco_near _ ⟨le_rfl, by linarith⟩ z hz).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_pow, one_pow, mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (factorSum_le_one q _)

theorem integrable_wh (x : ℝ) : Integrable (wh x) (rowFactor q) := by
  refine (integrable_gauss q x).mono' (measurable_wh_right x).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (wh_pos x z).le]
  have : 1 ≤ (1 + |x - z|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (x - z)])
  nlinarith [wh_pos x z]

/-- Jensen's inequality for the self row -/
theorem exp_selfDisp_le (x : ℝ) : Real.exp (selfDisp q x ^ 2 / 4) * factorSum q x ≤ ∫ z, wh x z ∂rowFactor q := by
  have h0 := factorSum_pos q x
  obtain ⟨i1, e1⟩ := selfDisp_eq q x
  set B := selfDisp q x
  have e2 : ∫ z, (x - z) * wt x z ∂rowFactor q = B * factorSum q x := by rw [e1, div_mul_cancel₀ _ h0.ne']
  have ia : Integrable (fun z => (1 - B ^ 2 / 2) * wt x z + B / 2 * ((x - z) * wt x z)) (rowFactor q) :=
    ((integrable_wt q x).const_mul _).add (i1.const_mul _)
  have e3 : ∫ z, Real.exp (B ^ 2 / 4) * ((1 - B ^ 2 / 2) * wt x z + B / 2 * ((x - z) * wt x z)) ∂rowFactor q = Real.exp (B ^ 2 / 4) * factorSum q x := by
    rw [integral_const_mul, integral_add ((integrable_wt q x).const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, e2, ← factorSum]
    ring
  rw [← e3]
  refine integral_mono (ia.const_mul _) (integrable_wh q x) fun z => ?_
  have h1 := Real.add_one_le_exp ((x - z) ^ 2 / 4 - B ^ 2 / 4)
  have h2 : wh x z = Real.exp (B ^ 2 / 4) * (Real.exp ((x - z) ^ 2 / 4 - B ^ 2 / 4) * wt x z) := by
    rw [wt, wh, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h3 : (1 - B ^ 2 / 2) + B / 2 * (x - z) ≤ Real.exp ((x - z) ^ 2 / 4 - B ^ 2 / 4) := by nlinarith [sq_nonneg (x - z - B)]
  have := mul_le_mul_of_nonneg_right h3 (wt_pos x z).le
  linarith

/-- the integral of `e^{B²/4}` against `q` over a set -/
theorem setLIntegral_exp_le (J : Set ℝ) :
    ∫⁻ x in J, ENNReal.ofReal (Real.exp (selfDisp q x ^ 2 / 4)) ∂q.meas ≤ ∫⁻ x in J, ∫⁻ z, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q := by
  have hB := measurable_selfDisp q
  have hf : Measurable fun x => ENNReal.ofReal (Real.exp (selfDisp q x ^ 2 / 4)) := by fun_prop
  calc _ = ∫⁻ x in J, ENNReal.ofReal (factorSum q x) * ENNReal.ofReal (Real.exp (selfDisp q x ^ 2 / 4)) ∂rowFactor q := by
        conv_lhs => rw [eq_withDensity_factor q]
        rw [restrict_withDensity' , lintegral_withDensity_eq_lintegral_mul _ (measurable_factorSum q).ennreal_ofReal hf]
        rfl
    _ ≤ _ := lintegral_mono fun x => by
        rw [← ENNReal.ofReal_mul (factorSum_nonneg q x), ← ofReal_integral_eq_lintegral_ofReal (integrable_wh q x) (ae_of_all _ fun z => (wh_pos x z).le),
          mul_comm]
        exact ENNReal.ofReal_le_ofReal (exp_selfDisp_le q x)

theorem wh_le_exp {x y z : ℝ} {j l : ℤ} (hy : y ∈ unitIco x j) (hz : z ∈ unitIco x l) :
    wh y z ≤ Real.exp 2 * Real.exp (-|((j - l : ℤ) : ℝ)|) := by
  simp only [unitIco, mem_Ico] at hy hz
  rw [wh, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : |((j - l : ℤ) : ℝ)| ≤ |y - z| + 1 := by
    push_cast
    rw [abs_le]
    have := abs_le.1 (le_refl |y - z|)
    constructor <;> linarith [this.1, this.2]
  have h2 : (y - z) ^ 2 = |y - z| ^ 2 := (sq_abs _).symm
  rw [h2]
  nlinarith [sq_nonneg (|y - z| / 2 - 1)]

/-- the interaction of the positions in `J` with each other -/
theorem exists_double : ∃ C : ℝ, 0 < C ∧ ∀ (q : PTwo ℝ) (J : Set ℝ), MeasurableSet J →
    ∫⁻ x in J, ∫⁻ z in J, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q ≤ ENNReal.ofReal (C * q.meas.real J) := by
  set A := cellSum.toReal
  refine ⟨Real.exp 2 * (2 * A * Real.exp (1 / 2)) + 1, by positivity, fun q J hJ => ?_⟩
  set a : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-|(k : ℝ)|)) with ha
  set β : ℤ → ℝ≥0∞ := fun l => rowFactor q (unitIco 0 l ∩ J)
  have sh (l : ℤ) : ∑' j, a (j - l) = cellSum := (Equiv.subRight l).tsum_eq a
  have sh' (j : ℤ) : ∑' l, a (j - l) = cellSum := (Equiv.subLeft j).tsum_eq a
  have hms (j : ℤ) := measurableSet_unitIco 0 j
  have h1 : ∫⁻ x in J, ∫⁻ z in J, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q ≤ ∑' j, ∑' l, ENNReal.ofReal (Real.exp 2) * (a (j - l) * (β j * β l)) := by
    rw [lintegral_eq_tsum_unitIco _ 0]
    refine ENNReal.tsum_le_tsum fun j => ?_
    calc _ ≤ ∫⁻ x in unitIco 0 j, ∑' l, ENNReal.ofReal (Real.exp 2) * a (j - l) * β l ∂(rowFactor q).restrict J := by
          refine setLIntegral_mono' (hms j) fun x hx => ?_
          rw [lintegral_eq_tsum_unitIco _ 0]
          refine ENNReal.tsum_le_tsum fun l => ?_
          calc _ ≤ ∫⁻ _z in unitIco 0 l, ENNReal.ofReal (Real.exp 2) * a (j - l) ∂(rowFactor q).restrict J := by
                refine setLIntegral_mono' (hms l) fun z hz => ?_
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                exact ENNReal.ofReal_le_ofReal (wh_le_exp hx hz)
            _ = _ := by rw [setLIntegral_const, Measure.restrict_apply (hms l)]
      _ = _ := by
          rw [setLIntegral_const, Measure.restrict_apply (hms j), ← ENNReal.tsum_mul_right]
          exact tsum_congr fun l => by ring
  have h2 : ∑' l, β l ^ 2 ≤ ENNReal.ofReal (Real.exp (1 / 2)) * q.meas J := by
    calc _ ≤ ∑' l, ENNReal.ofReal (Real.exp (1 / 2)) * q.meas (unitIco 0 l ∩ J) :=
          ENNReal.tsum_le_tsum fun l => factor_sq_le q ((hms l).inter hJ) fun x hx z hz => unitIco_near x hx.1 z hz.1
      _ = _ := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion (fun i j hij => ((pairwise_disjoint_unitIco 0 hij).mono inter_subset_left inter_subset_left))
            (fun j => (hms j).inter hJ), ← iUnion_inter, iUnion_unitIco, univ_inter]
  have h3 : ∑' j, ∑' l, a (j - l) * (β j * β l) ≤ 2 * cellSum * ∑' l, β l ^ 2 := by
    calc _ ≤ ∑' j, ∑' l, (a (j - l) * β j ^ 2 + a (j - l) * β l ^ 2) := ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun l => by
          rw [← mul_add]; exact mul_le_mul_right (mul_le_sq_add_sq _ _) _
      _ = ∑' j, cellSum * β j ^ 2 + ∑' j, ∑' l, a (j - l) * β l ^ 2 := by
          simp_rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, sh']
      _ = _ := by
          rw [ENNReal.tsum_comm (f := fun j l => a (j - l) * β l ^ 2)]
          simp_rw [ENNReal.tsum_mul_right, sh, ENNReal.tsum_mul_left]
          ring
  calc _ ≤ _ := h1
    _ = ENNReal.ofReal (Real.exp 2) * ∑' j, ∑' l, a (j - l) * (β j * β l) := by simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (Real.exp 2) * (2 * cellSum * (ENNReal.ofReal (Real.exp (1 / 2)) * q.meas J)) := mul_le_mul_right (h3.trans (mul_le_mul_right h2 _)) _
    _ = ENNReal.ofReal (Real.exp 2 * (2 * A * Real.exp (1 / 2)) * q.meas.real J) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal cellSum_lt_top, ofReal_measureReal, ENNReal.ofReal_ofNat]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)

/-- the interaction of positions on the two sides of `y` -/
theorem lintegral_across {y : ℝ} {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : ∀ x ∈ A, ∀ z ∈ B, 0 ≤ (x - y) * (y - z)) :
    ∫⁻ x in A, ∫⁻ z in B, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q ≤ (∫⁻ z, ENNReal.ofReal (wh y z) ∂rowFactor q) ^ 2 := by
  have hm := (measurable_wh_right y).ennreal_ofReal
  calc _ ≤ ∫⁻ x in A, ∫⁻ z in B, ENNReal.ofReal (wh y x) * ENNReal.ofReal (wh y z) ∂rowFactor q ∂rowFactor q :=
        setLIntegral_mono' hA fun x hx => setLIntegral_mono' hB fun z hz => by
          rw [← ENNReal.ofReal_mul (wh_pos _ _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [wh, wh, wh, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [h x hx z hz])
    _ = (∫⁻ x in A, ENNReal.ofReal (wh y x) ∂rowFactor q) * ∫⁻ z in B, ENNReal.ofReal (wh y z) ∂rowFactor q := by
        simp_rw [lintegral_const_mul _ hm]
        rw [lintegral_mul_const _ hm]
    _ ≤ _ := by rw [sq]; exact mul_le_mul' (setLIntegral_le_lintegral _ _) (setLIntegral_le_lintegral _ _)

namespace RankData

/-- **(sc:selftail)**, also for `s = 0` and `t = 1` -/
theorem self_tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ∫⁻ u in Ioo s t, ENNReal.ofReal (Real.exp (selfDisp q (q.meas.quantile u) ^ 2 / 4)) ≤ ENNReal.ofReal (C * (t - s + S.mu s + S.mu t)) := by
  obtain ⟨C₁, hC₁, h1⟩ := local_factor
  obtain ⟨C₂, hC₂, h2⟩ := exists_unit_masses
  obtain ⟨C₃, hC₃, h3⟩ := exists_double
  refine ⟨C₃ * (1 + C₂) + C₁ ^ 2, by positivity, ?_⟩
  filter_upwards [h1, h2, big_valid] with S h1 h2 hS q hq s t h0 hst ht1
  have ms := hS.mu_pos s
  have mt := hS.mu_pos t
  set X := q.meas.quantile
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (selfDisp q x ^ 2 / 4))
  have hB := measurable_selfDisp q
  have hf : Measurable f := by fun_prop
  set J : Set ℝ := {x | (0 < s → X s ≤ x) ∧ (t < 1 → x ≤ X t)} with hJdef
  have hJ : MeasurableSet J := by
    have a : MeasurableSet {x : ℝ | 0 < s → X s ≤ x} := by
      by_cases h : 0 < s
      · simp only [h, true_imp_iff]; exact measurableSet_Ici
      · simp [h]
    have b : MeasurableSet {x : ℝ | t < 1 → x ≤ X t} := by
      by_cases h : t < 1
      · simp only [h, true_imp_iff]; exact measurableSet_Iic
      · simp [h]
    exact a.inter b
  have hs1 : s < 1 := hst.trans_le ht1
  have ht0 : 0 < t := h0.trans_lt hst
  have cross {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : (∫⁻ z, ENNReal.ofReal (wh (X r) z) ∂rowFactor q) ^ 2 ≤ ENNReal.ofReal (C₁ ^ 2 * S.mu r) := by
    obtain ⟨-, -, -, k⟩ := h1 q hq (X r) r (isRank_quantile hr)
    have k' : ∫⁻ z, ENNReal.ofReal (wh (X r) z) ∂rowFactor q ≤ ENNReal.ofReal (C₁ * √(S.mu r)) := by
      refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans k
      have : 1 ≤ (1 + |X r - z|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (X r - z)])
      have w := wh_pos (X r) z
      rw [wh] at w ⊢
      nlinarith
    calc _ ≤ ENNReal.ofReal (C₁ * √(S.mu r)) ^ 2 := pow_le_pow_left₀ zero_le k' 2
      _ = _ := by rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (hS.mu_pos r).le]
  -- the mass of `J`
  have mass : q.meas.real J ≤ t - s + C₂ * S.mu s + C₂ * S.mu t := by
    set A : Set ℝ := {x | 0 < s ∧ x < X s}
    have hA : MeasurableSet A := (MeasurableSet.const (0 < s)).inter measurableSet_Iio
    have hd : Disjoint J A := Set.disjoint_left.2 fun x hx hx' => absurd (hx.1 hx'.1) (not_le.2 hx'.2)
    have e1 : q.meas.real (J ∪ A) = q.meas.real J + q.meas.real A := measureReal_union hd hA
    have e2 : s - C₂ * S.mu s ≤ q.meas.real A := by
      by_cases h : 0 < s
      · have hr : IsRank q.meas (X s) s := isRank_quantile ⟨h, hs1⟩
        have k := (abs_le.1 ((h2 q.meas hq (X s) s hr).2.1 (X s) _ (isRank_Iio (X s)) (by simp))).1
        have : A = Iio (X s) := by ext x; simp [A, h]
        rw [this]; linarith
      · have : s = 0 := le_antisymm (not_lt.1 h) h0
        have := measureReal_nonneg (μ := q.meas) (s := A)
        nlinarith
    have e3 : q.meas.real (J ∪ A) ≤ t + C₂ * S.mu t := by
      rcases ht1.lt_or_eq with h | h
      · have hr : IsRank q.meas (X t) t := isRank_quantile ⟨ht0, h⟩
        have k := (abs_le.1 ((h2 q.meas hq (X t) t hr).2.1 (X t) _ (isRank_Iic (X t)) (by simp))).2
        have : J ∪ A ⊆ Iic (X t) := by
          rintro x (hx | hx)
          · exact hx.2 h
          · exact hx.2.le.trans (Measure.monotoneOn_quantile q.meas ⟨hx.1, hs1⟩ ⟨ht0, h⟩ hst.le)
        linarith [measureReal_mono (μ := q.meas) this]
      · have := measureReal_le_one (μ := q.meas) (s := J ∪ A)
        nlinarith
    linarith
  calc _ ≤ ∫⁻ u in Ioo (0 : ℝ) 1, J.indicator f (X u) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ Ioo s t
        · have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hu.1, hu.2.trans_le ht1⟩
          have hXJ : X u ∈ J := ⟨fun h => Measure.monotoneOn_quantile q.meas ⟨h, hs1⟩ hu' hu.1.le,
            fun h => Measure.monotoneOn_quantile q.meas hu' ⟨ht0, h⟩ hu.2.le⟩
          rw [indicator_of_mem hu, indicator_of_mem hu', indicator_of_mem hXJ]
        · rw [indicator_of_notMem hu]; exact zero_le
    _ = ∫⁻ x in J, f x ∂q.meas := by
        rw [(Measure.measurePreserving_quantile q.meas).lintegral_comp (hf.indicator hJ), lintegral_indicator hJ]
    _ ≤ ∫⁻ x in J, ∫⁻ z, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q := setLIntegral_exp_le q J
    _ ≤ ENNReal.ofReal (C₃ * q.meas.real J) + ENNReal.ofReal (C₁ ^ 2 * S.mu s) + ENNReal.ofReal (C₁ ^ 2 * S.mu t) := by
        set A : Set ℝ := {x | 0 < s ∧ x < X s}
        set B : Set ℝ := {x | t < 1 ∧ X t < x}
        have hA : MeasurableSet A := (MeasurableSet.const (0 < s)).inter measurableSet_Iio
        have hB : MeasurableSet B := (MeasurableSet.const (t < 1)).inter measurableSet_Ioi
        have hcov : univ ⊆ J ∪ A ∪ B := fun x _ => by
          by_cases k1 : x ∈ A
          · exact Or.inl (Or.inr k1)
          · by_cases k2 : x ∈ B
            · exact Or.inr k2
            · refine Or.inl (Or.inl ⟨fun h => ?_, fun h => ?_⟩)
              · by_contra k; exact k1 ⟨h, not_le.1 k⟩
              · by_contra k; exact k2 ⟨h, not_le.1 k⟩
        have m1 (E : Set ℝ) : Measurable fun x => ∫⁻ z in E, ENNReal.ofReal (wh x z) ∂rowFactor q :=
          measurable_wh.ennreal_ofReal.lintegral_prod_right'
        calc _ ≤ ∫⁻ x in J, ((∫⁻ z in J, ENNReal.ofReal (wh x z) ∂rowFactor q) + (∫⁻ z in A, ENNReal.ofReal (wh x z) ∂rowFactor q) +
              ∫⁻ z in B, ENNReal.ofReal (wh x z) ∂rowFactor q) ∂rowFactor q := by
              refine lintegral_mono fun x => ?_
              rw [← setLIntegral_univ]
              refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
              exact add_le_add_left (lintegral_union_le _ _ _) _
          _ = (∫⁻ x in J, ∫⁻ z in J, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q) + (∫⁻ x in J, ∫⁻ z in A, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q) +
              ∫⁻ x in J, ∫⁻ z in B, ENNReal.ofReal (wh x z) ∂rowFactor q ∂rowFactor q := by
              have m2 : Measurable fun x => (∫⁻ z in J, ENNReal.ofReal (wh x z) ∂rowFactor q) + ∫⁻ z in A, ENNReal.ofReal (wh x z) ∂rowFactor q := (m1 J).add (m1 A)
              rw [lintegral_add_left m2, lintegral_add_left (m1 J)]
          _ ≤ _ := by
              refine add_le_add (add_le_add (h3 q J hJ) ?_) ?_
              · by_cases h : 0 < s
                · refine (lintegral_across q (y := X s) hJ hA fun x hx z hz => ?_).trans (cross ⟨h, hs1⟩)
                  exact mul_nonneg (sub_nonneg.2 (hx.1 h)) (sub_nonneg.2 hz.2.le)
                · have : A = ∅ := by ext x; simp [A, h]
                  rw [this]; simp
              · by_cases h : t < 1
                · refine (lintegral_across q (y := X t) hJ hB fun x hx z hz => ?_).trans (cross ⟨ht0, h⟩)
                  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hx.2 h)) (sub_nonpos.2 hz.2.le)
                · have : B = ∅ := by ext x; simp [B, h]
                  rw [this]; simp
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have k1 := mul_le_mul_of_nonneg_left mass hC₃.le
        have k2 : 0 ≤ t - s := by linarith
        have k3 : 0 ≤ C₃ * C₂ * (t - s) := by positivity
        have k4 : 0 ≤ C₁ ^ 2 * (t - s) := by positivity
        have k5 : 0 ≤ C₃ * (S.mu s + S.mu t) := by positivity
        linarith

/-- the ranks between `s` and `t` at which the self displacement is at least `D` -/
theorem self_exceptions : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ s t D : ℝ, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ D →
    volume.real {u ∈ Ioo s t | D ≤ |selfDisp q (q.meas.quantile u)|} ≤ C * (t - s + S.mu s + S.mu t) * Real.exp (-D ^ 2 / 4) := by
  obtain ⟨C, hC, h⟩ := self_tail
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, big_valid] with S h hS q hq s t D h0 hst ht1 hD
  have ms := hS.mu_pos s
  have mt := hS.mu_pos t
  have hB := (measurable_selfDisp q).comp (Measure.measurable_quantile q.meas)
  have k0 : 0 ≤ t - s := by linarith
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hE : MeasurableSet {u ∈ Ioo s t | D ≤ |selfDisp q (q.meas.quantile u)|} :=
    measurableSet_Ioo.inter (measurableSet_le measurable_const (_root_.measurable_abs.comp hB))
  have k1 : ENNReal.ofReal (Real.exp (D ^ 2 / 4)) * volume {u ∈ Ioo s t | D ≤ |selfDisp q (q.meas.quantile u)|} ≤ ENNReal.ofReal (C * (t - s + S.mu s + S.mu t)) := by
    refine le_trans ?_ (h q hq s t h0 hst ht1)
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hE fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans (lintegral_mono_set fun u hu => hu.1)
    have := pow_le_pow_left₀ hD hu.2 2
    rw [sq_abs] at this
    linarith
  calc _ = ENNReal.ofReal (Real.exp (-D ^ 2 / 4)) * (ENNReal.ofReal (Real.exp (D ^ 2 / 4)) * volume {u ∈ Ioo s t | D ≤ |selfDisp q (q.meas.quantile u)|}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp [neg_div]
    _ ≤ ENNReal.ofReal (Real.exp (-D ^ 2 / 4)) * ENNReal.ofReal (C * (t - s + S.mu s + S.mu t)) := mul_le_mul_right k1 _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end RankData
end SGF
