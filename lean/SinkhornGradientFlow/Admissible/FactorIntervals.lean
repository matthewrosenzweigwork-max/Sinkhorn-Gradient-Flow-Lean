module
public import SinkhornGradientFlow.Admissible.SelfFactor

/-! # The self factor on intervals of length one, and the tail of the self displacement

Manuscript, Appendix B, lines 12102–12107 and 12349–12375 ((sc:exacttail)): `q{|B| ≥ t} ≤ C e^{-t²}` for every law `q`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- `q(A) = ∫_A g_b db` -/
theorem meas_eq_setLIntegral (q : PTwo ℝ) (A : Set ℝ) : q.meas A = ∫⁻ z in A, ENNReal.ofReal (factorSum q z) ∂rowFactor q := by
  conv_lhs => rw [eq_withDensity_factor q]
  exact withDensity_apply' _ _

theorem factor_le_of_near (q : PTwo ℝ) {A : Set ℝ} (hA : MeasurableSet A) {x d : ℝ} (hd : ∀ z ∈ A, |x - z| ≤ d) :
    rowFactor q A ≤ ENNReal.ofReal (Real.exp (d ^ 2 / 2) * factorSum q x) := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_factorSum, ← lintegral_const_mul _ ((measurable_wt_right x).ennreal_ofReal)]
  calc rowFactor q A = ∫⁻ z in A, 1 ∂rowFactor q := (setLIntegral_one A).symm
    _ ≤ ∫⁻ z in A, ENNReal.ofReal (Real.exp (d ^ 2 / 2)) * ENNReal.ofReal (wt x z) ∂rowFactor q := by
      refine setLIntegral_mono' hA fun z hz => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, wt, ← Real.exp_add, ENNReal.one_le_ofReal]
      refine Real.one_le_exp ?_
      have h1 := hd z hz
      have h2 : (x - z) ^ 2 ≤ d ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      linarith
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- `b(A)² ≤ e^{1/2} q(A)` if `A` has diameter at most one -/
theorem factor_sq_le (q : PTwo ℝ) {A : Set ℝ} (hA : MeasurableSet A) (hd : ∀ x ∈ A, ∀ z ∈ A, |x - z| ≤ 1) :
    rowFactor q A ^ 2 ≤ ENNReal.ofReal (Real.exp (1 / 2)) * q.meas A := by
  rw [sq, meas_eq_setLIntegral, ← lintegral_const_mul _ (measurable_factorSum q).ennreal_ofReal]
  calc rowFactor q A * rowFactor q A = ∫⁻ z in A, rowFactor q A ∂rowFactor q := by rw [setLIntegral_const]
    _ ≤ _ := setLIntegral_mono' hA fun x hx => by
      have := factor_le_of_near q hA (x := x) (d := 1) (hd x hx)
      rwa [ENNReal.ofReal_mul (Real.exp_pos _).le, one_pow] at this

/-- the interval `[x + j, x + j + 1)` -/
@[expose] def unitIco (x : ℝ) (j : ℤ) : Set ℝ := Ico (x + j) (x + j + 1)

theorem measurableSet_unitIco (x : ℝ) (j : ℤ) : MeasurableSet (unitIco x j) := measurableSet_Ico

theorem unitIco_near {x : ℝ} {j : ℤ} : ∀ u ∈ unitIco x j, ∀ z ∈ unitIco x j, |u - z| ≤ 1 := fun u hu z hz => by
  simp only [unitIco, mem_Ico] at hu hz
  rw [abs_le]; constructor <;> linarith

theorem iUnion_unitIco (x : ℝ) : ⋃ j, unitIco x j = univ := by
  refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨⌊z - x⌋, ?_⟩
  have h1 := Int.floor_le (z - x)
  have h2 := Int.lt_floor_add_one (z - x)
  simp only [unitIco, mem_Ico]; constructor <;> linarith

theorem pairwise_disjoint_unitIco (x : ℝ) : Pairwise (Function.onFun Disjoint (unitIco x)) := fun i j hij => by
  refine Set.disjoint_left.2 fun z hz hz' => hij ?_
  simp only [unitIco, mem_Ico] at hz hz'
  have h1 : (i : ℝ) < j + 1 := by linarith
  have h2 : (j : ℝ) < i + 1 := by linarith
  have h1' : i < j + 1 := by exact_mod_cast h1
  have h2' : j < i + 1 := by exact_mod_cast h2
  omega

theorem lintegral_eq_tsum_unitIco (b : Measure ℝ) (x : ℝ) (φ : ℝ → ℝ≥0∞) : ∫⁻ z, φ z ∂b = ∑' j, ∫⁻ z in unitIco x j, φ z ∂b := by
  rw [← lintegral_iUnion (measurableSet_unitIco x) (pairwise_disjoint_unitIco x), iUnion_unitIco, Measure.restrict_univ]

theorem tsum_unitIco (q : PTwo ℝ) (x : ℝ) : ∑' j, q.meas (unitIco x j) = 1 := by
  rw [← measure_iUnion (pairwise_disjoint_unitIco x) (measurableSet_unitIco x), iUnion_unitIco, measure_univ]

/-- `Σ_j e^{-|j|}` over the integers -/
@[expose] def cellSum : ℝ≥0∞ := ∑' j : ℤ, ENNReal.ofReal (Real.exp (-|(j : ℝ)|))

theorem cellSum_lt_top : cellSum ≠ ⊤ := by
  have h1 : Summable fun j : ℤ => Real.exp (-|(j : ℝ)|) := by
    have h2 : Summable fun n : ℕ => Real.exp (-(n : ℝ)) := by simpa using Real.summable_exp_neg_nat
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using h2
    · simpa using h2
  rw [cellSum, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) h1]
  exact ENNReal.ofReal_ne_top

theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · exact (mul_le_mul' h le_rfl).trans (by rw [sq b]; exact le_add_self)
  · exact (mul_le_mul' le_rfl h).trans (by rw [sq a]; exact le_self_add)

/-- a discrete form of Young's inequality -/
theorem tsum_conv_sq_le (a β : ℤ → ℝ≥0∞) : ∑' j, (∑' l, a (j - l) * β l) ^ 2 ≤ 2 * (∑' j, a j) ^ 2 * ∑' l, β l ^ 2 := by
  have sh (l : ℤ) : ∑' j, a (j - l) = ∑' j, a j := (Equiv.subRight l).tsum_eq a
  have sh' (j : ℤ) : ∑' l, a (j - l) = ∑' j, a j := (Equiv.subLeft j).tsum_eq a
  set A := ∑' j, a j
  have h1 (j : ℤ) : (∑' l, a (j - l) * β l) ^ 2 ≤ 2 * (A * ∑' l, a (j - l) * β l ^ 2) := by
    calc (∑' l, a (j - l) * β l) ^ 2 = ∑' l, ∑' l', a (j - l) * β l * (a (j - l') * β l') := by
          rw [sq, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun l => ENNReal.tsum_mul_left.symm
      _ ≤ ∑' l, ∑' l', (a (j - l) * β l ^ 2 * a (j - l') + a (j - l) * (a (j - l') * β l' ^ 2)) := by
          refine ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun l' => ?_
          calc a (j - l) * β l * (a (j - l') * β l') = a (j - l) * a (j - l') * (β l * β l') := by ring
            _ ≤ a (j - l) * a (j - l') * (β l ^ 2 + β l' ^ 2) := mul_le_mul_right (mul_le_sq_add_sq _ _) _
            _ = _ := by ring
      _ = _ := by
          simp_rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sh']
          rw [two_mul, mul_comm A]
  calc _ ≤ ∑' j, 2 * (A * ∑' l, a (j - l) * β l ^ 2) := ENNReal.tsum_le_tsum h1
    _ = 2 * (A * ∑' l, ∑' j, a (j - l) * β l ^ 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    _ = _ := by
        simp_rw [ENNReal.tsum_mul_right, sh, ENNReal.tsum_mul_left]; ring

/-- the weight between two unit intervals -/
theorem wt_le_exp {x y z : ℝ} {j l : ℤ} (hy : y ∈ unitIco x j) (hz : z ∈ unitIco x l) :
    wt y z ≤ Real.exp (3 / 2) * Real.exp (-|((j - l : ℤ) : ℝ)|) := by
  simp only [unitIco, mem_Ico] at hy hz
  rw [wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : |((j - l : ℤ) : ℝ)| ≤ |y - z| + 1 := by
    push_cast
    rw [abs_le]
    have := abs_le.1 (le_refl |y - z|)
    constructor <;> linarith [this.1, this.2]
  have h2 : (y - z) ^ 2 = |y - z| ^ 2 := (sq_abs _).symm
  rw [h2]
  nlinarith [sq_nonneg (|y - z| - 1)]

theorem factorSum_le_tsum (q : PTwo ℝ) {x y : ℝ} {j : ℤ} (hy : y ∈ unitIco x j) :
    ENNReal.ofReal (factorSum q y) ≤ ∑' l : ℤ, ENNReal.ofReal (Real.exp (3 / 2)) * ENNReal.ofReal (Real.exp (-|((j - l : ℤ) : ℝ)|)) * rowFactor q (unitIco x l) := by
  rw [ofReal_factorSum, lintegral_eq_tsum_unitIco _ x]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_unitIco _ _) fun z hz => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (wt_le_exp hy hz)

/-- Jensen's inequality for the tilted self row -/
theorem factorSum_shift (q : PTwo ℝ) (x t : ℝ) :
    Real.exp (t * selfDisp q x - t ^ 2 / 2) * factorSum q x ≤ factorSum q (x - t) := by
  have h0 := factorSum_pos q x
  obtain ⟨i1, e1⟩ := selfDisp_eq q x
  set B := selfDisp q x
  have e2 : ∫ z, (x - z) * wt x z ∂rowFactor q = B * factorSum q x := by rw [e1, div_mul_cancel₀ _ h0.ne']
  have e3 : ∫ z, Real.exp (t * B - t ^ 2 / 2) * (wt x z + t * ((x - z) * wt x z) - t * B * wt x z) ∂rowFactor q =
      Real.exp (t * B - t ^ 2 / 2) * factorSum q x := by
    have ia : Integrable (fun z => wt x z + t * ((x - z) * wt x z)) (rowFactor q) := (integrable_wt q x).add (i1.const_mul t)
    rw [integral_const_mul, integral_sub ia ((integrable_wt q x).const_mul _),
      integral_add (integrable_wt q x) (i1.const_mul t), integral_const_mul, integral_const_mul, e2, ← factorSum]
    ring
  rw [← e3, factorSum]
  refine integral_mono ((((integrable_wt q x).add (i1.const_mul t)).sub ((integrable_wt q x).const_mul _)).const_mul _) (integrable_wt q _) fun z => ?_
  have h1 := Real.add_one_le_exp (t * (x - z) - t * B)
  have h2 : wt (x - t) z = Real.exp (t * B - t ^ 2 / 2) * (Real.exp (t * (x - z) - t * B) * wt x z) := by
    rw [wt, wt, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right h1 (wt_pos x z).le
  linarith

/-- the constant in (sc:exacttail) -/
@[expose] def tailConst : ℝ := (2 * Real.exp (4 : ℝ) * cellSum.toReal ^ 2) + 1

theorem upper_tail_aux (q : PTwo ℝ) (s : ℝ) (t : ℝ) (B : ℝ → ℝ) (hB : Measurable B) (hs : s ^ 2 = t ^ 2)
    (h : ∀ x, t ≤ B x → Real.exp (t ^ 2 / 2) * factorSum q x ≤ factorSum q (x - s)) :
    q.meas {x | t ≤ B x} ≤ ENNReal.ofReal (tailConst * Real.exp (-t ^ 2)) := by
  set E := {x | t ≤ B x}
  have hE : MeasurableSet E := measurableSet_le measurable_const hB
  set a : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (3 / 2)) * ENNReal.ofReal (Real.exp (-|(k : ℝ)|)) with ha
  set β : ℤ → ℝ≥0∞ := fun l => rowFactor q (unitIco (-s) l)
  set M : ℤ → ℝ≥0∞ := fun j => ∑' l, a (j - l) * β l
  have hM {j : ℤ} {x : ℝ} (hx : x ∈ unitIco 0 j) : ENNReal.ofReal (factorSum q (x - s)) ≤ M j := by
    refine factorSum_le_tsum q (x := -s) ?_
    simp only [unitIco, mem_Ico] at hx ⊢; constructor <;> linarith
  have hx1 {j : ℤ} {x : ℝ} (hx : x ∈ unitIco 0 j ∩ E) : ENNReal.ofReal (factorSum q x) ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) * M j := by
    refine le_trans ?_ (mul_le_mul_right (hM hx.1) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h x hx.2
    calc factorSum q x = Real.exp (-t ^ 2 / 2) * (Real.exp (t ^ 2 / 2) * factorSum q x) := by
          rw [← mul_assoc, ← Real.exp_add]; simp [neg_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hj (j : ℤ) : q.meas (unitIco 0 j ∩ E) ≤ ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-t ^ 2)) * M j ^ 2 := by
    rcases (unitIco 0 j ∩ E).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]; simp
    have hb : rowFactor q (unitIco 0 j ∩ E) ≤ ENNReal.ofReal (Real.exp (1 / 2)) * (ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) * M j) := by
      refine (factor_le_of_near q ((measurableSet_unitIco _ _).inter hE) (x := x) (d := 1) fun z hz => unitIco_near x hx.1 z hz.1).trans ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, one_pow]
      exact mul_le_mul_right (hx1 hx) _
    rw [meas_eq_setLIntegral]
    calc _ ≤ ∫⁻ z in unitIco 0 j ∩ E, ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) * M j ∂rowFactor q :=
          setLIntegral_mono' ((measurableSet_unitIco _ _).inter hE) fun z hz => hx1 hz
      _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) * M j * (ENNReal.ofReal (Real.exp (1 / 2)) * (ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) * M j)) := by
          rw [setLIntegral_const]; exact mul_le_mul_right hb _
      _ = _ := by
          have : ENNReal.ofReal (Real.exp (-t ^ 2)) = ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) * ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
          rw [this]; ring
  have hβ : ∑' l, β l ^ 2 ≤ ENNReal.ofReal (Real.exp (1 / 2)) := by
    calc _ ≤ ∑' l, ENNReal.ofReal (Real.exp (1 / 2)) * q.meas (unitIco (-s) l) :=
          ENNReal.tsum_le_tsum fun l => factor_sq_le q (measurableSet_unitIco _ _) unitIco_near
      _ = _ := by rw [ENNReal.tsum_mul_left, tsum_unitIco, mul_one]
  have hsum : ∑' j, a j = ENNReal.ofReal (Real.exp (3 / 2)) * cellSum := ENNReal.tsum_mul_left
  calc q.meas E = ∑' j, q.meas (unitIco 0 j ∩ E) := by
        rw [← measure_iUnion (fun i j hij => ((pairwise_disjoint_unitIco 0 hij).mono inter_subset_left inter_subset_left))
          (fun j => (measurableSet_unitIco _ _).inter hE), ← iUnion_inter, iUnion_unitIco, univ_inter]
    _ ≤ ∑' j, ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-t ^ 2)) * M j ^ 2 := ENNReal.tsum_le_tsum hj
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-t ^ 2)) *
        (2 * (ENNReal.ofReal (Real.exp (3 / 2)) * cellSum) ^ 2 * ENNReal.ofReal (Real.exp (1 / 2))) := by
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ((tsum_conv_sq_le a β).trans ?_) _
        rw [hsum]; exact mul_le_mul_right hβ _
    _ = ENNReal.ofReal (2 * Real.exp 4 * cellSum.toReal ^ 2 * Real.exp (-t ^ 2)) := by
        have e4 : ENNReal.ofReal (Real.exp 4) = ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (3 / 2)) ^ 2 := by
          rw [sq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), e4,
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal cellSum_lt_top, ENNReal.ofReal_ofNat]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by rw [tailConst]; linarith) (Real.exp_pos _).le)

theorem measurable_selfDisp (q : PTwo ℝ) : Measurable (selfDisp q) := by
  have h : Continuous (condMean unitCoeff q q) := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨-, D, hD, -⟩ := deriv_self_le q x
    exact hD.continuousAt
  exact (continuous_id.sub h).measurable

/-- **(sc:exacttail)**: the Gaussian tail of the self displacement, for every law on the line with a second moment -/
theorem exact_tail : ∃ C : ℝ, 0 < C ∧ ∀ (q : PTwo ℝ) (t : ℝ), 0 ≤ t → q.meas.real {x | t ≤ |selfDisp q x|} ≤ C * Real.exp (-t ^ 2) := by
  have hC : 0 < tailConst := by rw [tailConst]; positivity
  refine ⟨2 * tailConst, by positivity, fun q t ht => ?_⟩
  have h1 := upper_tail_aux q t t (selfDisp q) (measurable_selfDisp q) rfl fun x hx => by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (factorSum_pos q x).le) (factorSum_shift q x t)
    nlinarith
  have h2 := upper_tail_aux q (-t) t (fun x => -selfDisp q x) (measurable_selfDisp q).neg (by ring) fun x hx => by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (factorSum_pos q x).le) (factorSum_shift q x (-t))
    nlinarith
  have h3 : {x | t ≤ |selfDisp q x|} = {x | t ≤ selfDisp q x} ∪ {x | t ≤ -selfDisp q x} := by
    ext x; simp only [mem_setOf_eq, mem_union, le_abs]
  have hp : 0 ≤ tailConst * Real.exp (-t ^ 2) := by positivity
  have k1 : q.meas.real {x | t ≤ selfDisp q x} ≤ _ := ENNReal.toReal_le_of_le_ofReal hp h1
  have k2 : q.meas.real {x | t ≤ -selfDisp q x} ≤ _ := ENNReal.toReal_le_of_le_ofReal hp h2
  rw [h3]
  refine (measureReal_union_le _ _).trans ?_
  linarith

end SGF
