module
public import SinkhornGradientFlow.Independent.BridgeTiltedTail

/-! # The tilted ensemble: tail, truncation of `D` and the derivative of the logarithm

N247, `tilted_tail` (manuscript l. 11556–11596) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Real Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ} {X Y : Fin l → ℝ} {L C : ℝ} {D : ℝ → ℝ → ℝ} {n : ℕ} {θ : ℝ}

/-- the density of `P_θ` against `P_0` is at most `e^{8 C n log(2+n+L)}` -/
theorem lintegral_tilted_le (C0 : 0 < C) (hD : IsBridgePotential C D) (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X)
    (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (g : (Fin l → C(I, ℝ)) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w, g w ∂tiltedLaw D θ X Y ≤
      ENNReal.ofReal (exp (8 * C * n * log (2 + n + L))) * ∫⁻ w, g w ∂orderedLaw X Y := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  set A : ℝ := 1 + 36 * (1 + L ^ 2 + n) with hA
  have A1 : 1 ≤ A := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    have : (0 : ℝ) ≤ 36 * (1 + L ^ 2 + n) := by positivity
    linarith
  set K : ℝ := C * n * (1 + log A) with hK
  have K0 : 0 ≤ K := by
    have := log_nonneg A1
    exact mul_nonneg (mul_nonneg C0.le n.cast_nonneg) (by linarith)
  have iH : Integrable (pathH D X Y) (orderedLaw X Y) := integrable_pathH_orderedLaw hD hX hY
  have ie := integrable_exp_orderedLaw hD hX hY hθ
  -- `Z_θ ≥ e^{-K}`
  have low : exp (-K) ≤ ∫ w, exp (θ * pathH D X Y w) ∂orderedLaw X Y := by
    have j := convexOn_exp.map_integral_le (μ := orderedLaw X Y) (f := fun w => θ * pathH D X Y w)
      continuous_exp.continuousOn isClosed_univ (.of_forall fun _ => mem_univ _) (iH.const_mul θ) ie
    refine le_trans (exp_le_exp.2 ?_) j
    rw [integral_const_mul]
    have h := integral_pathH_ge C0 hD hln hL hX hY bX bY
    rw [← hA, ← hK] at h
    have a := mul_le_mul_of_nonneg_left h hθ.1
    have b := mul_le_mul_of_nonneg_right hθ.2 K0
    linarith
  have mu (w : Fin l → C(I, ℝ)) : exp (θ * pathH D X Y w) ≤ exp (C * n) := by
    refine exp_le_exp.2 ((exp_le_of_mem hD X Y hθ w).trans ?_)
    rw [abs_of_nonneg (mul_nonneg l.cast_nonneg C0.le), mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hln) C0.le
  have dens (w : Fin l → C(I, ℝ)) : exp (θ * pathH D X Y w) / (∫ v, exp (θ * pathH D X Y v) ∂orderedLaw X Y) ≤
      exp (8 * C * n * log (2 + n + L)) := by
    refine (div_le_div₀ (exp_pos _).le (mu w) (exp_pos _) low).trans ?_
    rw [← exp_sub]
    refine exp_le_exp.2 ?_
    obtain ⟨ls, lA⟩ := log_A_le n hL
    rw [← hA] at lA
    have a : 2 + log A ≤ 8 * log (2 + n + L) := by linarith
    have b := mul_le_mul_of_nonneg_left a (mul_nonneg C0.le (n.cast_nonneg (α := ℝ)))
    rw [hK]
    linarith
  rw [tiltedLaw, lintegral_tilted, ← lintegral_const_mul _ hg]
  exact lintegral_mono fun w => mul_le_mul_left (ENNReal.ofReal_le_ofReal (dens w)) _

/-- the facts on `R_0` -/
theorem radius_facts {C₀ : ℝ} (C04 : 4 ≤ C₀) (hC₀ : 64 * (8 * C + 3) ≤ C₀ ^ 2) (n : ℕ)
    (hL : 2 ≤ L) : 4 * L ≤ tailRadius C₀ L n ∧
      (8 * C + 3) * (n * log (2 + n + L)) ≤ tailRadius C₀ L n ^ 2 / 64 := by
  obtain ⟨ls, -⟩ := log_A_le n hL
  set s : ℝ := n * log (2 + n + L) with hs
  have s0 : 0 ≤ s := mul_nonneg n.cast_nonneg (zero_le_one.trans ls)
  have q := sqrt_nonneg s
  have L0 : 0 ≤ L := by linarith
  unfold tailRadius
  rw [← hs]
  refine ⟨?_, ?_⟩
  · exact mul_le_mul C04 (le_add_of_nonneg_right q) L0 (by linarith)
  · have a : s ≤ (L + √s) ^ 2 := by
      have := sq_sqrt s0
      nlinarith [mul_nonneg L0 q]
    have b := mul_le_mul hC₀ a s0 (sq_nonneg _)
    rw [mul_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    linarith

/-- beyond `R_0` the excess is at least half of the largest point -/
theorem half_le_excess {w : Fin l → C(I, ℝ)} {τ : I} {r : ℝ} (hL : 2 ≤ L) (hr : 4 * L ≤ r)
    (h : r < ⨆ i, |pathAt X Y w τ i|) : (⨆ i, |pathAt X Y w τ i|) / 2 ≤ excess X Y L τ w := by
  refine le_trans ?_ (le_max_left _ _)
  linarith

/-- **l. 11561-11570**: the tail of the tilted law -/
theorem tilted_tail_le (C0 : 0 < C) (hD : IsBridgePotential C D) (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X)
    (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (hθ : θ ∈ Icc (0 : ℝ) 1) {C₀ : ℝ}
    (C04 : 4 ≤ C₀) (hC₀ : 64 * (8 * C + 3) ≤ C₀ ^ 2) (τ : I) (r : ℝ) (hr : tailRadius C₀ L n ≤ r) :
    tiltedLaw D θ X Y {w | ∃ i, r < |pathAt X Y w τ i|} ≤ ENNReal.ofReal (3 * exp (-(1 / 64 * r ^ 2))) := by
  obtain ⟨R4, Rn⟩ := radius_facts C04 hC₀ n hL
  obtain ⟨ls, -⟩ := log_A_le n hL
  have r4 : 4 * L ≤ r := R4.trans hr
  have r0 : 0 ≤ r := by linarith
  set S : Set (Fin l → C(I, ℝ)) := {w | r < ⨆ i, |pathAt X Y w τ i|} with hS
  have mS : MeasurableSet S := measurableSet_lt measurable_const (measurable_top X Y τ)
  have sub : {w : Fin l → C(I, ℝ) | ∃ i, r < |pathAt X Y w τ i|} ⊆ S :=
    fun w ⟨i, hi⟩ => hi.trans_le (abs_le_top w τ i)
  have free : orderedLaw X Y S ≤ ENNReal.ofReal (exp (-(r ^ 2 / 32)) * (3 * exp (2 * n))) := by
    have m : Measurable fun w => ENNReal.ofReal (exp (excess X Y L τ w ^ 2 / 8)) := by
      have := measurable_excess X Y L τ
      fun_prop
    have pt (w : Fin l → C(I, ℝ)) : S.indicator 1 w ≤
        ENNReal.ofReal (exp (-(r ^ 2 / 32))) * ENNReal.ofReal (exp (excess X Y L τ w ^ 2 / 8)) := by
      by_cases h : w ∈ S
      · rw [indicator_of_mem h, Pi.one_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        refine ENNReal.one_le_ofReal.2 (one_le_exp ?_)
        have a := half_le_excess (Y := Y) (X := X) hL r4 h
        have b : r / 2 ≤ excess X Y L τ w := le_trans (div_le_div_of_nonneg_right h.le zero_le_two) a
        have c := pow_le_pow_left₀ (by linarith) b 2
        linarith
      · rw [indicator_of_notMem h]
        exact zero_le
    rw [← lintegral_indicator_one mS]
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul _ m, ENNReal.ofReal_mul (exp_pos _).le]
    exact mul_le_mul_right (lintegral_exp_excess hln hL hX hY bX bY τ) _
  refine (measure_mono sub).trans ?_
  rw [← lintegral_indicator_one mS]
  refine (lintegral_tilted_le C0 hD hln hL hX hY bX bY hθ _ (measurable_one.indicator mS)).trans ?_
  rw [lintegral_indicator_one mS]
  refine (mul_le_mul_right free _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have two : (2 : ℝ) * n ≤ 3 * (n * log (2 + n + L)) := by nlinarith [mul_le_mul_of_nonneg_left ls n0]
  have sq : tailRadius C₀ L n ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hr 2
  have e : exp (8 * C * n * log (2 + n + L)) * (exp (-(r ^ 2 / 32)) * (3 * exp (2 * n))) =
      3 * exp (8 * C * n * log (2 + n + L) + -(r ^ 2 / 32) + 2 * n) := by
    rw [exp_add, exp_add]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
  linarith

/-- **l. 11571-11575**: the error of the extension of `D` by its endpoint values -/
theorem lintegral_trunc_le (C0 : 0 < C) (hD : IsBridgePotential C D) (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X)
    (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (hθ : θ ∈ Icc (0 : ℝ) 1) {C₀ : ℝ}
    (C04 : 4 ≤ C₀) (hC₀ : 64 * (8 * C + 3) ≤ C₀ ^ 2) (τ : I) :
    ∫⁻ w, ENNReal.ofReal (∑ i, |D τ (pathAt X Y w τ i) -
      D τ (max (-tailRadius C₀ L n) (min (tailRadius C₀ L n) (pathAt X Y w τ i)))|) ∂tiltedLaw D θ X Y ≤
        ENNReal.ofReal (384 * C) := by
  obtain ⟨R4, Rn⟩ := radius_facts C04 hC₀ n hL
  obtain ⟨ls, -⟩ := log_A_le n hL
  set R := tailRadius C₀ L n with hR
  have R0 : 0 ≤ R := by linarith
  have mD : Continuous (D τ) :=
    hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨τ.2, mem_univ _⟩
  set g : (Fin l → C(I, ℝ)) → ℝ≥0∞ := fun w => ENNReal.ofReal (∑ i, |D τ (pathAt X Y w τ i) -
    D τ (max (-R) (min R (pathAt X Y w τ i)))|) with hg
  have mg : Measurable g := by
    refine (Finset.measurable_sum _ fun i _ => ?_).ennreal_ofReal
    have c := continuous_pathAt_paths X Y τ i
    exact ((mD.comp c).sub (mD.comp (continuous_const.max (continuous_const.min c)))).abs.measurable
  set K : ℝ := 128 * C * n * exp (-(R ^ 2 / 64)) with hK
  have K0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ 128 * C := by positivity
    exact mul_nonneg (mul_nonneg this n.cast_nonneg) (exp_pos _).le
  have pt (w : Fin l → C(I, ℝ)) : g w ≤ ENNReal.ofReal K * ENNReal.ofReal (exp (excess X Y L τ w ^ 2 / 8)) := by
    rw [← ENNReal.ofReal_mul K0]
    refine ENNReal.ofReal_le_ofReal ?_
    have inside (x : ℝ) (h : |x| ≤ R) : max (-R) (min R x) = x := by
      obtain ⟨a, b⟩ := abs_le.1 h
      rw [min_eq_right b, max_eq_right a]
    set M := ⨆ i, |pathAt X Y w τ i| with hM
    by_cases h : M ≤ R
    · have z : ∑ i, |D τ (pathAt X Y w τ i) - D τ (max (-R) (min R (pathAt X Y w τ i)))| = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [inside _ ((abs_le_top w τ i).trans h), sub_self, abs_zero]
      rw [z]
      exact mul_nonneg K0 (exp_pos _).le
    rw [not_le] at h
    have each (i : Fin l) : |D τ (pathAt X Y w τ i) - D τ (max (-R) (min R (pathAt X Y w τ i)))| ≤
        2 * C * (1 + M ^ 2) := by
      set x := pathAt X Y w τ i with hx
      have xM : |x| ≤ M := abs_le_top w τ i
      have x2 : x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) xM 2
      by_cases hi : |x| ≤ R
      · rw [inside _ hi, sub_self, abs_zero]
        positivity
      rw [not_le] at hi
      set y := max (-R) (min R x) with hy
      have y2 : y ^ 2 ≤ x ^ 2 := by
        refine sq_le_sq.2 (le_trans (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩) ?_)
        exact hi.le
      have a := hD.le τ τ.2 x
      have b := hD.le τ τ.2 y
      have c := hD.ge_sq τ τ.2 x
      have d := hD.ge_sq τ τ.2 y
      have e := mul_le_mul_of_nonneg_left (show 1 + y ^ 2 ≤ 1 + x ^ 2 by linarith) C0.le
      have f := mul_le_mul_of_nonneg_left (show 1 + x ^ 2 ≤ 1 + M ^ 2 by linarith) C0.le
      have g' := mul_nonneg C0.le (sq_nonneg x)
      rw [abs_le]
      constructor <;> linarith
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun i (_ : i ∈ Finset.univ) => each i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
    have big : 1 + M ^ 2 ≤ 64 * exp (-(R ^ 2 / 64)) * exp (excess X Y L τ w ^ 2 / 8) := by
      have a := add_one_le_exp (M ^ 2 / 64)
      have b : M / 2 ≤ excess X Y L τ w := half_le_excess hL R4 h
      have c := pow_le_pow_left₀ (by linarith) b 2
      have d := pow_le_pow_left₀ R0 h.le 2
      have e : exp (M ^ 2 / 64) ≤ exp (-(R ^ 2 / 64)) * exp (excess X Y L τ w ^ 2 / 8) := by
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        linarith
      linarith
    have ln : (l : ℝ) ≤ n := by exact_mod_cast hln
    refine sum.trans ?_
    have a := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 2 * C by linarith)
    have b := mul_le_mul ln a (by positivity) (n.cast_nonneg (α := ℝ))
    refine b.trans_eq ?_
    rw [hK]
    ring
  have m : Measurable fun w => ENNReal.ofReal (exp (excess X Y L τ w ^ 2 / 8)) := by
    have := measurable_excess X Y L τ
    fun_prop
  have free : ∫⁻ w, g w ∂orderedLaw X Y ≤ ENNReal.ofReal (K * (3 * exp (2 * n))) := by
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul _ m, ENNReal.ofReal_mul K0]
    exact mul_le_mul_right (lintegral_exp_excess hln hL hX hY bX bY τ) _
  refine (lintegral_tilted_le C0 hD hln hL hX hY bX bY hθ g mg).trans ((mul_le_mul_right free _).trans ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have ne : (n : ℝ) ≤ exp n := by
    have := add_one_le_exp (n : ℝ)
    linarith
  have three : (3 : ℝ) * n ≤ 3 * (n * log (2 + n + L)) := by nlinarith [mul_le_mul_of_nonneg_left ls n0]
  have ex : exp (8 * C * n * log (2 + n + L)) * exp (-(R ^ 2 / 64)) * exp (2 * n) * exp n ≤ 1 := by
    rw [← exp_add, ← exp_add, ← exp_add]
    refine exp_le_one_iff.2 ?_
    linarith
  calc exp (8 * C * n * log (2 + n + L)) * (K * (3 * exp (2 * n)))
      = 384 * C * (exp (8 * C * n * log (2 + n + L)) * exp (-(R ^ 2 / 64)) * exp (2 * n) * n) := by
        rw [hK]
        ring
    _ ≤ 384 * C * (exp (8 * C * n * log (2 + n + L)) * exp (-(R ^ 2 / 64)) * exp (2 * n) * exp n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ne (by positivity)) (by positivity)
    _ ≤ 384 * C * 1 := mul_le_mul_of_nonneg_left ex (by positivity)
    _ = 384 * C := mul_one _

theorem isFiniteMeasure_countLaw (hD : IsBridgePotential C D) (hX : StrictMono X) (hY : StrictMono Y)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) :
    IsFiniteMeasure (countLaw D θ X Y τ) ∧ (countLaw D θ X Y τ).real univ = l := by
  have := isProbabilityMeasure_tiltedLaw hD hX hY hθ
  have m (i : Fin l) : Measurable fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i :=
    (continuous_pathAt_paths X Y τ i).measurable
  have v : countLaw D θ X Y τ univ = l := by
    simp only [countLaw, FunLike.coe_sum, Finset.sum_apply, Measure.map_apply (m _) .univ, preimage_univ,
      measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨⟨v ▸ ENNReal.natCast_lt_top l⟩, ?_⟩
  rw [measureReal_def, v, ENNReal.toReal_natCast]

/-- the integral against the counts and against the extension of `D` differ by the truncation error -/
theorem count_trunc_le (C0 : 0 < C) (hD : IsBridgePotential C D) (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X)
    (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (hθ : θ ∈ Icc (0 : ℝ) 1) {C₀ : ℝ}
    (C04 : 4 ≤ C₀) (hC₀ : 64 * (8 * C + 3) ≤ C₀ ^ 2) (τ : I)
    (ib : Integrable (fun x => D τ (max (-tailRadius C₀ L n) (min (tailRadius C₀ L n) x))) (countLaw D θ X Y τ)) :
    |(∫ x, D τ x ∂countLaw D θ X Y τ) -
      ∫ x, D τ (max (-tailRadius C₀ L n) (min (tailRadius C₀ L n) x)) ∂countLaw D θ X Y τ| ≤ 384 * C := by
  have h := lintegral_trunc_le C0 hD hln hL hX hY bX bY hθ C04 hC₀ τ
  set R := tailRadius C₀ L n with hR
  have := isProbabilityMeasure_tiltedLaw hD hX hY hθ
  have m (i : Fin l) : Measurable fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i :=
    (continuous_pathAt_paths X Y τ i).measurable
  have mD : Continuous (D τ) :=
    hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨τ.2, mem_univ _⟩
  set f : ℝ → ℝ := fun x => D τ x - D τ (max (-R) (min R x)) with hf
  have mf : Continuous f := mD.sub (mD.comp (continuous_const.max (continuous_const.min continuous_id)))
  have i1 : Integrable (D τ) (countLaw D θ X Y τ) := integrable_countLaw hD hX hY hθ τ
  have if' : Integrable f (countLaw D θ X Y τ) := i1.sub ib
  have j (i : Fin l) : Integrable f ((tiltedLaw D θ X Y).map fun w => pathAt X Y w τ i) := by
    rw [countLaw] at if'
    exact integrable_finsetSum_measure.1 if' i (Finset.mem_univ i)
  have k (i : Fin l) : Integrable (fun w => f (pathAt X Y w τ i)) (tiltedLaw D θ X Y) :=
    (integrable_map_measure mf.aestronglyMeasurable (m i).aemeasurable).1 (j i)
  have e : ∫ x, f x ∂countLaw D θ X Y τ = ∫ w, ∑ i, f (pathAt X Y w τ i) ∂tiltedLaw D θ X Y := by
    rw [countLaw, integral_finsetSum_measure fun i _ => j i, integral_finsetSum _ fun i _ => k i]
    exact Finset.sum_congr rfl fun i _ => integral_map (m i).aemeasurable mf.aestronglyMeasurable
  rw [← integral_sub i1 ib]
  change |∫ x, f x ∂countLaw D θ X Y τ| ≤ 384 * C
  rw [e]
  have ks : Integrable (fun w => ∑ i, |f (pathAt X Y w τ i)|) (tiltedLaw D θ X Y) :=
    integrable_finsetSum _ fun i _ => (k i).abs
  have le : |∫ w, ∑ i, f (pathAt X Y w τ i) ∂tiltedLaw D θ X Y| ≤
      ∫ w, ∑ i, |f (pathAt X Y w τ i)| ∂tiltedLaw D θ X Y :=
    abs_integral_le_integral_abs.trans (integral_mono (integrable_finsetSum _ fun i _ => k i).abs ks
      fun w => Finset.abs_sum_le_sum_abs _ _)
  refine le.trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal ks (.of_forall fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  exact h

/-- **N247, l. 11539-11596**: the second moment, the lower bound of `Z_{θD}`, the tail of the tilted law, the error of
the truncation of `D`, and the bound of the derivative of the logarithm. All constants depend on `C` only -/
theorem tilted_tail {C : ℝ} (hC : 0 < C) : ∃ C₀ C' c' : ℝ, 4 ≤ C₀ ∧ 0 < C' ∧ 0 < c' ∧ ∀ D, IsBridgePotential C D →
    ∀ (n l : ℕ) (L : ℝ) (X Y : Fin l → ℝ), l ≤ n → 2 ≤ L → StrictMono X → StrictMono Y → (∀ i, |X i| ≤ L) → (∀ i, |Y i| ≤ L) →
    ∀ θ ∈ Icc (0 : ℝ) 1,
      (∀ τ : I, Integrable (fun w => (⨆ i, |pathAt X Y w τ i|) ^ 2) (orderedLaw X Y) ∧
        ∫ w, (⨆ i, |pathAt X Y w τ i|) ^ 2 ∂orderedLaw X Y ≤ C' * (1 + L ^ 2 + n)) ∧
      θ * ∫ w, pathH D X Y w ∂orderedLaw X Y ≤ Real.log (detRatio (scaled θ D) (List.ofFn X) (List.ofFn Y)) ∧
      -(C' * n * Real.log (2 + n + L)) ≤ θ * ∫ w, pathH D X Y w ∂orderedLaw X Y ∧
      (∀ τ : I, ∀ r ≥ tailRadius C₀ L n,
        tiltedLaw D θ X Y {w | ∃ i, r < |pathAt X Y w τ i|} ≤ ENNReal.ofReal (C' * Real.exp (-(c' * r ^ 2)))) ∧
      (∀ τ : I, (τ : ℝ) ∈ Ioo (0 : ℝ) 1 → ∫ w, ∑ i, |D τ (pathAt X Y w τ i) -
        D τ (max (-tailRadius C₀ L n) (min (tailRadius C₀ L n) (pathAt X Y w τ i)))| ∂tiltedLaw D θ X Y ≤ C') ∧
      ∀ X' Y' : Fin (l + 1) → ℝ, l + 1 ≤ n → IsInsertion X Y X' Y' → (∀ i, |X' i| ≤ L) → (∀ i, |Y' i| ≤ L) →
        ∫ τ : I, |∫ x, D τ x ∂countLaw D θ X' Y' τ - ∫ x, D τ x ∂countLaw D θ X Y τ| ≤ C' * tailRadius C₀ L n := by
  have sq : 64 * (8 * C + 3) ≤ (√(64 * (8 * C + 3)) + 4) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 64 * (8 * C + 3) := by positivity
    have a := sq_sqrt h0
    nlinarith [sqrt_nonneg (64 * (8 * C + 3))]
  set C₀ : ℝ := √(64 * (8 * C + 3)) + 4 with hC₀
  have C04 : 4 ≤ C₀ := le_add_of_nonneg_left (sqrt_nonneg _)
  refine ⟨C₀, 800 * C + 40, 1 / 64, C04, by positivity, by norm_num, ?_⟩
  intro D hD n l L X Y hln hL hX hY bX bY θ hθ
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have prob := isProbabilityMeasure_orderedLaw hD hX hY
  obtain ⟨ls, lA⟩ := log_A_le n hL
  refine ⟨fun τ => ?_, ?_, ?_, fun τ r hr => ?_, fun τ _ => ?_, fun X' Y' hln' ins bX' bY' => ?_⟩
  · obtain ⟨i, v⟩ := second_moment hln hL hX hY bX bY τ
    exact ⟨i, v.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  · have j := convexOn_exp.map_integral_le (μ := orderedLaw X Y) (f := fun w => θ * pathH D X Y w)
      continuous_exp.continuousOn isClosed_univ (.of_forall fun _ => mem_univ _)
      ((integrable_pathH_orderedLaw hD hX hY).const_mul θ) (integrable_exp_orderedLaw hD hX hY hθ)
    rw [integral_const_mul] at j
    rw [detRatio_eq hD hX hY hθ, le_log_iff_exp_le (integral_exp_orderedLaw_pos hD hX hY hθ)]
    exact j
  · have h := integral_pathH_ge hC hD hln hL hX hY bX bY
    set K : ℝ := C * n * (1 + log (1 + 36 * (1 + L ^ 2 + n))) with hK
    have A1 : (1 : ℝ) ≤ 1 + 36 * (1 + L ^ 2 + n) := by
      have : (0 : ℝ) ≤ 36 * (1 + L ^ 2 + n) := by positivity
      linarith
    have K0 : 0 ≤ K := by
      have := log_nonneg A1
      exact mul_nonneg (mul_nonneg hC.le n0) (by linarith)
    have a := mul_le_mul_of_nonneg_left h hθ.1
    have b := mul_le_mul_of_nonneg_right hθ.2 K0
    have c : K ≤ (800 * C + 40) * n * log (2 + n + L) := by
      have d := mul_le_mul_of_nonneg_left lA (mul_nonneg hC.le n0)
      have e := mul_le_mul_of_nonneg_right (show 7 * C ≤ 800 * C + 40 by linarith)
        (mul_nonneg n0 (zero_le_one.trans ls))
      rw [hK]
      linarith
    linarith
  · refine (tilted_tail_le hC hD hln hL hX hY bX bY hθ C04 sq τ r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  · have h := lintegral_trunc_le hC hD hln hL hX hY bX bY hθ C04 sq τ
    set R := tailRadius C₀ L n with hR
    have mD : Continuous (D τ) :=
      hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨τ.2, mem_univ _⟩
    have m : Measurable fun w : Fin l → C(I, ℝ) => ∑ i, |D τ (pathAt X Y w τ i) -
        D τ (max (-R) (min R (pathAt X Y w τ i)))| := by
      refine Finset.measurable_sum _ fun i _ => ?_
      have c := continuous_pathAt_paths X Y τ i
      exact ((mD.comp c).sub (mD.comp (continuous_const.max (continuous_const.min c)))).abs.measurable
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      m.aestronglyMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (by linarith)
  · obtain ⟨R4, -⟩ := radius_facts C04 sq n hL
    have trunc := fun (τ : I) (ib : Integrable (fun x => D τ (max (-tailRadius C₀ L n) (min (tailRadius C₀ L n) x)))
        (countLaw D θ X Y τ)) => count_trunc_le hC hD hln hL hX hY bX bY hθ C04 sq τ ib
    have hX' := ins.1
    have hY' := ins.2.1
    have trunc' := fun (τ : I) (ib : Integrable (fun x => D τ (max (-tailRadius C₀ L n) (min (tailRadius C₀ L n) x)))
        (countLaw D θ X' Y' τ)) => count_trunc_le hC hD hln' hL hX' hY' bX' bY' hθ C04 sq τ ib
    set R := tailRadius C₀ L n with hR
    have R1 : 1 ≤ R := by linarith
    set Δ : I → ℝ := fun τ => ∫ x, D τ x ∂countLaw D θ X' Y' τ - ∫ x, D τ x ∂countLaw D θ X Y τ with hΔ
    have iΔ : Integrable Δ :=
      (integral_pathH_tilted hD hX' hY' hθ).1.sub (integral_pathH_tilted hD hX hY hθ).1
    set V : I → ℝ≥0∞ := fun τ => eVariationOn (D τ) (Icc (-R) R) with hV
    have pt : ∀ᵐ τ : I, ENNReal.ofReal |Δ τ| ≤ ENNReal.ofReal (769 * C) + 2 * V τ := by
      refine .of_forall fun τ => ?_
      by_cases top : V τ = ⊤
      · rw [top, ENNReal.mul_top two_ne_zero, add_top]
        exact le_top
      obtain ⟨f1, -⟩ := isFiniteMeasure_countLaw hD hX hY hθ τ
      obtain ⟨f2, -⟩ := isFiniteMeasure_countLaw hD hX' hY' hθ τ
      have T : (countLaw D θ X' Y' τ).real univ = (countLaw D θ X Y τ).real univ + 1 := by
        rw [(isFiniteMeasure_countLaw hD hX' hY' hθ τ).2, (isFiniteMeasure_countLaw hD hX hY hθ τ).2]
        push_cast
        ring
      obtain ⟨i1, i2, d⟩ := clamp_diff (μ := countLaw D θ X Y τ) (ν := countLaw D θ X' Y' τ)
        (fun r => count_difference hD ins hθ τ r) T (D := D τ) (R := R) (by linarith) top
      have a := abs_le.1 (trunc τ i1)
      have b := abs_le.1 (trunc' τ i2)
      have c := abs_le.1 d
      have z : |D τ 0| ≤ C := by
        have u := hD.le τ τ.2 0
        have w := hD.ge_sq τ τ.2 0
        rw [abs_le]
        constructor <;> linarith
      have main : |Δ τ| ≤ 769 * C + 2 * (V τ).toReal := by
        rw [abs_le, hΔ, hV]
        constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
      refine (ENNReal.ofReal_le_ofReal main).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_toReal top, ENNReal.ofReal_ofNat]
    have var : ∫⁻ τ : I, V τ ≤ ENNReal.ofReal (C * R) := by
      have e : ∫⁻ τ : I, V τ = ∫⁻ τ in Icc (0 : ℝ) 1, eVariationOn (D τ) (Icc (-R) R) :=
        lintegral_subtype_comap (μ := volume) measurableSet_Icc fun τ : ℝ => eVariationOn (D τ) (Icc (-R) R)
      rw [e]
      exact hD.variation R R1
    have total : ∫⁻ τ : I, ENNReal.ofReal |Δ τ| ≤ ENNReal.ofReal (769 * C + 2 * (C * R)) := by
      refine (lintegral_mono_ae pt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ENNReal.ofReal_add (by positivity)
        (mul_nonneg zero_le_two (mul_nonneg hC.le (by linarith))), ENNReal.ofReal_mul (p := 2) zero_le_two,
        ENNReal.ofReal_ofNat]
      exact add_le_add le_rfl (mul_le_mul_right var _)
    change ∫ τ : I, |Δ τ| ≤ (800 * C + 40) * R
    have nn : (0 : ℝ) ≤ 769 * C + 2 * (C * R) :=
      add_nonneg (by positivity) (mul_nonneg zero_le_two (mul_nonneg hC.le (by linarith)))
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun τ => abs_nonneg _) iΔ.abs.aestronglyMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal nn total).trans ?_
    have a := mul_le_mul_of_nonneg_left R1 (show (0 : ℝ) ≤ 769 * C by positivity)
    have b := mul_le_mul_of_nonneg_right (show 771 * C ≤ 800 * C + 40 by linarith) (show (0 : ℝ) ≤ R by linarith)
    linarith

end SGF.BridgeText
