module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import SinkhornGradientFlow.Flow.SampleMean
import SinkhornGradientFlow.Flow.GridRounding
import SinkhornGradientFlow.Empirical.SelfSystem

/-! # The distance of a sample to its law

Manuscript, lines 12277–12292: the fourth power of the `W₄` distance of a sample to its law tends to zero in mean, uniformly over a class with a
Gaussian moment bound, and the bracket of the quantiles of two laws. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

/-- rounding towards zero to the multiples of `δ` in `[-A, A]`, and to zero outside -/
theorem exists_rounding {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) : ∃ (G : Finset ℝ) (π : ℝ → ℝ), (∀ z ∈ G, |z| ≤ A) ∧ (0 : ℝ) ∈ G ∧ Measurable π ∧ (∀ x, π x ∈ G) ∧
    (∀ x, |x| ≤ A → |π x - x| ≤ δ) ∧ ∀ x, A < |x| → π x = 0 := by
  set k : ℝ → ℤ := fun x => if 0 ≤ x then ⌊x / δ⌋ else ⌈x / δ⌉ with hk
  have mk : Measurable k := Measurable.ite measurableSet_Ici (Int.measurable_floor.comp (measurable_id.div_const δ)) (Int.measurable_ceil.comp (measurable_id.div_const δ))
  have key : ∀ x, |δ * k x| ≤ |x| ∧ |δ * k x - x| ≤ δ := fun x => by
    by_cases h : 0 ≤ x
    · have e : k x = ⌊x / δ⌋ := ite_eq_left h
      have f1 := Int.floor_le (x / δ)
      have f2 := Int.lt_floor_add_one (x / δ)
      have f3 : (0 : ℝ) ≤ ⌊x / δ⌋ := by exact_mod_cast Int.floor_nonneg.2 (div_nonneg h hδ.le)
      rw [le_div_iff₀ hδ] at f1
      rw [div_lt_iff₀ hδ] at f2
      rw [e, abs_of_nonneg (mul_nonneg hδ.le f3), abs_of_nonneg h, abs_le]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have e : k x = ⌈x / δ⌉ := ite_eq_right h
      have h' : x < 0 := not_le.1 h
      have f1 := Int.le_ceil (x / δ)
      have f2 := Int.ceil_lt_add_one (x / δ)
      have f3 : (⌈x / δ⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.2 (by simpa using (div_neg_of_neg_of_pos h' hδ).le)
      rw [div_le_iff₀ hδ] at f1
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at f2
      rw [e, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hδ.le f3), abs_of_neg h', abs_le]
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨((Finset.Icc (-⌈A / δ⌉) ⌈A / δ⌉).image fun j : ℤ => δ * (j : ℝ)).filter fun z => |z| ≤ A, fun x => if |x| ≤ A then δ * k x else 0,
    fun z hz => (Finset.mem_filter.1 hz).2, ?_, ?_, fun x => ?_, fun x hx => ?_, fun x hx => ite_eq_right (not_le.2 hx)⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨0, ?_, by simp⟩, by simpa using hA.le⟩
    have : 0 ≤ ⌈A / δ⌉ := Int.ceil_nonneg (by positivity)
    exact Finset.mem_Icc.2 ⟨by omega, this⟩
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (((measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp mk).const_mul δ) measurable_const
  · by_cases h : |x| ≤ A
    · simp only [h, ite_true]
      have b := (key x).1.trans h
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k x, ?_, rfl⟩, b⟩
      rw [abs_mul, abs_of_pos hδ, mul_comm, ← le_div_iff₀ hδ] at b
      have b2 := b.trans (Int.le_ceil (A / δ))
      rw [abs_le] at b2
      exact Finset.mem_Icc.2 ⟨by exact_mod_cast b2.1, by exact_mod_cast b2.2⟩
    · simp only [h, ite_false]
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨0, ?_, by simp⟩, by simpa using hA.le⟩
      have : 0 ≤ ⌈A / δ⌉ := Int.ceil_nonneg (by positivity)
      exact Finset.mem_Icc.2 ⟨by omega, this⟩
  · simp only [hx, ite_true]; exact (key x).2

/-- the fourth moment of the tails over a class with a Gaussian moment bound -/
theorem tail_four_le {c C : ℝ} (hc : 0 < c) {r : Measure ℝ} (hr : GaussianMomentLE c C r) {A : ℝ} (hA : 0 < A) :
    ∫⁻ x in {x : ℝ | A < |x|}, ENNReal.ofReal (x ^ 4) ∂r ≤ ENNReal.ofReal (6 / (c ^ 3 * A ^ 2) * max C 0) := by
  have mA : MeasurableSet {x : ℝ | A < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have hr' : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂r ≤ ENNReal.ofReal (max C 0) := by
    refine le_trans (le_of_eq ?_) (hr.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    simp only [Real.norm_eq_abs, sq_abs]
  rw [← lintegral_indicator mA, ENNReal.ofReal_mul (by positivity)]
  refine le_trans (lintegral_mono fun x => ?_) ((lintegral_const_mul' (ENNReal.ofReal (6 / (c ^ 3 * A ^ 2))) (fun x : ℝ => ENNReal.ofReal (Real.exp (c * x ^ 2))) ENNReal.ofReal_ne_top).trans_le (by gcongr))
  by_cases h : A < |x|
  · rw [indicator_of_mem (by exact h), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e := Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) 3
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)] at e
    have a : A ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc x ^ 4 * (c ^ 3 * A ^ 2) ≤ x ^ 4 * (c ^ 3 * x ^ 2) := by gcongr
      _ = (c * x ^ 2) ^ 3 := by ring
      _ ≤ _ := by linarith
  · rw [indicator_of_notMem (by exact h)]; exact zero_le

theorem add_three_pow_four_le (a b c : ℝ≥0∞) : (a + b + c) ^ 4 ≤ 81 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h : ∀ m : ℝ≥0∞, a ≤ m → b ≤ m → c ≤ m → m ^ 4 ≤ a ^ 4 + b ^ 4 + c ^ 4 → (a + b + c) ^ 4 ≤ 81 * (a ^ 4 + b ^ 4 + c ^ 4) := fun m ha hb hc hm => by
    calc (a + b + c) ^ 4 ≤ (3 * m) ^ 4 := by
          gcongr
          calc a + b + c ≤ m + m + m := by gcongr
            _ = 3 * m := by ring
      _ = 81 * m ^ 4 := by rw [mul_pow]; norm_num
      _ ≤ _ := by gcongr
  rcases le_total a b with ab | ab <;> rcases le_total b c with bc | bc <;> rcases le_total a c with ac | ac
  · exact h c ac bc le_rfl le_add_self
  · exact h c (ab.trans bc) bc le_rfl le_add_self
  · exact h b ab le_rfl bc (le_add_self.trans le_self_add)
  · exact h b ab le_rfl bc (le_add_self.trans le_self_add)
  · exact h c ac bc le_rfl le_add_self
  · exact h a le_rfl ab ac (le_self_add.trans le_self_add)
  · exact h a le_rfl ab (bc.trans ab) (le_self_add.trans le_self_add)
  · exact h a le_rfl ab ac (le_self_add.trans le_self_add)

/-- the mean of the fourth power of the distance, with explicit errors -/
theorem sample_dist_mean (r : PTwo ℝ) (Ω : Type) [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr) {T : ℝ≥0∞}
    {A δ : ℝ} (hT : ∫⁻ x in {x : ℝ | A < |x|}, ENNReal.ofReal (x ^ 4) ∂r.meas ≤ T) (h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂r.meas < ⊤) (hA : 0 < A) (hδ : 0 < δ) (G : Finset ℝ) (hG : ∀ z ∈ G, |z| ≤ A) (h0 : (0 : ℝ) ∈ G) (π : ℝ → ℝ)
    (hπ : Measurable π) (hπG : ∀ x, π x ∈ G) (hπ1 : ∀ x, |x| ≤ A → |π x - x| ≤ δ) (hπ2 : ∀ x, A < |x| → π x = 0)
    (l : ℕ) [NeZero l] :
    ∫⁻ w, wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas r.meas ^ 4 ∂Pr ≤
      81 * ((ENNReal.ofReal (δ ^ 4) + T) + ENNReal.ofReal ((2 * A) ^ 4 * G.card / √l) + (ENNReal.ofReal (δ ^ 4) + T)) := by
  have mA : MeasurableSet {x : ℝ | A < |x|} := measurableSet_lt measurable_const (by fun_prop)
  set F : ℝ → ℝ≥0∞ := {x : ℝ | A < |x|}.indicator fun x => ENNReal.ofReal (x ^ 4) with hF
  have mF : Measurable F := (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 4)).indicator mA
  have hd : Measurable fun z : ℝ × ℝ => edist z.1 z.2 := measurable_edist
  have ms : ∀ z, MeasurableSet (π ⁻¹' {z}) := fun z => hπ (measurableSet_singleton z)
  set B : Ω → ℝ≥0∞ := fun w => ENNReal.ofReal ((2 * A) ^ 4) * ∑ z ∈ G, ENNReal.ofReal |(empirical fun i : Fin l => ξ i w).meas.real (π ⁻¹' {z}) - r.meas.real (π ⁻¹' {z})| with hB
  have mB : AEMeasurable B Pr := (Finset.aemeasurable_fun_sum _ fun z _ => aemeasurable_weight_error hξ hi (ms z) l).const_mul _
  have k0 : wassersteinEDist 4 (r.meas.map π) r.meas ^ 4 ≤ ENNReal.ofReal (δ ^ 4) + T := by
    rw [wassersteinEDist_comm hd]
    exact (dist_rounding_le r.meas hπ hπ1 hπ2).trans (add_le_add le_rfl hT)
  have pw : ∀ w, wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas r.meas ^ 4 ≤
      81 * (((ENNReal.ofReal (δ ^ 4) + ∫⁻ x, F x ∂(empirical fun i : Fin l => ξ i w).meas) + (ENNReal.ofReal (δ ^ 4) + T)) + B w) := fun w => by
    set m := (empirical fun i : Fin l => ξ i w).meas with hm
    have p1 : IsProbabilityMeasure (m.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    have p2 : IsProbabilityMeasure (r.meas.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    have t : wassersteinEDist 4 m r.meas ≤ wassersteinEDist 4 m (m.map π) + wassersteinEDist 4 (m.map π) (r.meas.map π) + wassersteinEDist 4 (r.meas.map π) r.meas :=
      (wassersteinEDist_triangle hd (by norm_num) _ (r.meas.map π) _).trans (add_le_add (wassersteinEDist_triangle hd (by norm_num) _ (m.map π) _) le_rfl)
    refine (pow_le_pow_left₀ zero_le t 4).trans ((add_three_pow_four_le _ _ _).trans ?_)
    have a1 := dist_rounding_le m hπ hπ1 hπ2
    rw [← lintegral_indicator mA] at a1
    have a2 := dist_rounded_le m r.meas hG hπ hπG
    refine mul_le_mul_right ((add_le_add (add_le_add a1 a2) k0).trans_eq ?_) _
    rw [add_right_comm]
  refine (lintegral_mono pw).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ mB, lintegral_add_right _ measurable_const, lintegral_add_left measurable_const, lintegral_sample_average hξ mF l]
  simp only [lintegral_const, measure_univ, mul_one]
  have b : ∫⁻ w, B w ∂Pr ≤ ENNReal.ofReal ((2 * A) ^ 4 * G.card / √l) := by
    rw [hB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun z _ => aemeasurable_weight_error hξ hi (ms z) l]
    exact (grid_rounding r h4 Ω Pr ξ hξ hi A δ hA hδ G hG h0 π hπ hπG hπ1 hπ2 l).2.2
  have e : ∫⁻ x, F x ∂r.meas ≤ T := by rw [hF, lintegral_indicator mA]; exact hT
  refine mul_le_mul_right ((add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) b).trans_eq ?_) _
  rw [add_right_comm]

theorem sample_wasserstein {c : ℝ} (hc : 0 < c) (C η : ℝ) (hη : 0 < η) : ∃ l₀ : ℕ, ∀ r : PTwo ℝ, GaussianMomentLE c C r.meas →
    ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ),
      (∀ i, HasLaw (ξ i) r.meas Pr) → iIndepFun ξ Pr → ∀ (l : ℕ) [NeZero l], l₀ ≤ l →
        ∫⁻ w, wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas r.meas ^ 4 ∂Pr ≤ ENNReal.ofReal η := by
  have C0 : 0 ≤ max C 0 := le_max_right _ _
  set e := η / 405 with he
  have e0 : 0 < e := by positivity
  -- the cut-off
  obtain ⟨A, hA, tA⟩ : ∃ A : ℝ, 0 < A ∧ 6 / (c ^ 3 * A ^ 2) * max C 0 ≤ e := by
    refine ⟨√(6 * max C 0 / (c ^ 3 * e)) + 1, by positivity, ?_⟩
    have s := Real.sq_sqrt (show 0 ≤ 6 * max C 0 / (c ^ 3 * e) by positivity)
    have s0 := Real.sqrt_nonneg (6 * max C 0 / (c ^ 3 * e))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 6 * max C 0 = 6 * max C 0 / (c ^ 3 * e) * (c ^ 3 * e) := by field_simp
      _ ≤ (√(6 * max C 0 / (c ^ 3 * e)) + 1) ^ 2 * (c ^ 3 * e) := by gcongr; nlinarith
      _ = _ := by ring
  obtain ⟨δ, hδ, tδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 4 ≤ e :=
    ⟨min 1 e, by positivity, (pow_le_of_le_one (by positivity) (min_le_left _ _) (by norm_num)).trans (min_le_right _ _)⟩
  obtain ⟨G, π, hG, h0, hπ, hπG, hπ1, hπ2⟩ := exists_rounding hA hδ
  obtain ⟨l₀, hl⟩ := exists_nat_ge (((2 * A) ^ 4 * G.card / e) ^ 2)
  refine ⟨l₀, fun r hr Ω _ Pr _ ξ hξ hi l _ hll => ?_⟩
  have T := (tail_four_le hc hr hA).trans (ENNReal.ofReal_le_ofReal tA)
  have h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂r.meas < ⊤ := by
    have mA : MeasurableSet {x : ℝ | A < |x|} := measurableSet_lt measurable_const (by fun_prop)
    rw [← lintegral_add_compl _ mA]
    refine ENNReal.add_lt_top.2 ⟨T.trans_lt ENNReal.ofReal_lt_top, lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (A ^ 4)) mA.compl fun x hx => ENNReal.ofReal_le_ofReal ?_) ?_⟩
    · rw [← Even.pow_abs (by decide : Even 4)]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 hx) 4
    · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine (sample_dist_mean r Ω Pr ξ hξ hi T h4 hA hδ G hG h0 π hπ hπG hπ1 hπ2 l).trans ?_
  have l0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have tl : (2 * A) ^ 4 * G.card / √l ≤ e := by
    have h1 : (2 * A) ^ 4 * G.card / e ≤ √l := Real.le_sqrt_of_sq_le (hl.trans (by exact_mod_cast hll))
    rw [div_le_iff₀ e0] at h1
    rw [div_le_iff₀ (Real.sqrt_pos.2 l0)]; linarith
  have E1 := ENNReal.ofReal_le_ofReal tδ
  have E2 := ENNReal.ofReal_le_ofReal tl
  calc _ ≤ 81 * ((ENNReal.ofReal e + ENNReal.ofReal e) + ENNReal.ofReal e + (ENNReal.ofReal e + ENNReal.ofReal e)) := by gcongr
    _ = ENNReal.ofReal η := by
        have : (81 : ℝ≥0∞) = ENNReal.ofReal 81 := by norm_num
        rw [this, ← ENNReal.ofReal_add e0.le e0.le, ← ENNReal.ofReal_add (by positivity) e0.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; rw [he]; ring

/-- a gap of the quantiles on a rank interval of length `η` is at most `η^{-1/4} W₄` -/
theorem quantile_gap (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hW : wassersteinEDist 4 μ ν ≠ ⊤) {u η d : ℝ} (hη : 0 < η) (h1 : 0 ≤ u) (h2 : u + η ≤ 1)
    (H : ∀ t ∈ Ioo u (u + η), d ≤ |μ.quantile t - ν.quantile t|) : d ≤ η ^ (-(1 / 4) : ℝ) * (wassersteinEDist 4 μ ν).toReal := by
  set W := (wassersteinEDist 4 μ ν).toReal with hWd
  have W0 : 0 ≤ W := ENNReal.toReal_nonneg
  rcases le_or_gt d 0 with hd | hd
  · exact hd.trans (by positivity)
  have e : wassersteinEDist 4 μ ν ^ 4 = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((μ.quantile t - ν.quantile t) ^ 4) := by
    rw [wassersteinEDist_eq_eLpNorm_quantile_sub (by norm_num), eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun t => μ.quantile t - ν.quantile t) (by norm_num) (by norm_num)
      ((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν)).aestronglyMeasurable]
    have : (4 : ℝ≥0∞).toReal = (4 : ℕ) := by norm_num
    rw [this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, Even.pow_abs (by decide)]
  have low : ENNReal.ofReal (d ^ 4 * η) ≤ wassersteinEDist 4 μ ν ^ 4 := by
    rw [e]
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo h1 h2))
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' (f := fun _ => ENNReal.ofReal (d ^ 4)) measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal ?_)
    · rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_mul (by positivity)]
    · rw [← Even.pow_abs (by decide : Even 4) (μ.quantile t - ν.quantile t)]; exact pow_le_pow_left₀ hd.le (H t ht) 4
  rw [← ENNReal.ofReal_toReal hW, ← hWd, ← ENNReal.ofReal_pow W0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at low
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have r : (η ^ (-(1 / 4) : ℝ)) ^ 4 = η⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num [Real.rpow_neg_one]
  rw [mul_pow, r, ← div_eq_inv_mul, le_div_iff₀ hη]
  exact low

theorem quantile_bracket (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hW : wassersteinEDist 4 μ ν ≠ ⊤) {s η : ℝ} (hη : 0 < η) (h1 : 0 < s - η) (h2 : s + η < 1) :
    ν.quantile (s - η) - η ^ (-(1 / 4) : ℝ) * (wassersteinEDist 4 μ ν).toReal ≤ μ.quantile s ∧
      μ.quantile s ≤ ν.quantile (s + η) + η ^ (-(1 / 4) : ℝ) * (wassersteinEDist 4 μ ν).toReal := by
  have m1 := Measure.monotoneOn_quantile μ
  have m2 := Measure.monotoneOn_quantile ν
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  constructor
  · have g := quantile_gap μ ν hW (u := s - η) (d := ν.quantile (s - η) - μ.quantile s) hη h1.le (by linarith) fun t ht => by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have a1 := m2 ⟨h1, by linarith⟩ ht' ht.1.le
      have a2 := m1 ht' hs (by linarith [ht.2])
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    linarith
  · have g := quantile_gap μ ν hW (u := s) (d := μ.quantile s - ν.quantile (s + η)) hη hs.1.le h2.le fun t ht => by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩
      have a1 := m2 ht' ⟨by linarith [hs.1], h2⟩ ht.2.le
      have a2 := m1 hs ht' ht.1.le
      refine le_trans ?_ (le_abs_self _)
      linarith
    linarith

end SGF.IterationText
