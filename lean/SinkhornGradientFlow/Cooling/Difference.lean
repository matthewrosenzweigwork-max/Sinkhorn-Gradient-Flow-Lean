module
public import SinkhornGradientFlow.Cooling.Moment
public import SinkhornGradientFlow.Cooling.CrossMonotone

/-! # The differential inequality for two characteristic curves (l. 10527–10559) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem pow_four_le_exp {b x : ℝ} (hb : 0 < b) : x ^ 4 ≤ 2 / b ^ 2 * Real.exp (b * x ^ 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := b * x ^ 2) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hb.le (sq_nonneg x)]

/-- the fourth moment of the difference -/
theorem fourth_moment_sub {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X Z : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve e p X) (hZ : IsCharacteristicCurve e p Z) (h0 : X 0 = Z 0) :
    ∃ C₄ : ℝ, ∀ t ≥ 0, MemLp (X t - Z t : Lp V 2 P) 4 P ∧ ∫ w, ‖(X t - Z t : Lp V 2 P) w‖ ^ 4 ∂P ≤ C₄ := by
  obtain ⟨b, hb, hb1, hb2⟩ := exists_moment_const (e 0) hp
  refine ⟨8 * (2 / b ^ 2) * (2 * (1 + 1 / 2 * (∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas + (1 - 8 * b * (e 0).1) ^ (-(Module.finrank ℝ V : ℝ) / 2)))), fun t ht => ?_⟩
  obtain ⟨i1, j1⟩ := (cooling_moment hp e he hX).2.1 b hb hb1 hb2 t ht
  obtain ⟨i2, j2⟩ := (cooling_moment hp e he hZ).2.1 b hb hb1 hb2 t ht
  set U := X t - Real.exp (-t) • X 0 with hU
  set W := Z t - Real.exp (-t) • Z 0 with hW
  have hUW : X t - Z t = U - W := by rw [hU, hW, h0]; abel
  rw [hUW]
  have hle : ∀ᵐ w ∂P, ‖(U - W : Lp V 2 P) w‖ ^ 4 ≤ 8 * (2 / b ^ 2) * (Real.exp (b * ‖U w‖ ^ 2) + Real.exp (b * ‖W w‖ ^ 2)) := by
    filter_upwards [Lp.coeFn_sub U W] with w hw
    rw [hw, Pi.sub_apply]
    have h1 : ‖U w - W w‖ ^ 4 ≤ (‖U w‖ + ‖W w‖) ^ 4 := by gcongr; exact norm_sub_le _ _
    have h2 : (‖U w‖ + ‖W w‖) ^ 4 ≤ 8 * (‖U w‖ ^ 4 + ‖W w‖ ^ 4) := by
      nlinarith [sq_nonneg (‖U w‖ - ‖W w‖), sq_nonneg (‖U w‖ ^ 2 - ‖W w‖ ^ 2), sq_nonneg (‖U w‖ + ‖W w‖),
        mul_nonneg (sq_nonneg (‖U w‖ - ‖W w‖)) (sq_nonneg (‖U w‖ + ‖W w‖)),
        mul_nonneg (sq_nonneg (‖U w‖ - ‖W w‖)) (sq_nonneg (‖U w‖ - ‖W w‖)), norm_nonneg (U w), norm_nonneg (W w)]
    linarith [pow_four_le_exp (x := ‖U w‖) hb, pow_four_le_exp (x := ‖W w‖) hb]
  have hint := (i1.add i2).const_mul (8 * (2 / b ^ 2))
  have hi : Integrable (fun w => ‖(U - W : Lp V 2 P) w‖ ^ 4) P :=
    hint.mono' (((Lp.stronglyMeasurable (U - W)).measurable.norm.pow_const 4).aestronglyMeasurable)
      (hle.mono fun w hw => by rw [Real.norm_of_nonneg (by positivity)]; exact hw)
  refine ⟨?_, ?_⟩
  · refine (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) (by norm_num) (by norm_num)).1 ?_
    refine hi.congr (ae_of_all _ fun w => ?_)
    simp only
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · refine (integral_mono_ae hi hint hle).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (integral_add i1 i2).trans_le ?_
    linarith

/-- the difference of two characteristic curves is Lipschitz -/
theorem exists_lipschitz_sub {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X Z : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve e p X) (hZ : IsCharacteristicCurve e p Z) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => ‖X t - Z t‖ ^ 2) (Ici 0) := by
  obtain ⟨M, hM⟩ := (cooling_moment hp e he hX).2.2
  obtain ⟨M', hM'⟩ := (cooling_moment hp e he hZ).2.2
  set s := √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 le_rfl)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hL {Y : ℝ → Lp V 2 P} (hY : IsCharacteristicCurve e p Y) {A : ℝ} (hA : ∀ t ≥ 0, ‖Y t‖ ≤ A) :
      ∀ a ≥ 0, ∀ b ≥ 0, ‖Y a - Y b‖ ≤ (A + s) * |a - b| := by
    intro a ha b hb
    have hc := hY.continuousOn
    have e1 : ∀ t ≥ 0, IntervalIntegrable (fun r => drift (e r) p (Y r)) volume 0 t ∧ Y t = Y 0 + ∫ r in (0 : ℝ)..t, drift (e r) p (Y r) := by
      obtain ⟨W, hW, h⟩ := hY
      intro t ht
      refine ⟨intervalIntegrable_drift he p hc le_rfl ht, (h t ht).2.trans ?_⟩
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht] at hr
      exact Lp.ext ((hW r hr.1).trans (coeFn_drift _ _ _).symm)
    have : Y a - Y b = ∫ r in b..a, drift (e r) p (Y r) := by
      rw [(e1 a ha).2, (e1 b hb).2, ← intervalIntegral.integral_add_adjacent_intervals (e1 b hb).1 ((e1 b hb).1.symm.trans (e1 a ha).1)]
      abel
    rw [this]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hr0 : 0 ≤ r := (le_min hb ha).trans (uIoc_subset_uIcc hr).1
    linarith [norm_drift_le (e r) p (Y r), hA r hr0]
  set B := (M + M') * ((M + s) + (M' + s)) * 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B.toNNReal, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  rw [Real.coe_toNNReal _ hB0, Real.dist_eq, Real.dist_eq]
  have h1 := hL hX hM a ha b hb
  have h2 := hL hZ hM' a ha b hb
  have h3 : |‖X a - Z a‖ - ‖X b - Z b‖| ≤ ((M + s) + (M' + s)) * |a - b| := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have : X a - Z a - (X b - Z b) = (X a - X b) - (Z a - Z b) := by abel
    rw [this]
    linarith [norm_sub_le (X a - X b) (Z a - Z b)]
  have h4 (t : ℝ) (ht : 0 ≤ t) : ‖X t - Z t‖ ≤ M + M' := (norm_sub_le _ _).trans (add_le_add (hM t ht) (hM' t ht))
  have h5 : ‖X a - Z a‖ ^ 2 - ‖X b - Z b‖ ^ 2 = (‖X a - Z a‖ + ‖X b - Z b‖) * (‖X a - Z a‖ - ‖X b - Z b‖) := by ring
  rw [h5, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X a - Z a‖ + ‖X b - Z b‖)]
  calc _ ≤ (2 * (M + M')) * (((M + s) + (M' + s)) * |a - b|) := by
        gcongr
        linarith [h4 a ha, h4 b hb]
    _ = B * |a - b| := by rw [hB]; ring

theorem integral_comp_preserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

/-- truncation of the fourth moments under a coupling with the target -/
theorem integral_weight_le {p : PTwo V} {b : ℝ} (hb : 0 < b) (hb2 : Integrable (fun y => Real.exp (4 * b * ‖y‖ ^ 2)) p.meas) (H : Lp V 2 P)
    (hH : MemLp H 4 P) {π : Measure (Ω × V)} (hπ : IsCoupling π P p.meas) (hF : Integrable (fun z => ‖H z.1‖ ^ 2 * ‖z.2‖ ^ 2) π) {R : ℝ} (hR : 0 ≤ R) :
    ∫ z, ‖H z.1‖ ^ 2 * ‖z.2‖ ^ 2 ∂π ≤ R ^ 2 * ‖H‖ ^ 2 +
      Real.exp (-(b / 2) * R ^ 2) * ((∫ w, ‖H w‖ ^ 4 ∂P) + 2 / b ^ 2 * ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas) := by
  set l := Real.exp (-(b / 2) * R ^ 2) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have h4 : Integrable (fun w => ‖H w‖ ^ 4) P := by simpa using hH.integrable_norm_pow (p := 4) (by norm_num)
  have h2 : Integrable (fun w => ‖H w‖ ^ 2) P := (Lp.memLp H).integrable_norm_pow' 
  have m2 := hπ.integrable_comp_fst h2
  have m4 := hπ.integrable_comp_fst h4
  have me := hπ.integrable_comp_snd hb2
  have hpt (z : Ω × V) : ‖H z.1‖ ^ 2 * ‖z.2‖ ^ 2 ≤ R ^ 2 * ‖H z.1‖ ^ 2 + (l * ‖H z.1‖ ^ 4 + l * (2 / b ^ 2) * Real.exp (4 * b * ‖z.2‖ ^ 2)) := by
    have p1 : 0 ≤ l * ‖H z.1‖ ^ 4 := by positivity
    have p2 : 0 ≤ l * (2 / b ^ 2) * Real.exp (4 * b * ‖z.2‖ ^ 2) := by positivity
    rcases le_or_gt ‖z.2‖ R with h | h
    · have : ‖z.2‖ ^ 2 ≤ R ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖H z.1‖)]
    · have hR2 : R ^ 2 ≤ ‖z.2‖ ^ 2 := by gcongr
      have q1 : ‖z.2‖ ^ 4 ≤ l ^ 2 * (2 / b ^ 2 * Real.exp (4 * b * ‖z.2‖ ^ 2)) := by
        refine (pow_four_le_exp (x := ‖z.2‖) hb).trans ?_
        have : Real.exp (b * ‖z.2‖ ^ 2) ≤ l ^ 2 * Real.exp (4 * b * ‖z.2‖ ^ 2) := by
          rw [hl, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left hR2 hb.le]
        have h3 : 0 ≤ 2 / b ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h3]
      have q2 : 0 ≤ R ^ 2 * ‖H z.1‖ ^ 2 := by positivity
      -- weighted arithmetic-geometric inequality
      set a := ‖H z.1‖ ^ 2
      set y := ‖z.2‖ ^ 2
      set E := 2 / b ^ 2 * Real.exp (4 * b * y)
      have q3 : y ^ 2 ≤ l ^ 2 * E := by have : y ^ 2 = ‖z.2‖ ^ 4 := by simp only [y]; ring
                                        rw [this]; exact q1
      have q4 : a * y ≤ l * a ^ 2 + l * E := by
        have h5 : l * (a * y) ≤ l * (l * a ^ 2 + l * E) := by nlinarith [sq_nonneg (l * a - y), sq_nonneg (l * a), sq_nonneg y]
        exact le_of_mul_le_mul_left h5 hl0
      have q5 : ‖H z.1‖ ^ 4 = a ^ 2 := by simp only [a]; ring
      rw [q5, mul_assoc l]
      linarith
  refine (integral_mono hF ((m2.const_mul _).add ((m4.const_mul _).add (me.const_mul _))) hpt).trans_eq ?_
  refine (integral_add (m2.const_mul (R ^ 2)) ((m4.const_mul l).add (me.const_mul (l * (2 / b ^ 2))))).trans ?_
  rw [integral_const_mul]
  have e1 : ∫ z, ‖H z.1‖ ^ 2 ∂π = ‖H‖ ^ 2 := by rw [norm_sq_eq_integral]; exact integral_comp_preserving hπ.measurePreserving_fst h2.aestronglyMeasurable
  have e2 : ∫ z, ‖H z.1‖ ^ 4 ∂π = ∫ w, ‖H w‖ ^ 4 ∂P := integral_comp_preserving hπ.measurePreserving_fst h4.aestronglyMeasurable
  have e3 : ∫ z, Real.exp (4 * b * ‖z.2‖ ^ 2) ∂π = ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas :=
    integral_comp_preserving hπ.measurePreserving_snd (g := fun y => Real.exp (4 * b * ‖y‖ ^ 2)) hb2.aestronglyMeasurable
  rw [e1]
  congr 1
  refine (integral_add (m4.const_mul l) (me.const_mul (l * (2 / b ^ 2)))).trans ?_
  rw [integral_const_mul, integral_const_mul, e2, e3]; ring

/-- **l. 10527–10559**: two characteristic curves with the same initial variable: the fourth moment of the difference and the inequality with a logarithmic loss -/
theorem difference_inequality {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {X Z : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve e p X) (hZ : IsCharacteristicCurve e p Z) (h0 : X 0 = Z 0) {T : ℝ} (hT : 0 ≤ T) :
    let u : ℝ → ℝ := fun t => ‖X t - Z t‖ ^ 2
    (∃ C₄ : ℝ, ∀ t ∈ Icc 0 T, MemLp (X t - Z t : Lp V 2 P) 4 P ∧ ∫ w, ‖(X t - Z t : Lp V 2 P) w‖ ^ 4 ∂P ≤ C₄) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K u (Icc 0 T)) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ u t ∧ ∀ R : ℝ, 0 ≤ R → deriv u t / 2 ≤ C * (R ^ 2 * u t + Real.exp (-c * R ^ 2)) := by
  intro u
  obtain ⟨C₄, hC₄⟩ := fourth_moment_sub hp e he hX hZ h0
  obtain ⟨K, hK⟩ := exists_lipschitz_sub hp e he hX hZ
  refine ⟨⟨C₄, fun t ht => hC₄ t ht.1⟩, ⟨K, hK.mono Icc_subset_Ici_self⟩, ?_⟩
  obtain ⟨b, hb, -, hb2⟩ := exists_moment_const (e 0) hp
  set G := C₄ + 2 / b ^ 2 * ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas with hG
  have heT := (e T).2
  refine ⟨b / 2, max 1 G / (e T).1, by positivity, ?_⟩
  have hae : ∀ᵐ t : ℝ, ContinuousAt (cut e) t := by
    rw [ae_iff]; exact (countable_jumps he).measure_zero _
  have h0' : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae h0', ae_restrict_mem measurableSet_Icc] with t hc ht0 ht
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have d := ((hasDerivAt_curve he hX htp hc).sub (hasDerivAt_curve he hZ htp hc)).norm_sq
  have hd : HasDerivAt u (2 * ⟪X t - Z t, drift (e t) p (X t) - drift (e t) p (Z t)⟫) t := d
  refine ⟨hd.differentiableAt, fun R hR => ?_⟩
  rw [hd.deriv]
  obtain ⟨m4, j4⟩ := hC₄ t ht.1
  obtain ⟨f, g, h⟩ := exists_isDualPair (e t) (lawOf (X t)) p
  obtain ⟨f', g', h'⟩ := exists_isDualPair (e t) (lawOf (Z t)) p
  obtain ⟨-, hD0, hF1, hF2, hD⟩ := cross_monotone_bound (e t) hp (X t) (Z t) m4 h h'
  have b1 := integral_weight_le hb hb2 (X t - Z t) m4 (h.isCoupling_label (measurePreserving_lawOf (X t)) (MeasurePreserving.id p.meas)) hF1 hR
  have b2 := integral_weight_le hb hb2 (X t - Z t) m4 (h'.isCoupling_label (measurePreserving_lawOf (Z t)) (MeasurePreserving.id p.meas)) hF2 hR
  set D := ⟪X t - Z t, condMeanLp (e t) p (X t) - condMeanLp (e t) p (Z t)⟫
  have hself := inner_sub_selfMean_sub_nonneg (e t) (X t) (Z t)
  have e1 : ⟪X t - Z t, drift (e t) p (X t) - drift (e t) p (Z t)⟫ = D -
      ⟪X t - Z t, condMeanLp (e t) (lawOf (X t)) (X t) - condMeanLp (e t) (lawOf (Z t)) (Z t)⟫ := by
    simp only [D]
    rw [← inner_sub_right, drift, drift]; congr 1; abel
  set l := Real.exp (-(b / 2) * R ^ 2) with hl
  have hl0 : 0 < l := Real.exp_pos _
  set B := R ^ 2 * u t + l * G with hB
  have hu0 : 0 ≤ u t := by positivity
  have hGle : (∫ w, ‖(X t - Z t : Lp V 2 P) w‖ ^ 4 ∂P) + 2 / b ^ 2 * ∫ y, Real.exp (4 * b * ‖y‖ ^ 2) ∂p.meas ≤ G := by rw [hG]; linarith
  have hG0 : 0 ≤ G := le_trans (by positivity) hGle
  have hB0 : 0 ≤ B := by positivity
  have hle := mul_le_mul_of_nonneg_left hGle hl0.le
  have het := (e t).2
  have hee : (e T).1 ≤ (e t).1 := he (mem_Ici.2 ht.1) (mem_Ici.2 hT) ht.2
  have hD2 : D ≤ B / (e t).1 := by
    rcases hD0.eq_or_lt with hz | hz
    · rw [← hz]; positivity
    · have h1 : D ^ 2 ≤ D / (2 * (e t).1) * (2 * B) := by
        refine hD.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hu : u t = ‖X t - Z t‖ ^ 2 := rfl
        rw [hB, hu]
        linarith
      have h2 : D * D ≤ D * (B / (e t).1) := by
        calc D * D = D ^ 2 := (sq D).symm
          _ ≤ _ := h1
          _ = _ := by field_simp
      exact le_of_mul_le_mul_left h2 hz
  have h3 : B / (e t).1 ≤ B / (e T).1 := by gcongr
  have h4 : B ≤ max 1 G * (R ^ 2 * u t + l) := by
    have g1 := mul_le_mul_of_nonneg_right (le_max_left 1 G) (by positivity : 0 ≤ R ^ 2 * u t)
    have g2 := mul_le_mul_of_nonneg_right (le_max_right 1 G) hl0.le
    rw [hB]; linarith
  have h5 : B / (e T).1 ≤ max 1 G / (e T).1 * (R ^ 2 * u t + l) := by
    rw [div_mul_eq_mul_div]; gcongr
  rw [e1]
  linarith

end SGF.CoolStart
