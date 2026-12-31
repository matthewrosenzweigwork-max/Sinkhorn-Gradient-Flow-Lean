module
public import SinkhornGradientFlow.Cooling.CostMonotone
public import SinkhornGradientFlow.Cooling.Mesh
public import SinkhornGradientFlow.Cooling.Moment
public import SinkhornGradientFlow.Flow.Energy

/-! # Dissipation of the corrected energy (l. 2339–2349 and 10631–10658) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CoolText
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : PTwo V} {e : ℝ → Coeff} {X : ℝ → Lp V 2 P}

/-- the change of the divergence at a frozen coefficient -/
theorem sinkhornDiv_sub_eq (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (hX : IsCharacteristicCurve e p X) (c : Coeff) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sinkhornDiv c (lawOf (X t)) p - sinkhornDiv c (lawOf (X s)) p = ∫ r in s..t, -⟪drift c p (X r), drift (e r) p (X r)⟫ := by
  have hXc : ContinuousOn X (Icc s t) := hX.continuousOn.mono fun r hr => hs.trans hr.1
  have hcc : Continuous fun Z : Lp V 2 P => sinkhornDiv c (lawOf Z) p :=
    continuous_iff_continuousAt.2 fun Z => (hasFDerivAt_sinkhornDiv c p Z).continuousAt
  have hdc : ContinuousOn (fun r => drift c p (X r)) (Icc s t) := (continuous_drift c p).comp_continuousOn hXc
  have hi := intervalIntegrable_drift he p hX.continuousOn hs (hs.trans hst)
  refine (integral_eq_sub_of_curve he hX (f := fun r => sinkhornDiv c (lawOf (X r)) p) hs hst (hcc.comp_continuousOn hXc) (fun r _ hr => ?_) ?_).symm
  · have h1 := (hasFDerivAt_sinkhornDiv c p (X r)).comp_hasDerivAt r hr
    refine h1.congr_deriv ?_
    change -(innerSL ℝ (drift c p (X r)) (drift (e r) p (X r))) = _
    rw [innerSL_apply_apply]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst] at hi ⊢
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
    refine (Integrable.mono' (hi.norm.const_mul B) ((hdc.aestronglyMeasurable measurableSet_Icc).inner hi.aestronglyMeasurable) ?_).neg
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB r hr) (norm_nonneg _))

/-- **(sh:action)** on the space of labels -/
theorem corrected_sub_le (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (hX : IsCharacteristicCurve e p X) {C M : ℝ} (hM : ∀ t ≥ 0, ‖X t‖ ≤ M)
    (hmono : ∀ t ≥ 0, ∀ a b : Coeff, a.1 ≤ b.1 → b.1 ≤ (e 0).1 →
      sinkhornDiv a (lawOf (X t)) p + costIntegral C a.1 ≤ sinkhornDiv b (lawOf (X t)) p + costIntegral C b.1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => ‖drift (e r) p (X r)‖ ^ 2) volume a b ∧
      corrected C e p (fun t => lawOf (X t)) b - corrected C e p (fun t => lawOf (X t)) a ≤ -∫ r in a..b, ‖drift (e r) p (X r)‖ ^ 2 := by
  set S := M + √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hS
  have hbd (c : Coeff) {r : ℝ} (hr : 0 ≤ r) : ‖drift c p (X r)‖ ≤ S := by linarith [norm_drift_le c p (X r), hM r hr]
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hbd (e 0) le_rfl)
  have hsub : Icc a b ⊆ Ici 0 := fun r hr => ha.trans hr.1
  have hXm : AEStronglyMeasurable X (volume.restrict (Icc a b)) := (hX.continuousOn.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hdm {ζ : ℝ → Coeff} (hζ : Measurable ζ) : AEStronglyMeasurable (fun r => drift (ζ r) p (X r)) (volume.restrict (Icc a b)) :=
    (continuous_drift_pair p).comp_aestronglyMeasurable (g := fun z : Coeff × Lp V 2 P => drift z.1 p z.2)
      (f := fun s => (ζ s, X s)) (hζ.stronglyMeasurable.aestronglyMeasurable.prodMk hXm)
  have h := mesh_inequality (η := cut e) (measurable_cut he) (countable_jumps he) (E := corrected C e p fun t => lawOf (X t))
    (g := fun c r => -⟪drift c p (X r), drift (cut e r) p (X r)⟫) (B := S * S) hab (fun s t h1 h2 h3 => ?_) (fun r => ?_)
    (fun ζ hζ => ((hdm hζ).inner (hdm (measurable_cut he))).neg) (fun s hs r hr => ?_)
  · have e1 : ∫ r in a..b, -⟪drift (cut e r) p (X r), drift (cut e r) p (X r)⟫ = -∫ r in a..b, ‖drift (e r) p (X r)‖ ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hab] at hr
      simp only [cut_of_nonneg e (hsub hr), real_inner_self_eq_norm_sq]
    rw [e1] at h
    refine ⟨?_, h⟩
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 : IntegrableOn (fun r => ‖drift (cut e r) p (X r)‖ ^ 2) (Icc a b) := by
      refine Integrable.of_bound ((hdm (measurable_cut he)).norm.pow 2) (S ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact hbd _ (hsub hr)
    exact h1.congr_fun (fun r hr => by simp only [cut_of_nonneg e (hsub hr)]) measurableSet_Icc
  · have hs0 := ha.trans h1
    have ht0 := hs0.trans h2
    rw [cut_of_nonneg e hs0]
    have e1 : ∫ r in s..t, -⟪drift (e s) p (X r), drift (cut e r) p (X r)⟫ = ∫ r in s..t, -⟪drift (e s) p (X r), drift (e r) p (X r)⟫ := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le h2] at hr
      simp only [cut_of_nonneg e (hs0.trans hr.1)]
    rw [e1, ← sinkhornDiv_sub_eq he hX (e s) hs0 h2]
    have h4 := hmono t ht0 (e t) (e s) (he (mem_Ici.2 hs0) (mem_Ici.2 ht0) h2) (he (mem_Ici.2 le_rfl) (mem_Ici.2 hs0) hs0)
    simp only [corrected]
    linarith
  · exact ((((continuous_drift_pair p).comp (continuous_id.prodMk continuous_const))).inner continuous_const).neg
  · rw [abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbd _ (hsub hr)) (hbd _ (hsub hr)) (norm_nonneg _) hS0)

/-- **l. 2339–2349 and 10631–10658, (sh:action)**: dissipation of the corrected energy for a nonincreasing coefficient with jumps, for every initial law with a second moment; if the
coefficient tends to zero, then the distance to the target has a limit -/
theorem corrected_action {p : PTwo V} (hp : HasGaussianMoment p.meas) (e : ℝ → Coeff) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) {q : ℝ → PTwo V} (hq : IsFlow e p q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, let v2 : ℝ → ℝ := fun t => ∫ x, ‖velocity (e t) (q t) p x‖ ^ 2 ∂(q t).meas
      (∀ a b : ℝ, 0 ≤ a → a < b → IntervalIntegrable v2 volume a b ∧ corrected C e p q b + (∫ t in a..b, v2 t) ≤ corrected C e p q a) ∧
      IntegrableOn v2 (Ici 0) ∧ (∫ t in Ici (0 : ℝ), v2 t) ≤ corrected C e p q 0 ∧
      (Tendsto (fun t => (e t).1) atTop (𝓝 0) → ∃ l : ℝ, Tendsto (fun t => dist (q t) p ^ 2 / 2) atTop (𝓝 l) ∧ Tendsto (corrected C e p q) atTop (𝓝 l)) := by
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq
  obtain ⟨M₀, hM₀⟩ := (cooling_moment hp e he hX).2.2
  set M := max (M₀ ^ 2) (∫ y, ‖y‖ ^ 2 ∂p.meas) with hM
  have hm (t : ℝ) (ht : 0 ≤ t) : ∫ x, ‖x‖ ^ 2 ∂(lawOf (X t)).meas ≤ M := by
    rw [← norm_sq_eq_integral_lawOf]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hM₀ t ht) 2).trans (le_max_left _ _)
  have hmp : ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ M := le_max_right _ _
  obtain ⟨C₁, hC₁, h1⟩ := cost_monotone V M (e 0).1
  obtain ⟨C₂, hC₂, h2⟩ := corrected_comparison V M (e 0).1
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun C hC => ?_⟩
  intro v2
  have hCC := h1 C ((le_max_left _ _).trans hC)
  have hC2 := h2 C ((le_max_right _ _).trans hC)
  have hle0 (t : ℝ) (ht : 0 ≤ t) : (e t).1 ≤ (e 0).1 := he (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hv2 : EqOn (fun r => ‖drift (e r) p (X r)‖ ^ 2) v2 (Ici 0) := fun r hr => by simp only [v2, norm_drift_sq, hqX r hr]
  have hcor : EqOn (corrected C e p fun t => lawOf (X t)) (corrected C e p q) (Ici 0) := fun r hr => by simp only [corrected, hqX r hr]
  have hmono : ∀ t ≥ 0, ∀ a b : Coeff, a.1 ≤ b.1 → b.1 ≤ (e 0).1 →
      sinkhornDiv a (lawOf (X t)) p + costIntegral C a.1 ≤ sinkhornDiv b (lawOf (X t)) p + costIntegral C b.1 := by
    intro t ht a b hab hb
    rcases hab.eq_or_lt with h | h
    · rw [Subtype.ext h]
    · exact ((hCC.2.2 _ p (hm t ht) hmp).2 a b h hb).2.2.2.2
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable v2 volume a b ∧ corrected C e p q b + (∫ t in a..b, v2 t) ≤ corrected C e p q a := by
    intro a b ha hab
    have hsub : uIcc a b ⊆ Ici 0 := by rw [uIcc_of_le hab]; exact fun r hr => ha.trans hr.1
    obtain ⟨k1, k2⟩ := corrected_sub_le he hX hM₀ hmono ha hab
    refine ⟨k1.congr fun r hr => hv2 (hsub (uIoc_subset_uIcc hr)), ?_⟩
    rw [hcor (mem_Ici.2 ha), hcor (mem_Ici.2 (ha.trans hab)), intervalIntegral.integral_congr fun r hr => hv2 (hsub hr)] at k2
    linarith
  have hcmp (t : ℝ) (ht : 0 ≤ t) : dist (q t) p ^ 2 / 2 ≤ corrected C e p q t ∧ corrected C e p q t ≤ dist (q t) p ^ 2 / 2 + 2 * costIntegral C (e t).1 := by
    have := hC2 _ p (hm t ht) hmp (e t) (hle0 t ht)
    rw [← hqX t ht] at this
    exact this
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ corrected C e p q t := le_trans (by positivity) (hcmp t ht).1
  have hv0 (t : ℝ) : 0 ≤ v2 t := integral_nonneg fun x => sq_nonneg _
  have hint : IntegrableOn v2 (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (corrected C e p q 0) 0 (l := atTop) (b := fun t : ℝ => max t 0)
      (fun t => ?_) (tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id) (.of_forall fun t => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right t 0)).1 (key 0 _ le_rfl (le_max_right t 0)).1
    · simp only [Real.norm_of_nonneg (hv0 _)]
      linarith [(key 0 (max t 0) le_rfl (le_max_right t 0)).2, hpos _ (le_max_right t 0)]
  refine ⟨fun a b ha hab => key a b ha hab.le, (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hint, ?_, fun hlim => ?_⟩
  · rw [integral_Ici_eq_integral_Ioi]
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change ∫ r in (0 : ℝ)..t, v2 r ≤ _
    linarith [(key 0 t le_rfl ht).2, hpos t ht]
  · -- the corrected energy decreases to its limit
    set E' : ℝ → ℝ := fun t => corrected C e p q (max t 0) with hE'
    have hanti : Antitone E' := fun s t hst => by
      have h3 := (key (max s 0) (max t 0) (le_max_right _ _) (max_le_max_right 0 hst)).2
      have h4 := intervalIntegral.integral_nonneg (μ := volume) (max_le_max_right 0 hst : max s 0 ≤ max t 0) (fun r _ => hv0 r)
      simp only [hE']; linarith
    have hl := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨t, rfl⟩; exact hpos _ (le_max_right t 0)⟩
    have hl' : Tendsto (corrected C e p q) atTop (𝓝 (⨅ t, E' t)) := by
      refine hl.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [hE', max_eq_left ht]
    refine ⟨_, ?_, hl'⟩
    have hF : Tendsto (fun t => costIntegral C (e t).1) atTop (𝓝 0) :=
      hCC.2.1.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun t => (e t).2⟩)
    have hlow : Tendsto (fun t => corrected C e p q t - 2 * costIntegral C (e t).1) atTop (𝓝 (⨅ t, E' t)) := by
      simpa using hl'.sub (hF.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hl' ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using by linarith [(hcmp t ht).2]
    · filter_upwards [eventually_ge_atTop 0] with t ht using (hcmp t ht).1

end SGF.CoolText
