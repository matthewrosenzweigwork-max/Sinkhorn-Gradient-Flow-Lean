module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Flow.Continuity
public import SinkhornGradientFlow.Flow.OneSidedExistence
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Characteristic curves in `L²`

The construction of the solution in the proof of Theorem 2.1 of the manuscript (lines 3017–3073): linear growth
(lineargrowth), the one-sided bound (onesided), existence, uniqueness and stability. The coefficient may depend
continuously on time, as is needed for Theorem 2.2. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℝ} {p : PTwo V}

/-- `L²` contraction of the conditional mean -/
theorem norm_condMeanLp_le (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) :
    ‖condMeanLp ε ν X‖ ≤ √(∫ y, ‖y‖ ^ 2 ∂ν.meas) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε (lawOf X) ν
  have hX := measurePreserving_lawOf X
  have hY : MeasurePreserving (fun y : V => y) ν.meas ν.meas := .id _
  have h1 := eLpNorm_rowMean_le (W := fun y : V => y) (h.measurable_label hX.measurable hY.measurable)
    (h.isCoupling_label hX hY) measurable_id
  have h2 : eLpNorm (condMeanLp ε ν X) 2 P ≤ eLpNorm (fun y : V => y) 2 ν.meas := by
    refine (eLpNorm_congr_ae ((coeFn_condMeanLp ε ν X).trans ?_)).trans_le h1
    filter_upwards [h.rowMean_label hX hY] with w hw using hw.symm
  have hid : MemLp (fun y : V => y) 2 ν.meas := ν.memLp_id
  have hl : lawOf (hid.toLp _) = ν :=
    PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr hid.coeFn_toLp).trans Measure.map_id))
  rw [← hl, ← norm_sq_eq_integral_lawOf, Real.sqrt_sq (norm_nonneg _), Lp.norm_def, Lp.norm_toLp, hl]
  exact ENNReal.toReal_mono hid.eLpNorm_ne_top h2

/-- (lineargrowth) -/
theorem norm_drift_le (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) : ‖drift ε p X‖ ≤ ‖X‖ + √(∫ y, ‖y‖ ^ 2 ∂p.meas) := by
  have h := norm_condMeanLp_le ε (lawOf X) X
  rw [← norm_sq_eq_integral_lawOf, Real.sqrt_sq (norm_nonneg _)] at h
  rw [drift]
  linarith [norm_sub_le (condMeanLp ε p X) (condMeanLp ε (lawOf X) X), norm_condMeanLp_le ε p X]

/-- (onesided) -/
theorem inner_sub_drift_sub_le (ε : Coeff) (hm : 0 < m) (hp : IsStronglyLogConcave m p) (X Z : Lp V 2 P) :
    ⟪X - Z, drift ε p X - drift ε p Z⟫ ≤ (m * ε.1)⁻¹ * ‖X - Z‖ ^ 2 := by
  have h1 := inner_sub_selfMean_sub_nonneg ε X Z
  have h2 := (real_inner_le_norm (X - Z) (condMeanLp ε p X - condMeanLp ε p Z)).trans
    (mul_le_mul_of_nonneg_left (norm_condMeanLp_sub_le (ε := ε) hm hp X Z) (norm_nonneg _))
  have e : ⟪X - Z, drift ε p X - drift ε p Z⟫ = ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫ -
      ⟪X - Z, condMeanLp ε (lawOf X) X - condMeanLp ε (lawOf Z) Z⟫ := by
    rw [← inner_sub_right, drift, drift]; congr 1; abel
  rw [e]
  nlinarith

/-- joint continuity in the coefficient and the position -/
theorem continuous_uncurry_drift {T : Type*} [TopologicalSpace T] {ε : T → Coeff} (hε : Continuous ε) (p : PTwo V) :
    Continuous (Function.uncurry fun t (X : Lp V 2 P) => drift (ε t) p X) := by
  have hid : MemLp (fun y : V => y) 2 p.meas := p.memLp_id
  have hl : lawOf (hid.toLp _) = p :=
    PTwo.ext_meas ((lawOf_meas _).trans ((Measure.map_congr hid.coeFn_toLp).trans Measure.map_id))
  refine continuous_iff_continuousAt.2 fun ⟨t, X⟩ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hd : Tendsto (fun Z : T × Lp V 2 P => ‖X - Z.2‖) (𝓝 (t, X)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := X)).sub (continuous_snd.tendsto (t, X))).norm
  have he : Tendsto (fun Z : T × Lp V 2 P => ε Z.1) (𝓝 (t, X)) (𝓝 (ε t)) := (hε.comp continuous_fst).tendsto (t, X)
  have h1 := tendsto_eLpNorm_condMean_sub (l₁ := fun _ => P) (l₂ := fun _ => p.meas) he (X := fun _ => X)
    (X' := fun Z => Z.2) (Y := fun _ => hid.toLp _) (Y' := fun _ => hid.toLp _) (fun _ => rfl) (fun _ => hl) hd (by simp)
  have h2 := tendsto_eLpNorm_condMean_sub (l₁ := fun _ => P) (l₂ := fun _ => P) he (X := fun _ => X)
    (X' := fun Z => Z.2) (Y := fun _ => X) (Y' := fun Z => Z.2) (fun _ => rfl) (fun _ => rfl) hd hd
  have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2)
  simp only [ENNReal.toReal_zero, add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun Z => ?_) h3
  have n (ν ν' : PTwo V) : ‖condMeanLp (ε t) ν X - condMeanLp (ε Z.1) ν' Z.2‖ =
      (eLpNorm (fun w => condMean (ε t) (lawOf X) ν (X w) - condMean (ε Z.1) (lawOf Z.2) ν' (Z.2 w)) 2 P).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (condMeanLp (ε t) ν X) (condMeanLp (ε Z.1) ν' Z.2), coeFn_condMeanLp (ε t) ν X,
      coeFn_condMeanLp (ε Z.1) ν' Z.2] with w w1 w2 w3
    rw [w1, Pi.sub_apply, w2, w3]
  simp only [Function.comp_apply, hl]
  rw [← n, ← n, norm_sub_rev, Function.uncurry_apply_pair, Function.uncurry, drift, drift]
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  congr 1; abel

theorem continuousOn_comp_curve {H E : Type*} [TopologicalSpace H] [TopologicalSpace E] {F : ℝ → H → E}
    (hF : Continuous (Function.uncurry F)) {X : ℝ → H} {S : Set ℝ} (hX : ContinuousOn X S) :
    ContinuousOn (fun s => F s (X s)) S :=
  hF.comp_continuousOn (continuousOn_id.prodMk hX)

namespace IsCharacteristicCurve
variable {ε : ℝ → Coeff} {X Y : ℝ → Lp V 2 P}

/-- a characteristic curve is continuous -/
theorem continuousOn (h : IsCharacteristicCurve ε p X) : ContinuousOn X (Ici 0) := by
  obtain ⟨W, -, hW⟩ := h
  intro t ht
  have ht' : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have hi := (hW _ ht').1
  have hc : ContinuousOn (fun s => X 0 + ∫ u in (0 : ℝ)..s, W u) (Icc 0 (t + 1)) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := W) (a := 0) (b := t + 1)
      (by rw [uIcc_of_le ht']; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht').1 hi)
    rw [uIcc_of_le ht'] at this
    exact continuousOn_const.add this
  have h1 : ContinuousWithinAt X (Icc 0 (t + 1)) t :=
    ((hc t ⟨ht, by linarith⟩).congr (fun s hs => (hW s hs.1).2) (hW t ht).2)
  refine h1.mono_of_mem_nhdsWithin ?_
  filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t))] with s hs
  exact ⟨hs.1, (mem_Iio.1 hs.2).le⟩

/-- the integral equation, with the velocity as an element of `L²` -/
theorem eq_add_integral (h : IsCharacteristicCurve ε p X) {t : ℝ} (ht : 0 ≤ t) :
    X t = X 0 + ∫ s in (0 : ℝ)..t, drift (ε s) p (X s) := by
  obtain ⟨W, h1, hW⟩ := h
  rw [(hW t ht).2]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  exact Lp.ext ((h1 s hs.1).trans (coeFn_drift _ _ _).symm)

theorem of_eq_add_integral (hε : Continuous ε) (hX : ContinuousOn X (Ici 0))
    (h : ∀ t ≥ 0, X t = X 0 + ∫ s in (0 : ℝ)..t, drift (ε s) p (X s)) : IsCharacteristicCurve ε p X := by
  refine ⟨fun s => drift (ε s) p (X s), fun t _ => coeFn_drift _ _ _, fun t ht => ⟨?_, h t ht⟩⟩
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht]
  exact continuousOn_comp_curve (F := fun t X => drift (ε t) p X) (continuous_uncurry_drift hε p)
    (hX.mono Icc_subset_Ici_self)

theorem continuousOn_drift (hε : Continuous ε) (h : IsCharacteristicCurve ε p X) :
    ContinuousOn (fun s => drift (ε s) p (X s)) (Ici 0) :=
  continuousOn_comp_curve (F := fun t X => drift (ε t) p X) (continuous_uncurry_drift hε p) h.continuousOn

/-- on the half-line the curve agrees with a primitive of a continuous curve defined at all times -/
theorem eqOn_primitive (h : IsCharacteristicCurve ε p X) :
    EqOn X (fun t => X 0 + ∫ s in (0 : ℝ)..t, drift (ε (max s 0)) p (X (max s 0))) (Ici 0) := by
  intro t ht
  rw [h.eq_add_integral ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [max_eq_left hs.1]

theorem continuous_drift_max (hε : Continuous ε) (h : IsCharacteristicCurve ε p X) :
    Continuous fun s => drift (ε (max s 0)) p (X (max s 0)) :=
  (h.continuousOn_drift hε).comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0

theorem hasDerivWithinAt (hε : Continuous ε) (h : IsCharacteristicCurve ε p X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt X (drift (ε t) p (X t)) (Ici 0) t := by
  have h1 := ((h.continuous_drift_max hε).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (X 0)
  simp only [max_eq_left ht] at h1
  exact h1.hasDerivWithinAt.congr h.eqOn_primitive (h.eqOn_primitive ht)

theorem contDiffOn (hε : Continuous ε) (h : IsCharacteristicCurve ε p X) : ContDiffOn ℝ 1 X (Ici 0) := by
  have h1 : ContDiff ℝ 1 fun t => X 0 + ∫ s in (0 : ℝ)..t, drift (ε (max s 0)) p (X (max s 0)) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => ?_, ?_⟩
    · exact (((h.continuous_drift_max hε).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (X 0)).differentiableAt
    · have : deriv (fun t => X 0 + ∫ s in (0 : ℝ)..t, drift (ε (max s 0)) p (X (max s 0))) =
          fun s => drift (ε (max s 0)) p (X (max s 0)) := funext fun t =>
        (((h.continuous_drift_max hε).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (X 0)).deriv
      rw [this]
      exact h.continuous_drift_max hε
  exact h1.contDiffOn.congr h.eqOn_primitive

/-- one-sided bound uniform on a bounded interval of times -/
theorem exists_oneSided_bound (hε : Continuous ε) (hm : 0 < m) (hp : IsStronglyLogConcave m p) (T : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ X Z : Lp V 2 P,
      ⟪X - Z, drift (ε t) p X - drift (ε t) p Z⟫ ≤ K * ‖X - Z‖ ^ 2 := by
  have hc : Continuous fun t => (m * (ε t).1)⁻¹ :=
    (continuous_const.mul (continuous_subtypeVal.comp hε)).inv₀ fun t => (mul_pos hm (ε t).2).ne'
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t ht X Z => (inner_sub_drift_sub_le (ε t) hm hp X Z).trans ?_⟩
  have : (m * (ε t).1)⁻¹ ≤ max K 0 := (hK (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  gcongr

/-- (stability), for a coefficient depending on time -/
theorem norm_sub_le_of_bound (hε : Continuous ε) {T K : ℝ}
    (hK : ∀ t ∈ Icc 0 T, ∀ X Z : Lp V 2 P, ⟪X - Z, drift (ε t) p X - drift (ε t) p Z⟫ ≤ K * ‖X - Z‖ ^ 2)
    (hX : IsCharacteristicCurve ε p X) (hY : IsCharacteristicCurve ε p Y) :
    ∀ t ∈ Icc 0 T, ‖X t - Y t‖ ≤ Real.exp (K * t) * ‖X 0 - Y 0‖ :=
  norm_sub_le_exp_mul_of_oneSided (F := fun t X => drift (ε t) p X) (continuous_uncurry_drift hε p) hK
    hX.continuousOn hY.continuousOn (fun _ ht => hX.eq_add_integral ht.1) fun _ ht => hY.eq_add_integral ht.1

/-- uniqueness on a given space of labels -/
theorem eqOn (hε : Continuous ε) (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hX : IsCharacteristicCurve ε p X)
    (hY : IsCharacteristicCurve ε p Y) (h0 : X 0 = Y 0) : EqOn X Y (Ici 0) := by
  intro t ht
  obtain ⟨K, -, hK⟩ := exists_oneSided_bound (P := P) hε hm hp t
  have := norm_sub_le_of_bound hε hK hX hY t ⟨ht, le_rfl⟩
  rw [h0, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- (stability) for a constant coefficient -/
theorem norm_sub_le {ε : Coeff} (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hX : IsCharacteristicCurve (fun _ => ε) p X) (hY : IsCharacteristicCurve (fun _ => ε) p Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖X t - Y t‖ ≤ Real.exp (t / (m * ε.1)) * ‖X 0 - Y 0‖ := by
  have := norm_sub_le_of_bound (T := t) continuous_const (fun _ _ => inner_sub_drift_sub_le ε hm hp) hX hY t ⟨ht, le_rfl⟩
  rwa [mul_comm _ t, ← div_eq_mul_inv] at this

end IsCharacteristicCurve

/-- **existence** of characteristic curves on any space of labels -/
theorem exists_isCharacteristicCurve {ε : ℝ → Coeff} (hε : Continuous ε) (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (X₀ : Lp V 2 P) : ∃ X : ℝ → Lp V 2 P, X 0 = X₀ ∧ IsCharacteristicCurve ε p X := by
  obtain ⟨X, h1, h2, h3⟩ := exists_solution_of_oneSided (F := fun t X => drift (ε t) p X)
    (Real.sqrt_nonneg (∫ y, ‖y‖ ^ 2 ∂p.meas)) (continuous_uncurry_drift hε p) (fun t X _ => norm_drift_le (ε t) p X)
    (IsCharacteristicCurve.exists_oneSided_bound hε hm hp) X₀
  exact ⟨X, h2, .of_eq_add_integral hε h1.continuousOn fun t ht => by rw [h2]; exact h3 t ht⟩

end SGF
