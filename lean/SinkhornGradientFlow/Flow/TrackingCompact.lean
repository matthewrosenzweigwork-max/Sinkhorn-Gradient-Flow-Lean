module
public import SinkhornGradientFlow.Flow.Tracking
public import SinkhornGradientFlow.Flow.StationaryDensity

/-! # Relative compactness for the iteration, and coercivity of the divergence

The part of the proof of the global statements of Theorem 2.2 of the manuscript (lines 3724–3795) on tails. Up to an
error that is small with the distance of the targets, every iterate is `a X₀ + Z` with `0 ≤ a ≤ 1` and `Z` in a fixed
convex set given by a Gaussian moment. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V} {ε : Coeff}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## A relatively compact set of laws -/

/-- laws of `a Y + Z` with `0 ≤ a ≤ 1`, `Y` of law `q₀` and a bound for a Gaussian moment of `Z` -/
@[expose] def dampedSet (q₀ : PTwo V) (b : ℝ) (M : ℝ≥0∞) : Set (PTwo V) :=
  {s | ∃ (π : Measure (V × V)) (_ : IsProbabilityMeasure π) (a : ℝ) (Y Z : Lp V 2 π),
    0 ≤ a ∧ a ≤ 1 ∧ lawOf Y = q₀ ∧ Z ∈ expBall π b M ∧ s = lawOf (a • Y + Z)}

theorem isCompact_closure_dampedSet (q₀ : PTwo V) {b : ℝ} (hb : 0 < b) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    IsCompact (closure (dampedSet q₀ b M)) := by
  refine (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top (0 : V)).2
    fun η hη => ?_
  obtain ⟨R₁, hR₁⟩ := (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top
    (0 : V) (S := {q₀})).1 (by rw [closure_singleton]; exact isCompact_singleton) (η / 8)
    (ENNReal.div_pos hη.ne' (by simp))
  have hR₁' := hR₁ _ rfl
  have hlim : Tendsto (fun R : ℝ≥0 => ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ≥0 => 32 / (b ^ 2 * (R : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ≥0 => (R : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
      exact (((tendsto_pow_atTop two_ne_zero).comp h0).const_mul_atTop (by positivity : 0 < b ^ 2)).const_div_atTop 32
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (.inr hM) (b := M)
    simpa using h2
  obtain ⟨R, hR, hR2, hR0⟩ := ((hlim.eventually (ge_mem_nhds (ENNReal.half_pos hη.ne'))).and
    ((eventually_ge_atTop (2 * R₁)).and (eventually_gt_atTop 0))).exists
  have hR0' : (0 : ℝ) < R := hR0
  have hR2' : (R₁ : ℝ) ≤ R / 2 := by
    have : ((2 * R₁ : ℝ≥0) : ℝ) ≤ R := hR2
    push_cast at this; linarith
  refine ⟨R, ?_⟩
  rintro _ ⟨π, _, a, Y, Z, ha, ha1, rfl, hZ, rfl⟩
  rw [setLIntegral_edist_eq] at hR₁' ⊢
  have hs (r : ℝ) : MeasurableSet {y : V | r ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  have hT (r : ℝ) : Measurable fun y : V => ENNReal.ofReal ({y : V | r ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) y) :=
    ((by fun_prop : Measurable fun y : V => ‖y‖ ^ 2).indicator (hs r)).ennreal_ofReal
  rw [← (measurePreserving_lawOf (a • Y + Z)).lintegral_comp (hT R)]
  rw [← (measurePreserving_lawOf Y).lintegral_comp (hT R₁)] at hR₁'
  have hZm := mem_expBall.1 hZ
  have m1 : Measurable fun w => ENNReal.ofReal ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (Y w)) :=
    (hT R₁).comp (Lp.stronglyMeasurable Y).measurable
  have m2 : Measurable fun w => ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2)) :=
    (measurable_expSq b).comp (Lp.stronglyMeasurable Z).measurable
  calc ∫⁻ w, ENNReal.ofReal ({y : V | (R : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) ((a • Y + Z : Lp V 2 π) w)) ∂π
      ≤ ∫⁻ w, (4 * ENNReal.ofReal ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (Y w)) +
          ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2))) ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [Lp.coeFn_add (a • Y) Z, Lp.coeFn_smul a Y] with w h1 h2
        rw [h1, Pi.add_apply, h2, Pi.smul_apply]
        have h3 := indicator_sq_add_le (x := Y w) (z := Z w) ha ha1 hb hR0'
        have h4 : ({y : V | (R : ℝ) / 2 ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (Y w) : ℝ) ≤
            {y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (Y w) :=
          indicator_le_indicator_of_subset (fun y hy => hR2'.trans hy) (fun _ => sq_nonneg _) _
        have h0 : 0 ≤ ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (Y w) : ℝ) :=
          indicator_nonneg (fun _ _ => sq_nonneg _) _
        rw [← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h3.trans (by gcongr))
    _ = 4 * ∫⁻ w, ENNReal.ofReal ({y : V | (R₁ : ℝ) ≤ ‖y‖}.indicator (fun y => ‖y‖ ^ 2) (Y w)) ∂π +
          ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * ∫⁻ w, ENNReal.ofReal (Real.exp (b * ‖Z w‖ ^ 2)) ∂π := by
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2]
    _ ≤ 4 * (η / 8) + ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * M := by gcongr
    _ ≤ η / 2 + η / 2 := by
        gcongr
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ← mul_div_assoc,
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    _ = η := ENNReal.add_halves η

/-! ## Decomposition of the iterates -/

/-- a Gaussian moment bounds the second moment -/
theorem norm_le_of_mem_expBall {b : ℝ} (hb : 0 < b) {M : ℝ≥0∞} (hM : M ≠ ⊤) {Z : Lp V 2 P} (hZ : Z ∈ expBall P b M) :
    ‖Z‖ ≤ √(M.toReal / b) := by
  have h1 := mem_expBall.1 hZ
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hb, mul_comm, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  simp only [real_inner_self_eq_norm_sq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => by positivity)
    (by fun_prop)]
  refine ENNReal.toReal_mono hM (le_trans (lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_) h1)
  linarith [Real.add_one_le_exp (b * ‖Z w‖ ^ 2)]

/-- the images `X + drift X` have a uniform Gaussian moment -/
theorem exists_add_drift_mem_expBall (ε : Coeff) (hp : HasGaussianMoment p.meas) :
    ∃ (b : ℝ) (M : ℝ≥0∞), 0 < b ∧ M ≠ ⊤ ∧ 1 ≤ M ∧ ∀ (π : Measure (V × V)) [IsProbabilityMeasure π] (X : Lp V 2 π),
      X + drift ε p X ∈ expBall π b M := by
  obtain ⟨a, ha, hi⟩ := hp
  have hε := ε.2
  have hb : 0 < min (a / 4) (1 / (16 * ε.1)) := by positivity
  have hb' : 4 * min (a / 4) (1 / (16 * ε.1)) < 1 / (2 * ε.1) := by
    have h1 : min (a / 4) (1 / (16 * ε.1)) ≤ 1 / (16 * ε.1) := min_le_right _ _
    have h2 : 4 * (1 / (16 * ε.1)) = 1 / (2 * ε.1) / 2 := by field_simp; norm_num
    have h3 : 0 < 1 / (2 * ε.1) := by positivity
    linarith
  refine ⟨min (a / 4) (1 / (16 * ε.1)), 1 + (∫⁻ y, ENNReal.ofReal (Real.exp (4 * min (a / 4) (1 / (16 * ε.1)) * ‖y‖ ^ 2)) ∂p.meas +
    ENNReal.ofReal ((1 - 2 * (4 * min (a / 4) (1 / (16 * ε.1))) * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2))), hb, ?_, le_self_add,
    fun π _ X => mem_expBall.2 <| (lintegral_exp_sq_add_drift_le ε p X hb hb').trans le_add_self⟩
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩⟩
  refine ne_top_of_le_ne_top (hi.lintegral_lt_top).ne (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))))
  have h1 : min (a / 4) (1 / (16 * ε.1)) ≤ a / 4 := min_le_left _ _
  linarith

/-- up to a small error every iterate is `a X₀ + Z` with `Z` in a fixed convex set -/
theorem exists_labelIterate_decomposition (hm : 0 < m) (hp : IsStronglyLogConcave m p) {b : ℝ} (hb : 0 < b)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (h1M : 1 ≤ M) (hB : ∀ X : Lp V 2 P, X + drift ε p X ∈ expBall P b M) {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) {p' : PTwo V}
    (X₀ : Lp V 2 P) {A ρ : ℝ} (hA : ‖X₀‖ ≤ A) (hρ1 : ρ ≤ 1)
    (hρ : dist p' p + √(4 * (A + √(M.toReal / b) + 1) * dist p' p / (m * ε.1)) ≤ ρ) (k : ℕ) :
    ∃ (a : ℝ) (Z : Lp V 2 P), 0 ≤ a ∧ a ≤ 1 ∧ Z ∈ expBall P b M ∧
      ‖labelIterate ε p' h X₀ k - (a • X₀ + Z)‖ ≤ ρ := by
  have hε := ε.2
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  induction k with
  | zero => exact ⟨1, 0, zero_le_one, le_rfl, zero_mem_expBall b h1M, by simpa [labelIterate_zero] using hρ0⟩
  | succ k ih =>
    obtain ⟨a, Z, ha, ha1, hZ, hW⟩ := ih
    obtain ⟨h0, h1⟩ := hh k
    rw [labelIterate_succ]
    generalize labelIterate ε p' h X₀ k = X at *
    have hXn : ‖X‖ ≤ A + √(M.toReal / b) + 1 := by
      have e1 : X = (X - (a • X₀ + Z)) + (a • X₀ + Z) := by abel
      have e2 : ‖a • X₀‖ ≤ A := by
        rw [norm_smul, Real.norm_of_nonneg ha]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hA
      have e3 := norm_le_of_mem_expBall hb hM hZ
      calc ‖X‖ ≤ ‖X - (a • X₀ + Z)‖ + (‖a • X₀‖ + ‖Z‖) := by
            conv_lhs => rw [e1]
            exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by linarith
    have he : ‖drift ε p' X - drift ε p X‖ ≤ ρ := by
      refine (norm_drift_target_sub_le hm hp p' X).trans (le_trans ?_ hρ)
      gcongr
    refine ⟨(1 - h k) * a, (1 - h k) • Z + h k • (X + drift ε p X), by nlinarith, by nlinarith,
      (convex_expBall hb.le _) hZ (hB X) (by linarith) h0 (by ring), ?_⟩
    have e : X + h k • drift ε p' X - (((1 - h k) * a) • X₀ + ((1 - h k) • Z + h k • (X + drift ε p X))) =
        (1 - h k) • (X - (a • X₀ + Z)) + h k • (drift ε p' X - drift ε p X) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - h k)]
    nlinarith [mul_le_mul_of_nonneg_left hW (by linarith : 0 ≤ 1 - h k), mul_le_mul_of_nonneg_left he h0]

/-- **uniform tails of the iteration**: iterates started near `q₀` with a target near `p` are near a compact set -/
theorem exists_isCompact_iterate (hm : 0 < m) (hp : IsStronglyLogConcave m p) (ε : Coeff) (q₀ : PTwo V) :
    ∃ K : Set (PTwo V), IsCompact K ∧ ∀ ρ > 0, ∃ η > 0, ∀ q₀' p' : PTwo V, dist q₀' q₀ ≤ η → dist p' p ≤ η →
      ∀ h : ℕ → ℝ, (∀ j, 0 ≤ h j ∧ h j ≤ 1) → ∀ k, ∃ s ∈ K, dist (iterate ε p' h q₀' k) s ≤ ρ := by
  have hε := ε.2
  obtain ⟨b, M, hb, hM, h1M, hB⟩ := exists_add_drift_mem_expBall ε (hp.hasGaussianMoment hm)
  refine ⟨_, isCompact_closure_dampedSet q₀ hb hM, fun ρ hρ => ?_⟩
  set A := √(∫ x, ‖x‖ ^ 2 ∂q₀.meas) + 1 with hA
  set c := A + √(M.toReal / b) + 1 with hc
  have hlim : Tendsto (fun r : ℝ => r + √(4 * c * r / (m * ε.1))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => r + √(4 * c * r / (m * ε.1)) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (ge_mem_nhds (lt_min one_pos (half_pos hρ))))
  refine ⟨min (η₀ / 2) (min 1 (ρ / 2)), by positivity, fun q₀' p' hq hp'' h hh k => ?_⟩
  obtain ⟨π, _, X₀, Y₀, -, -, -, hX₀, hY₀, hd⟩ := exists_isCoupling_norm_eq_dist q₀' q₀
  have hXA : ‖X₀‖ ≤ A := by
    have h1 : ‖Y₀‖ = √(∫ x, ‖x‖ ^ 2 ∂q₀.meas) := by
      rw [← hY₀, ← norm_sq_eq_integral_lawOf, Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖X₀‖ ≤ ‖X₀ - Y₀‖ + ‖Y₀‖ := by simpa using norm_add_le (X₀ - Y₀) Y₀
    have h3 : dist q₀' q₀ ≤ 1 := hq.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hr := hη₀' (y := dist p' p) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (hp''.trans (min_le_left _ _)).trans_lt (half_lt_self hη₀))
  obtain ⟨a, Z, ha, ha1, hZ, hW⟩ := exists_labelIterate_decomposition hm hp hb hM h1M (hB π) hh X₀ hXA (min_le_left _ _) hr k
  refine ⟨lawOf (a • Y₀ + Z), subset_closure ⟨π, _, a, Y₀, Z, ha, ha1, hY₀, hZ, rfl⟩, ?_⟩
  have h1 := dist_lawOf_le (labelIterate ε p' h X₀ k) (a • Y₀ + Z)
  rw [lawOf_labelIterate, hX₀] at h1
  refine h1.trans ?_
  have e : labelIterate ε p' h X₀ k - (a • Y₀ + Z) = (labelIterate ε p' h X₀ k - (a • X₀ + Z)) + a • (X₀ - Y₀) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ha, hd]
  have h2 : a * dist q₀' q₀ ≤ ρ / 2 :=
    (mul_le_of_le_one_left dist_nonneg ha1).trans (hq.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h3 := hW.trans (min_le_right _ _)
  linarith

/-! ## The divergence as a function of both laws -/

theorem payoff_comm (ε : Coeff) (q ν : PTwo V) : payoff ε q ν = payoff ε ν q := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  rw [(payoff_spec ε q ν).1 f g h, (payoff_spec ε ν q).1 g f h.swap, add_comm]

/-- local Lipschitz bound for the divergence in the first law -/
theorem abs_sinkhornDiv_sub_le (ε : Coeff) (q q' ν : PTwo V) :
    |sinkhornDiv ε q ν - sinkhornDiv ε q' ν| ≤
      (√(∫ y, ‖y‖ ^ 2 ∂q.meas) + √(∫ y, ‖y‖ ^ 2 ∂q'.meas) + √(∫ y, ‖y‖ ^ 2 ∂ν.meas)) * dist q q' := by
  have h1 := abs_le.1 (abs_payoff_sub_le ε ν q q')
  have h2 := abs_le.1 (abs_payoff_self_sub_le ε q q')
  simp only [sinkhornDiv_eq_payoff]
  rw [abs_le, add_mul _ (√(∫ y, ‖y‖ ^ 2 ∂ν.meas))]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- local Lipschitz bound for the divergence in the target -/
theorem abs_sinkhornDiv_target_sub_le (ε : Coeff) (q ν ν' : PTwo V) :
    |sinkhornDiv ε q ν - sinkhornDiv ε q ν'| ≤
      (√(∫ y, ‖y‖ ^ 2 ∂ν.meas) + √(∫ y, ‖y‖ ^ 2 ∂ν'.meas) + √(∫ y, ‖y‖ ^ 2 ∂q.meas)) * dist ν ν' := by
  have e (ν : PTwo V) : sinkhornDiv ε q ν = sinkhornDiv ε ν q := by
    rw [sinkhornDiv_eq_payoff, sinkhornDiv_eq_payoff, payoff_comm ε q ν]; ring
  rw [e ν, e ν']
  exact abs_sinkhornDiv_sub_le ε ν ν' q

/-- near a compact set, a small divergence forces a small distance -/
theorem exists_dist_le_of_sinkhornDiv_le (ε : Coeff) {K : Set (PTwo V)} (hK : IsCompact K) (p : PTwo V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s ∈ K, ∀ s', dist s' s ≤ η → sinkhornDiv ε s' p ≤ η → dist s' p ≤ δ := by
  by_contra! hcon
  choose s hs s' h1 h2 h3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq hs
  have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have ha' : Tendsto (s' ∘ φ) atTop (𝓝 a) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ (s (φ n)) _).trans (add_le_add_left (h1 (φ n)) _)) ?_)
    simpa using h0.add (tendsto_iff_dist_tendsto_zero.1 ha)
  have h4 : sinkhornDiv ε a p ≤ 0 :=
    le_of_tendsto_of_tendsto' (((continuous_sinkhornDiv ε p).tendsto a).comp ha') h0 fun n => h2 (φ n)
  have h5 := (sinkhornDiv_eq_zero_iff ε a p).1 (le_antisymm h4 (sinkhornDiv_nonneg ε a p))
  have h6 : δ ≤ dist a p := ge_of_tendsto' (ha'.dist tendsto_const_nhds) fun n => (h3 (φ n)).le
  rw [h5, dist_self] at h6
  linarith

end SGF
