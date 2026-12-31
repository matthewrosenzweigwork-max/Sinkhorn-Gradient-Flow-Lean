module
public import SinkhornGradientFlow.Strict.OutwardField
public import SinkhornGradientFlow.Strict.Closeness
public import SinkhornGradientFlow.Empirical.ConditionalGrowth
public import TauCeti.MeasureTheory.Measure.Tight.Moment

/-! # Flows of unbounded support do not converge to finite laws (Corollary 5.3, l. 6032–6073)

The velocity has linear growth on finite intervals, so a flow of unbounded support keeps an unbounded support. If the flow converged to
a law `s` of bounded support, then for large times the velocity would point outwards on a large sphere, and the mass outside would not
decrease. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section paths
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {v : ℝ → V → V} {T : ℝ} {y : ℝ → V}

theorem IsPath.hasDerivWithinAt_normSq (hv : Continuous (Function.uncurry v)) (hy : IsPath v T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ‖y s‖ ^ 2) (2 * ⟪y t, v t (y t)⟫) (Icc 0 T) t := (hy.hasDerivWithinAt hv ht).norm_sq

/-- Gronwall's inequality applied backwards -/
theorem IsPath.start_le (hv : Continuous (Function.uncurry v)) (hT : 0 ≤ T) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ A * (1 + ‖x‖)) (hy : IsPath v T y) :
    1 + ‖y 0‖ ^ 2 ≤ Real.exp (4 * A * T) * (1 + ‖y T‖ ^ 2) := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Real.exp (4 * A * s) * (1 + ‖y s‖ ^ 2))
      (Real.exp (4 * A * t) * (4 * A) * (1 + ‖y t‖ ^ 2) + Real.exp (4 * A * t) * (2 * ⟪y t, v t (y t)⟫)) (Icc 0 T) t := fun t ht => by
    have h1 : HasDerivWithinAt (fun s : ℝ => Real.exp (4 * A * s)) (Real.exp (4 * A * t) * (4 * A)) (Icc 0 T) t := by
      simpa using (((hasDerivAt_id t).const_mul (4 * A)).exp).hasDerivWithinAt (s := Icc 0 T)
    exact h1.mul ((hy.hasDerivWithinAt_normSq hv ht).const_add 1)
  have hmono : MonotoneOn (fun s => Real.exp (4 * A * s) * (1 + ‖y s‖ ^ 2)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have h1 := (abs_le.1 (abs_real_inner_le_norm (y t) (v t (y t)))).1
    have h2 := mul_le_mul_of_nonneg_left (hg t (interior_subset ht) (y t)) (norm_nonneg (y t))
    have h3 : ‖y t‖ * (A * (1 + ‖y t‖)) ≤ 2 * A * (1 + ‖y t‖ ^ 2) := by
      have : 0 ≤ A * (2 * (1 + ‖y t‖ ^ 2) - ‖y t‖ * (1 + ‖y t‖)) := mul_nonneg hA (by nlinarith [sq_nonneg (‖y t‖ - 1)])
      nlinarith
    have h4 : 0 ≤ 4 * A * (1 + ‖y t‖ ^ 2) + 2 * ⟪y t, v t (y t)⟫ := by linarith
    have h5 := mul_nonneg (Real.exp_pos (4 * A * t)).le h4
    linarith
  have h := hmono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simpa using h

/-- a sphere on which the field points outwards cannot be crossed inwards -/
theorem IsPath.le_norm_of_outward (hv : Continuous (Function.uncurry v)) (hy : IsPath v T y) {t₀ R : ℝ} (h0 : 0 ≤ t₀) (hR : 0 ≤ R)
    (hout : ∀ t ∈ Icc t₀ T, ∀ x, ‖x‖ = R → 0 < ⟪x, v t x⟫) (hyR : R ≤ ‖y t₀‖) (hT : t₀ ≤ T) : R ≤ ‖y T‖ := by
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left h0
  have h1 := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => -‖y s‖ ^ 2) (f' := fun s => -(2 * ⟪y s, v s (y s)⟫))
    (a := t₀) (b := T) (B := fun _ => -R ^ 2) (B' := fun _ => 0) ((isPath_iff.1 hy).1.norm.pow 2).neg.continuousOn (fun s hs => ?_) ?_
    continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _) (fun s hs he => ?_) (right_mem_Icc.2 hT)
  · exact (abs_le_abs_of_nonneg hR (abs_le_of_sq_le_sq' (by linarith : R ^ 2 ≤ ‖y T‖ ^ 2) (norm_nonneg _)).2 |>.trans_eq (abs_norm _)) |>.trans' (le_abs_self R)
  · have hs' : s ∈ Icc 0 T := hsub (Ico_subset_Icc_self hs)
    have h2 := (hy.hasDerivWithinAt_normSq hv hs').neg
    exact (h2.mono (Icc_subset_Icc_left hs'.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
  · exact neg_le_neg (pow_le_pow_left₀ hR hyR 2)
  · have h3 : ‖y s‖ = R := by
      have h4 : ‖y s‖ ^ 2 = R ^ 2 := neg_inj.1 he
      exact (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 h4
    have := hout s (Ico_subset_Icc_self hs) (y s) h3
    linarith

end paths

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p s : PTwo V} {ε : Coeff}

/-- linear growth of the velocity on finite intervals, from (rowgrowth) -/
theorem IsCharacteristicCurve.exists_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Lp V 2 P}
    (hX : IsCharacteristicCurve (fun _ => ε) p X) (hp : HasGaussianMoment p.meas) (T : ℝ) :
    ∃ A ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, ‖curveField (fun _ => ε) p X t x‖ ≤ A * (1 + ‖x‖) := by
  obtain ⟨b, hb, hG⟩ := hp
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hX.continuousOn.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
  have ht : IsTightMeasureSet ((fun q : PTwo V => q.meas) '' ((fun t => lawOf (X t)) '' Icc 0 T)) := by
    refine isTightMeasureSet_of_lintegral_edist_rpow_le (0 : V) (p := 2) (by norm_num) (C := ENNReal.ofReal (B ^ 2)) ENNReal.ofReal_ne_top ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h1 : ∫ x, ‖x‖ ^ 2 ∂(lawOf (X t)).meas ≤ B ^ 2 := by
      rw [← norm_sq_eq_integral_lawOf]; exact pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
    rw [ofReal_integral_eq_lintegral_ofReal (PTwo.memLp_id (lawOf (X t))).integrable_norm_pow' (ae_of_all _ fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  obtain ⟨C, hC⟩ := exists_rowLaw_moment_le ht hb ((integrable_iff_lintegral_ne_top b).1 hG) (e₀ := ε.1) (e₁ := ε.1) ε.2 1
  refine ⟨2 * |C|, by positivity, fun t ht x => ?_⟩
  obtain ⟨h1, h2⟩ := hC ε ⟨le_rfl, le_rfl⟩ (lawOf (X t)) (mem_image_of_mem _ ht)
  obtain ⟨f, g, hd⟩ := exists_isDualPair ε (lawOf (X t)) p
  obtain ⟨f', hd'⟩ := exists_isDualPair_self ε (lawOf (X t))
  have h3 := (h1 p le_rfl f g hd x).2
  have h4 := (h2 f' f' hd' x).2
  simp only [pow_one] at h3 h4
  have h5 : C * (1 + ‖x‖) ≤ |C| * (1 + ‖x‖) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  rw [curveField_of_nonneg _ _ _ ht.1, velocity, hd.condMean_eq, hd'.condMean_eq]
  calc _ ≤ _ := _root_.norm_sub_le _ _
    _ ≤ _ := add_le_add ((norm_integral_le_integral_norm _).trans (h3.trans h5)) ((norm_integral_le_integral_norm _).trans (h4.trans h5))
    _ = _ := by ring

/-- near a limit of bounded support the velocity points outwards on a large sphere -/
theorem eventually_outward (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V} (hq : Tendsto q atTop (𝓝 s)) {R : ℝ}
    (hout : ∀ x : V, ‖x‖ = R → 0 < ⟪x, velocity ε s p x⟫) :
    ∀ᶠ t in atTop, ∀ x : V, ‖x‖ = R → 0 < ⟪x, velocity ε (q t) p x⟫ := by
  by_contra hcon
  obtain ⟨τ, hτ, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at h1
  choose x hx1 hx2 using h1
  obtain ⟨y, hy, σ, hσ, hlim⟩ := (isCompact_sphere (0 : V) R).tendsto_subseq (x := x) fun j => mem_sphere_zero_iff_norm.2 (hx1 j)
  obtain ⟨b, hb, hG⟩ := id hp
  have hw : Tendsto (fun j => ((q (τ (σ j)) : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 s) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto s).comp (hq.comp (hτ.comp hσ.tendsto_atTop))
  have h2 := (tendsto_velocity_of_moment (εn := fun _ => ε) (νn := fun _ => p) tendsto_const_nhds hw tendsto_const_nhds hp hb
    ((integrable_iff_lintegral_ne_top b).1 hG) (fun _ => le_rfl) hlim).1
  exact absurd (le_of_tendsto' (hlim.inner h2) fun j => hx2 (σ j)) (not_le.2 (hout y (mem_sphere_zero_iff_norm.1 hy)))

/-- **a flow from a law of unbounded support does not converge to a law of bounded support** -/
theorem IsFlow.not_tendsto_of_unbounded (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (h0 : ∀ R : ℝ, 0 < (q 0).meas (Metric.closedBall 0 R)ᶜ) {Rs : ℝ} (hs : ∀ᵐ y ∂s.meas, ‖y‖ ≤ Rs) : ¬ Tendsto q atTop (𝓝 s) := by
  intro hlim
  have hp' := hp.hasGaussianMoment hm
  obtain ⟨R₀, hR₀⟩ := exists_forall_inner_velocity_pos hm hp ε hs
  set R := max R₀ (max 0 Rs + 1) with hR
  have hR1 : max 0 Rs + 1 ≤ R := le_max_right _ _
  have hR2 : 0 < R := by linarith [le_max_left 0 Rs]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (eventually_outward (ε := ε) hp' hlim fun x hx => hR₀ x (hx ▸ le_max_left _ _))
  set T := max T₁ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq
  have hS : MeasurableSet (Metric.ball (0 : V) R)ᶜ := Metric.isOpen_ball.measurableSet.compl
  have hlaw : ∀ t ≥ 0, ∀ S : Set V, MeasurableSet S → (q t).meas S = P (X t ⁻¹' S) := fun t ht S hS => by
    rw [hqX t ht, ← (measurePreserving_lawOf (X t)).measure_preimage hS.nullMeasurableSet]
  have hvc := hX.continuous_curveField continuous_const hp'
  -- positive mass outside the ball at time `T`
  have h1 : 0 < (q T).meas (Metric.ball (0 : V) R)ᶜ := by
    rw [pos_iff_ne_zero]
    intro hz
    obtain ⟨A, hA, hg⟩ := hX.exists_growth hp' T
    obtain ⟨Y, hY1, hY2, hY3⟩ := hX.exists_isPath_version continuous_const hp' T
    refine (h0 (√(Real.exp (4 * A * T) * (1 + R ^ 2)))).ne' ?_
    rw [hlaw 0 le_rfl _ Metric.isClosed_closedBall.measurableSet.compl]
    rw [hlaw T hT0 _ hS] at hz
    have h2 : ∀ᵐ w ∂P, X T w ∈ Metric.ball (0 : V) R := by
      refine (ae_iff.2 ?_)
      exact hz
    suffices h : ∀ᵐ w ∂P, X 0 w ∈ Metric.closedBall (0 : V) (√(Real.exp (4 * A * T) * (1 + R ^ 2))) from ae_iff.1 h
    filter_upwards [h2, hY1 T ⟨hT0, le_rfl⟩, hY3] with w w1 w2 w3
    rw [mem_closedBall_zero_iff, ← hY2 w]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 := w3.start_le hvc hT0 hA hg
    have h4 : ‖Y w T‖ ^ 2 ≤ R ^ 2 := by
      rw [← w2]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 w1).le 2
    have h5 := mul_le_mul_of_nonneg_left (add_le_add_right h4 1) (Real.exp_pos (4 * A * T)).le
    linarith
  -- the mass outside does not decrease
  have h2 : ∀ t ≥ T, (q T).meas (Metric.ball (0 : V) R)ᶜ ≤ (q t).meas (Metric.ball (0 : V) R)ᶜ := fun t ht => by
    have ht0 : 0 ≤ t := hT0.trans ht
    rw [hlaw T hT0 _ hS, hlaw t ht0 _ hS]
    obtain ⟨Y, hY1, hY2, hY3⟩ := hX.exists_isPath_version continuous_const hp' t
    refine measure_mono_ae ?_
    filter_upwards [hY1 T ⟨hT0, ht⟩, hY1 t ⟨ht0, le_rfl⟩, hY3] with w w1 w2 w3 hw
    have h3 : R ≤ ‖X T w‖ := by simpa using hw
    have h4 : R ≤ ‖Y w t‖ := w3.le_norm_of_outward hvc hT0 hR2.le (fun u hu x hx => by
      have hu0 : 0 ≤ u := hT0.trans hu.1
      rw [curveField_of_nonneg _ _ _ hu0, ← hqX u hu0]
      exact hT₁ u ((le_max_left _ _).trans hu.1) x hx) (w1 ▸ h3) ht
    change X t w ∈ (Metric.ball (0 : V) R)ᶜ
    rw [w2]
    simpa using h4
  have hw : Tendsto (fun t => ((q t : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 s) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto s).comp hlim
  have h3 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (Metric.isOpen_ball (x := (0 : V)) (ε := R)).isClosed_compl
  have h4 : s.meas (Metric.ball (0 : V) R)ᶜ = 0 := by
    suffices h : ∀ᵐ y ∂s.meas, y ∈ Metric.ball (0 : V) R from ae_iff.1 h
    filter_upwards [hs] with y hy
    exact mem_ball_zero_iff.2 (by linarith [le_max_right 0 Rs])
  have h5 : (q T).meas (Metric.ball (0 : V) R)ᶜ ≤ 0 := by
    refine le_trans ?_ (h3.trans_eq h4)
    exact le_limsup_of_frequently_le ((eventually_ge_atTop T).mono h2).frequently
  exact absurd h5 (not_le.2 h1)

end SGF
