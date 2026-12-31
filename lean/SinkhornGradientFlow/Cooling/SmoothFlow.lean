module
public import SinkhornGradientFlow.Cooling.Smoothing
public import SinkhornGradientFlow.Cooling.Delayed
public import SinkhornGradientFlow.Flow.CharacteristicMap
public import SinkhornGradientFlow.Flow.Averaged

/-! # The characteristics for continuous coefficients converge, with their Jacobians (l. 10686–10693) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {e : ℝ → Coeff} {p : PTwo V} {q : ℝ → PTwo V}

/-- the logarithm of the Jacobian of the characteristics -/
@[expose] def logJac (v : ℝ → V → V) (Φ : ℝ → V → V) (t : ℝ) (x : V) : ℝ := ∫ s in (0 : ℝ)..t, divergence (v s) (Φ s x)

theorem continuous_divergence_triple (hp : HasGaussianMoment p.meas) :
    Continuous fun z : (Coeff × PTwo V) × V => divergence (velocity z.1.1 z.1.2 p) z.2 :=
  continuous_divergence (T := Coeff × PTwo V) (v := fun z => velocity z.1 z.2 p)
    (continuous_fderiv_velocity (T := Coeff × PTwo V) (ε := Prod.fst) (q := Prod.snd) continuous_fst continuous_snd hp)

theorem stronglyMeasurable_divergence_curveVel (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0))
    (hq : ContinuousOn q (Ici 0)) : StronglyMeasurable fun z : ℝ × V => divergence (curveVel e q p z.1) z.2 :=
  (continuous_divergence_triple hp).comp_stronglyMeasurable
    ((((measurable_cut he).stronglyMeasurable.prodMk (continuous_max hq).stronglyMeasurable).comp_measurable measurable_fst).prodMk
      (stronglyMeasurable_id.comp_measurable measurable_snd))

/-- the smooth characteristics near the given ones: all that the change of variables needs -/
theorem exists_smooth_characteristics (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (hq : ContinuousOn q (Ici 0))
    {Φ : ℝ → V → V} (h0 : ∀ x, Φ 0 x = x) (hsol : ∀ T ≥ 0, ∀ x, Solves (curveVel e q p) T fun t => Φ t x) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (Ψ : ℕ → V → V) (L : ℕ → V → ℝ), (∀ n, ContDiff ℝ 1 (Ψ n) ∧ Function.Bijective (Ψ n) ∧ ∀ x, (fderiv ℝ (Ψ n) x).det = Real.exp (L n x)) ∧
      (∀ x, Tendsto (fun n => Ψ n x) atTop (𝓝 (Φ T x))) ∧ (∀ x, Tendsto (fun n => L n x) atTop (𝓝 (logJac (curveVel e q p) Φ T x))) ∧
      ∃ A : ℝ, 0 < A ∧ (∀ n x, 1 + ‖x‖ ≤ (1 + ‖Ψ n x‖) * A) ∧ ∀ r : ℝ, ∃ B : ℝ, ∀ n x, ‖x‖ ≤ r → |L n x| ≤ B := by
  obtain ⟨c, hc, hcm, hct⟩ := exists_smooth_coeff he
  obtain ⟨C, K, hCK⟩ := exists_field_constants hp e hq
  have hcont := continuous_velocity_triple hp
  have hdiv := continuous_divergence_triple hp
  have hqm := continuous_max hq
  -- the fields
  set w : ℕ → ℝ → V → V := fun n t => velocity (c n t) (q (max t 0)) p with hw
  have hwc (n : ℕ) : Continuous (Function.uncurry (w n)) :=
    hcont.comp ((((hc n).comp continuous_fst).prodMk (hqm.comp continuous_fst)).prodMk continuous_snd)
  have hcT (n : ℕ) {S t : ℝ} (ht : t ∈ Icc 0 S) : c n t ∈ Icc (cut e (S + 1)) (cut e 0) :=
    ⟨(antitone_cut he (by linarith [ht.2])).trans (hcm n t).1, (hcm n t).2⟩
  have hwg (n : ℕ) : ∀ S, ∀ t ∈ Icc 0 S, ∀ x, ‖w n t x‖ ≤ C (S + 1) * (1 + ‖x‖) := fun S t ht =>
    (hCK (S + 1) t ⟨ht.1, by linarith [ht.2]⟩ _ (hcT n ht)).1
  have hwL (n : ℕ) : ∀ S R, ∀ t ∈ Icc 0 S, LipschitzOnWith (K (S + 1) R) (w n t) (Metric.closedBall 0 R) := fun S R t ht =>
    ((hCK (S + 1) t ⟨ht.1, by linarith [ht.2]⟩ _ (hcT n ht)).2 R).1
  have hvm := stronglyMeasurable_curveVel hp he hq
  have hvg : ∀ S, ∀ t ∈ Icc 0 S, ∀ x, ‖curveVel e q p t x‖ ≤ C S * (1 + ‖x‖) := fun S t ht => (hCK S t ht _ (cut_mem he ht.2)).1
  -- the smooth characteristics
  have hchar (n : ℕ) := exists_characteristicMap (hwc n) (fun t => differentiable_velocity _ _ hp)
    (continuous_fderiv_velocity (T := ℝ) (ε := c n) (q := fun t => q (max t 0)) (hc n) hqm hp)
    (fun S => exists_norm_velocity_le (S := ℝ) (ε := c n) (q := fun t => q (max t 0)) (hc n) hqm hp isCompact_Icc)
  choose Θ t1 t2 t3 _ t5 _ t7 using hchar
  have hC1 (n : ℕ) (s t : ℝ) : ContDiff ℝ 1 (Θ n s t) :=
    (t5 n).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) : ContDiff ℝ 1 fun x : V => (s, x, t))
  have hpath (n : ℕ) (x : V) : Continuous fun t => Θ n 0 t x := continuous_iff_continuousAt.2 fun t => (t2 n 0 t x).continuousAt
  have hsolw (n : ℕ) (x : V) (S : ℝ) : Solves (w n) S fun t => Θ n 0 t x := by
    refine ⟨(hpath n x).continuousOn, fun t _ => ?_⟩
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => t2 n 0 s x)
      ((hwc n).comp (continuous_id.prodMk (hpath n x)) |>.intervalIntegrable 0 t)
    change Θ n 0 t x = Θ n 0 0 x + _
    rw [this]; abel
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  set A := Real.exp (C (T + 1) * T) with hA
  have hgr (n : ℕ) (x : V) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : 1 + ‖Θ n 0 t x‖ ≤ (1 + ‖Θ n 0 s x‖) * A :=
    (hsolw n x T).one_add_norm_le (C := fun S => C (S + 1)) (hwc n).stronglyMeasurable (hwg n) hs ht
  -- the compact set of parameters
  obtain ⟨S, hS, hmem⟩ := exists_compact_params (e := e) hq (T + 1)
  have hparam (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) : (c n s, q (max s 0)) ∈ S := hmem s ⟨hs.1, by linarith [hs.2]⟩ _ (hcT n hs)
  have hae : ∀ᵐ s : ℝ, ContinuousAt (cut e) s := by rw [ae_iff]; exact (countable_jumps he).measure_zero _
  -- convergence of the positions
  have hconv (x : V) {t : ℝ} (ht : t ∈ Icc 0 T) : Tendsto (fun n => Θ n 0 t x) atTop (𝓝 (Φ t x)) := by
    have hzs := hsol T hT x
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hzs.1
    set R := max R₁ ((1 + ‖x‖) * A) with hR
    have hyR (n : ℕ) : ∀ s ∈ Icc 0 T, ‖Θ n 0 s x‖ ≤ R := fun s hs => by
      have := hgr n x hz hs
      rw [t1] at this
      exact (by linarith : ‖Θ n 0 s x‖ ≤ (1 + ‖x‖) * A).trans (le_max_right _ _)
    have hzR : ∀ s ∈ Icc 0 T, ‖Φ s x‖ ≤ R := fun s hs => (hR₁ s hs).trans (le_max_left _ _)
    have hi1 (n : ℕ) : IntervalIntegrable (fun s => w n s (Φ s x)) volume 0 T :=
      intervalIntegrable_field (hwc n).stronglyMeasurable (C := fun S => C (S + 1)) (hwg n) hzs.1 hz hTT
    have hi2 : IntervalIntegrable (fun s => curveVel e q p s (Φ s x)) volume 0 T := intervalIntegrable_field hvm hvg hzs.1 hz hTT
    have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖w n s (Φ s x) - curveVel e q p s (Φ s x)‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖w n s (Φ s x) - curveVel e q p s (Φ s x)‖) atTop (𝓝 (∫ _ in (0 : ℝ)..T, (0 : ℝ))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (C (T + 1) + C T) * (1 + R)) (.of_forall fun n => ?_)
          (.of_forall fun n => ae_of_all _ fun s hs => ?_) intervalIntegrable_const ?_
        · exact ((hi1 n).sub hi2).norm.aestronglyMeasurable_restrict_uIoc
        · rw [uIoc_of_le hT] at hs
          have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
          rw [norm_norm]
          have h3 := hwg n T s hs' (Φ s x)
          have h4 := hvg T s hs' (Φ s x)
          have h5 := hzR s hs'
          have g1 := growth_nonneg hvg hT
          have g2 := growth_nonneg (C := fun S => C (S + 1)) (hwg n) hT
          have h6 : (C (T + 1) + C T) * (1 + ‖Φ s x‖) ≤ (C (T + 1) + C T) * (1 + R) := by gcongr
          linarith [norm_sub_le (w n s (Φ s x)) (curveVel e q p s (Φ s x))]
        · filter_upwards [hae] with s hs _
          have h3 : Tendsto (fun n => w n s (Φ s x)) atTop (𝓝 (curveVel e q p s (Φ s x))) :=
            (hcont.tendsto ((cut e s, q (max s 0)), Φ s x)).comp (((hct s hs).prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
          simpa using (h3.sub_const (curveVel e q p s (Φ s x))).norm
      simpa using h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hlim.mul_const (Real.exp (K (T + 1) R * T)))
    exact norm_sub_le_integral_field (v := curveVel e q p) (w := w n) (y := fun t => Θ n 0 t x) (z := fun t => Φ t x) (R := R) hT
      (fun t ht => ⟨intervalIntegrable_field (hwc n).stronglyMeasurable (C := fun S => C (S + 1)) (hwg n) (hsolw n x T).1 hz ht, (hsolw n x T).2 t ht⟩)
      (fun t ht => ⟨intervalIntegrable_field hvm hvg hzs.1 hz ht, hzs.2 t ht⟩) (by simp only [t1, h0]) (hsolw n x T).1 hzs.1 (hyR n) hzR
      (hwL n T R) ((hi1 n).sub hi2).norm ht
  -- the bound of the divergence
  have hbd (r : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ s ∈ Icc 0 T, ∀ x, ‖x‖ ≤ r → |divergence (w n s) (Θ n 0 s x)| ≤ B := by
    obtain ⟨B, hB⟩ := (hS.prod (isCompact_closedBall (0 : V) ((1 + r) * A))).exists_bound_of_continuousOn hdiv.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun n s hs x hx => ?_⟩
    have h3 := hgr n x hz hs
    rw [t1] at h3
    have h4 : (1 + ‖x‖) * A ≤ (1 + r) * A := by have := (Real.exp_pos (C (T + 1) * T)).le; gcongr
    exact (hB ((c n s, q (max s 0)), Θ n 0 s x) ⟨hparam n hs, mem_closedBall_zero_iff.2 (by linarith)⟩).trans (le_max_left _ _)
  have hdc (n : ℕ) (x : V) : Continuous fun s => divergence (w n s) (Θ n 0 s x) :=
    hdiv.comp (((hc n).prodMk hqm).prodMk (hpath n x))
  refine ⟨fun n => Θ n 0 T, fun n x => ∫ s in (0 : ℝ)..T, divergence (w n s) (Θ n 0 s x), fun n => ⟨hC1 n 0 T, ?_, t7 n 0 T⟩,
    fun x => hconv x hTT, fun x => ?_, A, Real.exp_pos _, fun n x => ?_, fun r => ?_⟩
  · exact Function.bijective_iff_has_inverse.2 ⟨Θ n T 0, fun x => (t3 n 0 T 0 x).trans (t1 n 0 x), fun x => (t3 n T 0 T x).trans (t1 n T x)⟩
  · obtain ⟨B, -, hB⟩ := hbd ‖x‖
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) (.of_forall fun n => (hdc n x).aestronglyMeasurable)
      (.of_forall fun n => ae_of_all _ fun s hs => ?_) intervalIntegrable_const ?_
    · rw [uIoc_of_le hT] at hs
      exact hB n s ⟨hs.1.le, hs.2⟩ x le_rfl
    · filter_upwards [hae] with s hs hs'
      rw [uIoc_of_le hT] at hs'
      exact (hdiv.tendsto ((cut e s, q (max s 0)), Φ s x)).comp
        (((hct s hs).prodMk_nhds tendsto_const_nhds).prodMk_nhds (hconv x ⟨hs'.1.le, hs'.2⟩))
  · have := hgr n x hTT hz
    rwa [t1] at this
  · obtain ⟨B, hB0, hB⟩ := hbd r
    refine ⟨B * |T - 0|, fun n x hx => ?_⟩
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le hT] at hs
    exact hB n s ⟨hs.1.le, hs.2⟩ x hx

end SGF.CoolStart
