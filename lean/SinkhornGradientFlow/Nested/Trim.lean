module
public import Mathlib
public import SinkhornGradientFlow.Plans.MeansConverge
public import SinkhornGradientFlow.Strict.MomentCompact

/-! # N048 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem contDiff_condMean_of (ε : Coeff) {q ν : PTwo V} (hν : HasGaussianMoment ν.meas ∨ ν = q) (n : ℕ) :
    ContDiff ℝ n (condMean ε q ν) :=
  contDiffOn_univ.1 (analyticOnNhd_condMean ε hν).contDiffOn_of_completeSpace

/-- The argument by contradiction. `S θ q q₁` says that the sources are `θ`-close, in either sense of the text. -/
theorem velocity_trim_aux (ε : Coeff) {a : ℝ} (ha : 0 < a) (C : ℝ≥0) (R R' : ℝ) {η : ℝ} (hη : 0 < η)
    (S : ℝ → PTwo V → PTwo V → Prop) (hS0 : ∀ θ q q₁, S θ q q₁ → 0 ≤ θ)
    (hSR : ∀ θ q q₁, S θ q q₁ → ∀ᵐ x ∂q₁.meas, ‖x‖ ≤ R)
    (hSc : ∀ (θ : ℕ → ℝ) (q q₁ : ℕ → PTwo V) (s : PTwo V), Tendsto θ atTop (𝓝 0) → (∀ n, S (θ n) (q n) (q₁ n)) →
      Tendsto q₁ atTop (𝓝 s) → Tendsto (fun n => (q n : ProbabilityMeasure V)) atTop (𝓝 s)) :
    ∃ δ > 0, ∀ (θ : ℝ) (q q₁ p' p₁ : PTwo V),
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p'.meas ≤ C →
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p₁.meas ≤ C →
      S θ q q₁ → θ + dist p' p₁ ≤ δ →
      ∀ x, ‖x‖ ≤ R' → ‖velocity ε q p' x - velocity ε q₁ p₁ x‖ ≤ η ∧
        ‖fderiv ℝ (velocity ε q p') x - fderiv ℝ (velocity ε q₁ p₁) x‖ ≤ η := by
  by_contra! hcon
  have hd : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose θ q q₁ p' p₁ hp' hp₁ hS hle x hx hbad using fun n : ℕ => hcon _ (hd n)
  have hθ0 := fun n => hS0 _ _ _ (hS n)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hθ : Tendsto θ atTop (𝓝 0) := squeeze_zero hθ0 (fun n => (le_add_of_nonneg_right dist_nonneg).trans (hle n)) hlim
  have hpp : Tendsto (fun n => dist (p' n) (p₁ n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (le_add_of_nonneg_left (hθ0 n)).trans (hle n)) hlim
  -- compactness
  have hK := (isCompact_gaussianSet (V := V) ha (M := ENNReal.ofReal (Real.exp (a * R ^ 2))) ENNReal.ofReal_ne_top).prod
    (isCompact_gaussianSet (V := V) ha (M := (C : ℝ≥0∞)) ENNReal.coe_ne_top)
  have hmem : ∀ n, (q₁ n, p' n) ∈ gaussianSet V a (ENNReal.ofReal (Real.exp (a * R ^ 2))) ×ˢ gaussianSet V a (C : ℝ≥0∞) := by
    refine fun n => ⟨?_, hp' n⟩
    have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) ∂(q₁ n).meas ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (a * R ^ 2)) ∂(q₁ n).meas := by
      refine lintegral_mono_ae ((hSR _ _ _ (hS n)).mono fun x hx => ?_)
      gcongr
    change ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2)) ∂(q₁ n).meas ≤ _
    simpa using h1
  obtain ⟨⟨s, t⟩, -, σ, hσ, hst⟩ := hK.tendsto_subseq hmem
  have hq₁ : Tendsto (fun n => q₁ (σ n)) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hst
  have hp'l : Tendsto (fun n => p' (σ n)) atTop (𝓝 t) := (continuous_snd.tendsto _).comp hst
  have hp₁l : Tendsto (fun n => p₁ (σ n)) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_dist hp'l (hpp.comp hσ.tendsto_atTop)
  have hw : Continuous fun q : PTwo V => (q : ProbabilityMeasure V) := WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)
  have hq := hSc (fun n => θ (σ n)) (fun n => q (σ n)) (fun n => q₁ (σ n)) s (hθ.comp hσ.tendsto_atTop) (fun n => hS _) hq₁
  have A := (conditional_means_converge (εn := fun _ => ε) tendsto_const_nhds hq ((hw.tendsto t).comp hp'l)
    ⟨a, ha, C, fun n => hp' _⟩).2.2
  have B := (conditional_means_converge (εn := fun _ => ε) tendsto_const_nhds ((hw.tendsto s).comp hq₁) ((hw.tendsto t).comp hp₁l)
    ⟨a, ha, C, fun n => hp₁ _⟩).2.2
  have gm : ∀ r : PTwo V, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂r.meas ≤ C → HasGaussianMoment r.meas := fun r hr =>
    ⟨a, ha, (integrable_iff_lintegral_ne_top a).2 (hr.trans_lt ENNReal.coe_lt_top).ne⟩
  -- both derivatives of the difference are small on the ball
  have key : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ y, ‖y‖ ≤ R' →
      ‖iteratedFDeriv ℝ j (fun z => velocity ε (q (σ n)) (p' (σ n)) z - velocity ε (q₁ (σ n)) (p₁ (σ n)) z) y‖ < η := by
    intro j
    have u : ∀ {F : ℕ → V → V} {G : V → V}, TendstoLocallySmoothly F G →
        ∀ᶠ n in atTop, ∀ y ∈ Metric.closedBall (0 : V) R', dist (iteratedFDeriv ℝ j G y) (iteratedFDeriv ℝ j (F n) y) < η / 4 := fun h =>
      Metric.tendstoUniformlyOn_iff.1
        (tendstoLocallyUniformly_iff_forall_isCompact.1 (h j) _ (isCompact_closedBall _ _)) _ (by positivity)
    filter_upwards [u A.1, u A.2, u B.1, u B.2] with n h1 h2 h3 h4 y hy
    have hy' : y ∈ Metric.closedBall (0 : V) R' := by simpa using hy
    have c1 := contDiff_condMean_of ε (q := q (σ n)) (.inl (gm _ (hp' (σ n)))) j
    have c2 := contDiff_condMean_of ε (q := q (σ n)) (.inr rfl) j
    have c3 := contDiff_condMean_of ε (q := q₁ (σ n)) (.inl (gm _ (hp₁ (σ n)))) j
    have c4 := contDiff_condMean_of ε (q := q₁ (σ n)) (.inr rfl) j
    have e : iteratedFDeriv ℝ j (fun z => velocity ε (q (σ n)) (p' (σ n)) z - velocity ε (q₁ (σ n)) (p₁ (σ n)) z) y =
        (iteratedFDeriv ℝ j (condMean ε (q (σ n)) (p' (σ n))) y - iteratedFDeriv ℝ j (condMean ε (q (σ n)) (q (σ n))) y) -
          (iteratedFDeriv ℝ j (condMean ε (q₁ (σ n)) (p₁ (σ n))) y - iteratedFDeriv ℝ j (condMean ε (q₁ (σ n)) (q₁ (σ n))) y) := by
      have e0 : (fun z => velocity ε (q (σ n)) (p' (σ n)) z - velocity ε (q₁ (σ n)) (p₁ (σ n)) z) =
        (condMean ε (q (σ n)) (p' (σ n)) - condMean ε (q (σ n)) (q (σ n))) -
          (condMean ε (q₁ (σ n)) (p₁ (σ n)) - condMean ε (q₁ (σ n)) (q₁ (σ n))) := rfl
      have d1 : ContDiff ℝ j (condMean ε (q (σ n)) (p' (σ n)) - condMean ε (q (σ n)) (q (σ n))) := c1.sub c2
      have d2 : ContDiff ℝ j (condMean ε (q₁ (σ n)) (p₁ (σ n)) - condMean ε (q₁ (σ n)) (q₁ (σ n))) := c3.sub c4
      rw [e0, iteratedFDeriv_sub_apply d1.contDiffAt d2.contDiffAt,
        iteratedFDeriv_sub_apply c1.contDiffAt c2.contDiffAt, iteratedFDeriv_sub_apply c3.contDiffAt c4.contDiffAt]
    rw [e]
    have k1 := h1 y hy'; have k2 := h2 y hy'; have k3 := h3 y hy'; have k4 := h4 y hy'
    rw [dist_comm, dist_eq_norm] at k1 k4
    rw [dist_eq_norm] at k2 k3
    set G₁ := iteratedFDeriv ℝ j (condMean ε s t) y
    set G₂ := iteratedFDeriv ℝ j (condMean ε s s) y
    refine lt_of_le_of_lt (b := ‖iteratedFDeriv ℝ j (condMean ε (q (σ n)) (p' (σ n))) y - G₁‖ +
      ‖G₂ - iteratedFDeriv ℝ j (condMean ε (q (σ n)) (q (σ n))) y‖ + ‖G₁ - iteratedFDeriv ℝ j (condMean ε (q₁ (σ n)) (p₁ (σ n))) y‖ +
      ‖iteratedFDeriv ℝ j (condMean ε (q₁ (σ n)) (q₁ (σ n))) y - G₂‖) ?_ (by linarith)
    refine le_trans (le_of_eq ?_) norm_add₄_le
    congr 1; abel
  obtain ⟨n, h0, h1⟩ := ((key 0).and (key 1)).exists
  have g0 := h0 _ (hx (σ n))
  have g1 := h1 _ (hx (σ n))
  rw [norm_iteratedFDeriv_zero] at g0
  rw [norm_iteratedFDeriv_one] at g1
  have d1 : Differentiable ℝ (velocity ε (q (σ n)) (p' (σ n))) :=
    ((contDiff_condMean_of ε (.inl (gm _ (hp' (σ n)))) 1).sub (contDiff_condMean_of ε (.inr rfl) 1)).differentiable (by norm_num)
  have d2 : Differentiable ℝ (velocity ε (q₁ (σ n)) (p₁ (σ n))) :=
    ((contDiff_condMean_of ε (.inl (gm _ (hp₁ (σ n)))) 1).sub (contDiff_condMean_of ε (.inr rfl) 1)).differentiable (by norm_num)
  rw [fderiv_fun_sub (d1 _) (d2 _)] at g1
  exact absurd (hbad (σ n) g0.le) (not_lt.2 g1.le)

/-- the weak limits agree when the sources differ on a set of small probability -/
theorem tendsto_weak_of_ne_small {θ : ℕ → ℝ} {q q₁ : ℕ → PTwo V} {s : PTwo V} (hθ : Tendsto θ atTop (𝓝 0))
    (h : ∀ n, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X X₁ : Ω → V),
      HasLaw X (q n).meas P ∧ HasLaw X₁ (q₁ n).meas P ∧ P.real {w | X w ≠ X₁ w} = θ n)
    (hs : Tendsto q₁ atTop (𝓝 s)) : Tendsto (fun n => (q n : ProbabilityMeasure V)) atTop (𝓝 s) := by
  have hw : Continuous fun q : PTwo V => (q : ProbabilityMeasure V) := WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ((hw.tendsto s).comp hs)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  have h2 : Tendsto (fun n => 2 * ‖f‖ * θ n) atTop (𝓝 0) := by simpa using hθ.const_mul (2 * ‖f‖)
  refine tendsto_of_tendsto_of_dist (h1 f) (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2)
  obtain ⟨Ω, _, P, _, X, X₁, hX, hX₁, he⟩ := h n
  have i1 : ∫ x, f x ∂(q n).meas = ∫ w, f (X w) ∂P := (hX.integral_comp f.continuous.aestronglyMeasurable).symm
  have i2 : ∫ x, f x ∂(q₁ n).meas = ∫ w, f (X₁ w) ∂P := (hX₁.integral_comp f.continuous.aestronglyMeasurable).symm
  have j1 : Integrable (fun w => f (X w)) P := (f.integrable (P.map X)).comp_aemeasurable hX.aemeasurable
  have j2 : Integrable (fun w => f (X₁ w)) P := (f.integrable (P.map X₁)).comp_aemeasurable hX₁.aemeasurable
  change dist (∫ x, f x ∂(q₁ n).meas) (∫ x, f x ∂(q n).meas) ≤ _
  rw [i1, i2, dist_eq_norm, ← integral_sub j2 j1, ← he,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {w | X w ≠ X₁ w}) fun w hw => by
      rw [not_not.1 hw, sub_self]]
  refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun w _ => ?_
  calc _ ≤ ‖f (X₁ w)‖ + ‖f (X w)‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
    _ = _ := by ring

theorem velocity_trim (ε : Coeff) {a : ℝ} (ha : 0 < a) (C : ℝ≥0) (R R' : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ q q₁ p' p₁ : PTwo V,
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p'.meas ≤ C →
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p₁.meas ≤ C →
      ((∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X X₁ : Ω → V),
          HasLaw X q.meas P ∧ HasLaw X₁ q₁.meas P ∧ (∀ᵐ w ∂P, ‖X₁ w‖ ≤ R) ∧
            P.real {w | X w ≠ X₁ w} + dist p' p₁ ≤ δ) ∨
        ((∀ᵐ x ∂q.meas, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂q₁.meas, ‖x‖ ≤ R) ∧ dist q q₁ + dist p' p₁ ≤ δ)) →
      ∀ x, ‖x‖ ≤ R' → ‖velocity ε q p' x - velocity ε q₁ p₁ x‖ ≤ η ∧
        ‖fderiv ℝ (velocity ε q p') x - fderiv ℝ (velocity ε q₁ p₁) x‖ ≤ η := by
  obtain ⟨δ₁, h1, H1⟩ := velocity_trim_aux (V := V) ε ha C R R' hη
    (fun θ q q₁ => ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X X₁ : Ω → V),
      HasLaw X q.meas P ∧ HasLaw X₁ q₁.meas P ∧ (∀ᵐ w ∂P, ‖X₁ w‖ ≤ R) ∧ P.real {w | X w ≠ X₁ w} = θ)
    (by rintro _ _ _ ⟨Ω, _, P, _, X, X₁, -, -, -, rfl⟩; exact measureReal_nonneg)
    (by
      rintro _ _ q₁ ⟨Ω, _, P, _, X, X₁, -, hX₁, hR, -⟩
      rw [← hX₁.map_eq]
      exact (ae_map_iff hX₁.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 hR)
    (fun θ q q₁ s hθ hS hs => tendsto_weak_of_ne_small hθ (fun n => by
      obtain ⟨Ω, i, P, j, X, X₁, a, b, -, d⟩ := hS n
      exact ⟨Ω, i, P, j, X, X₁, a, b, d⟩) hs)
  obtain ⟨δ₂, h2, H2⟩ := velocity_trim_aux (V := V) ε ha C R R' hη
    (fun θ q q₁ => (∀ᵐ x ∂q₁.meas, ‖x‖ ≤ R) ∧ dist q q₁ = θ)
    (by rintro _ _ _ ⟨-, rfl⟩; exact dist_nonneg) (fun _ _ _ h => h.1)
    (fun θ q q₁ s hθ hS hs => by
      have h3 : Tendsto q atTop (𝓝 s) := tendsto_of_tendsto_of_dist hs (by simpa only [dist_comm, (hS _).2] using hθ)
      exact ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto s).comp h3)
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun q q₁ p' p₁ hp' hp₁ h => ?_⟩
  rcases h with ⟨Ω, i, P, j, X, X₁, a1, a2, a3, a4⟩ | ⟨-, b2, b3⟩
  · exact H1 _ q q₁ p' p₁ hp' hp₁ ⟨Ω, i, P, j, X, X₁, a1, a2, a3, rfl⟩ (a4.trans (min_le_left _ _))
  · exact H2 _ q q₁ p' p₁ hp' hp₁ ⟨b2, rfl⟩ (b3.trans (min_le_right _ _))

end SGF
