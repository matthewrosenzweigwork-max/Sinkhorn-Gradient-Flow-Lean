module
public import SinkhornGradientFlow.Flow.CharacteristicMap
public import SinkhornGradientFlow.Flow.Wellposed
public import SinkhornGradientFlow.Empirical.ConditionalGrowth
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-! # The characteristic map of the flow and its Jacobian

(jac) and lines 3079–3110 of the manuscript: the velocity has linear growth, its characteristic maps `Φ_t` are `C¹`
diffeomorphisms, `det DΦ_t` is the exponential of the integrated divergence, `X_t = Φ_t(X_0)` almost surely, and
`q_t` is the image of `q_0` under `Φ_t`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PTwo V}

/-- (lineargrowth): the velocity has linear growth, uniformly on compact families of laws and coefficients -/
theorem exists_norm_velocity_le {S : Type*} [TopologicalSpace S] {ε : S → Coeff} (hε : Continuous ε) {q : S → PTwo V}
    (hq : Continuous q) (hp : HasGaussianMoment p.meas) {K : Set S} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ t ∈ K, ∀ x, ‖velocity (ε t) (q t) p x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨a, ha, hi⟩ := hp
  have hM : ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p.meas ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 hi
  have hp : HasGaussianMoment p.meas := ⟨a, ha, hi⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  have hεc : Continuous fun t => (ε t).1 := continuous_subtypeVal.comp hε
  obtain ⟨t₀, -, h0⟩ := hK.exists_isMinOn hne hεc.continuousOn
  obtain ⟨t₁, -, h1⟩ := hK.exists_isMaxOn hne hεc.continuousOn
  have ht : IsTightMeasureSet ((fun q : PTwo V => q.meas) '' (q '' K)) := by
    have h2 := WassersteinSpace.isTightMeasureSet_of_isCompact_closure (p := 2) (S := q '' K)
      (by rw [(hK.image hq).isClosed.closure_eq]; exact hK.image hq)
    refine h2.subset ?_
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  obtain ⟨C, hC⟩ := exists_rowLaw_moment_le ht ha hM (e₀ := (ε t₀).1) (e₁ := (ε t₁).1) (ε t₀).2 1
  refine ⟨2 * C, fun t htK x => ?_⟩
  obtain ⟨h5, h6⟩ := hC (ε t) ⟨h0 htK, h1 htK⟩ (q t) ⟨t, htK, rfl⟩
  have hb {ν : PTwo V} (hν : HasGaussianMoment ν.meas ∨ ν = q t)
      (h : ∀ f g, IsDualPair (ε t) (q t) ν f g → ∀ x, Integrable (fun y => ‖y‖ ^ 1) (rowLaw (ε t) ν g x) ∧
        ∫ y, ‖y‖ ^ 1 ∂(rowLaw (ε t) ν g x) ≤ C * (1 + ‖x‖ ^ 1)) : ‖condMean (ε t) (q t) ν x‖ ≤ C * (1 + ‖x‖) := by
    obtain ⟨f, g, hd⟩ := exists_isDualPair (ε t) (q t) ν
    rw [hd.condMean_eq]
    simpa only [pow_one] using (norm_integral_le_integral_norm _).trans (by simpa only [pow_one] using (h f g hd x).2)
  have h7 := hb (Or.inl hp) (h5 p le_rfl)
  have h8 := hb (Or.inr rfl) h6
  rw [velocity]
  linarith [norm_sub_le (condMean (ε t) (q t) p x) (condMean (ε t) (q t) (q t) x)]

/-- the labels follow the characteristics: `X_t = Φ_t(X_0)` almost surely -/
theorem IsCharacteristicCurve.ae_eq_characteristicMap {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas)
    {q : ℝ → PTwo V} {X : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve ε p X) (hXq : ∀ t ≥ 0, q t = lawOf (X t))
    {Φ : ℝ → V → V} (hΦ : ∀ T ≥ 0, ∀ y : ℝ → V,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (velocity (ε t) (q t) p (y t)) (Icc 0 T) t) → ∀ t ∈ Icc 0 T, y t = Φ t (y 0))
    {t : ℝ} (ht : 0 ≤ t) : X t =ᵐ[P] fun w => Φ t (X 0 w) := by
  obtain ⟨Y, y1, y2, y3⟩ := hX.exists_isPath_version hε hp t
  filter_upwards [y1 t ⟨ht, le_rfl⟩, y3] with w w1 w2
  rw [w1, hΦ t ht (Y w) (fun s hs => ?_) t ⟨ht, le_rfl⟩, y2]
  rw [hXq s hs.1, ← curveField_of_nonneg ε p X hs.1]
  exact w2.hasDerivWithinAt (hX.continuous_curveField hε hp) hs

/-- **the characteristic flow** (lines 3079–3110) of a characteristic solution `q` of (flow). The velocity has linear
growth; the maps `Φ_t` solve the characteristic equation, every solution of this equation on an interval `[0,T]` is
one of the curves `t ↦ Φ_t(x)`, each `Φ_t` is a `C¹` diffeomorphism, its derivative solves the variational equation,
**(jac)** holds, `X_t = Φ_t(X_0)` almost surely for every characteristic curve with these laws, `q_t = (Φ_t)_# q_0`,
and `q_t` has a density if `q_0` has one. -/
theorem characteristic_flow.{u} {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V}
    (hq : IsFlow ε p q) :
    (∀ T, ∃ C, ∀ t ∈ Icc 0 T, ∀ x, ‖velocity (ε t) (q t) p x‖ ≤ C * (1 + ‖x‖)) ∧
    ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => Φ s x) (velocity (ε t) (q t) p (Φ t x)) (Ici 0) t) ∧
      (∀ T ≥ 0, ∀ y : ℝ → V, (∀ t ∈ Icc 0 T, HasDerivWithinAt y (velocity (ε t) (q t) p (y t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, y t = Φ t (y 0)) ∧
      ContDiffOn ℝ 1 (Function.uncurry Φ) (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (Φ t) ∧ ∃ Ψ : V → V, ContDiff ℝ 1 Ψ ∧ Function.LeftInverse Ψ (Φ t) ∧
        Function.RightInverse Ψ (Φ t)) ∧
      (∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => fderiv ℝ (Φ s) x)
        (fderiv ℝ (velocity (ε t) (q t) p) (Φ t x) ∘L fderiv ℝ (Φ t) x) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ x, (fderiv ℝ (Φ t) x).det =
        Real.exp (∫ s in (0 : ℝ)..t, divergence (velocity (ε s) (q s) p) (Φ s x))) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Lp V 2 P),
        IsCharacteristicCurve ε p X → (∀ t ≥ 0, q t = lawOf (X t)) → ∀ t ≥ 0, X t =ᵐ[P] fun w => Φ t (X 0 w)) ∧
      (∀ t ≥ 0, (q t).meas = (q 0).meas.map (Φ t)) ∧
      ((q 0).meas ≪ volume → ∀ t ≥ 0, (q t).meas ≪ volume) := by
  have hq' := hq
  obtain ⟨Ω₀, _, P₀, _, X₀, hX₀, hqX⟩ := hq
  have hm : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  have hqc : Continuous fun t : ℝ => q (max t 0) := by
    simp only [hqX _ (le_max_right _ _)]; exact hX₀.continuous_lawOf_max
  set v : ℝ → V → V := fun t => velocity (ε (max t 0)) (q (max t 0)) p with hvdef
  have hv : Continuous (Function.uncurry v) := continuous_uncurry_velocity (hε.comp hm) hqc hp
  have hvd (t) : Differentiable ℝ (v t) := differentiable_velocity _ _ hp
  have hvdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2 := continuous_fderiv_velocity (hε.comp hm) hqc hp
  have hvg (T : ℝ) : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ x, ‖v t x‖ ≤ C * (1 + ‖x‖) :=
    exists_norm_velocity_le (hε.comp hm) hqc hp isCompact_Icc
  have hvq {t : ℝ} (ht : 0 ≤ t) : v t = velocity (ε t) (q t) p := by simp only [hvdef, max_eq_left ht]
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_characteristicMap hv hvd hvdc hvg
  have hC1 (s t : ℝ) : ContDiff ℝ 1 (Φ s t) :=
    h5.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) : ContDiff ℝ 1 fun x : V => (s, x, t))
  have huniq : ∀ T ≥ 0, ∀ y : ℝ → V,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (velocity (ε t) (q t) p (y t)) (Icc 0 T) t) → ∀ t ∈ Icc 0 T, y t = Φ 0 t (y 0) :=
    fun T hT y hy t ht => h4 (Icc 0 T) ordConnected_Icc y (fun s hs => by rw [hvq hs.1]; exact hy s hs) 0 ⟨le_rfl, hT⟩ t ht
  have hmap (t : ℝ) (ht : 0 ≤ t) : (q t).meas = (q 0).meas.map (Φ 0 t) := by
    rw [hqX t ht, hqX 0 le_rfl, lawOf_meas, lawOf_meas,
      Measure.map_map (hC1 0 t).continuous.measurable (Lp.stronglyMeasurable (X₀ 0)).measurable]
    exact Measure.map_congr (hX₀.ae_eq_characteristicMap hε hp hqX huniq ht)
  refine ⟨fun T => ?_, Φ 0, h1 0, fun t ht x => ?_, huniq, ?_, fun t ht => ⟨hC1 0 t, Φ t 0, hC1 t 0,
    fun x => ?_, fun x => ?_⟩, fun t ht x => ?_, fun t ht x => ?_,
    fun Ω _ P _ X hX hXq t ht => hX.ae_eq_characteristicMap hε hp hXq huniq ht, hmap, fun h0 t ht =>
      hq'.absolutelyContinuous hε hp h0 ht⟩
  · obtain ⟨C, hC⟩ := hvg T
    refine ⟨C, fun t ht x => ?_⟩
    rw [← hvq ht.1]
    exact hC t ⟨by linarith [ht.1, ht.2], ht.2⟩ x
  · rw [← hvq ht]; exact (h2 0 t x).hasDerivWithinAt
  · exact (h5.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst) :
      ContDiff ℝ 1 fun z : ℝ × V => ((0 : ℝ), z.2, z.1))).contDiffOn
  · rw [h3, h1]
  · rw [h3, h1]
  · rw [← hvq ht]; exact (h6 0 t x).hasDerivWithinAt
  · rw [h7]
    refine congrArg Real.exp (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht] at hs
    simp only [hvq hs.1]

end SGF
