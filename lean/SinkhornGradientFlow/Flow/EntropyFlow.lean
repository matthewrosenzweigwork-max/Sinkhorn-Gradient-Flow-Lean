module
public import SinkhornGradientFlow.Flow.CharacteristicFlow
public import SinkhornGradientFlow.Flow.Averaged
public import SinkhornGradientFlow.Flow.MeanDivergence
public import TauCeti.MeasureTheory.Function.Jacobian

/-! # The entropy along the flow

(ent-flow), manuscript lines 4338–4364: the logarithm of the density along a characteristic changes by the integrated
divergence of the velocity, and the negative differential entropy `H` satisfies
`H(q_T) - H(q_0) = -∫₀ᵀ ∫ div V_t dq_t dt`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {p : PTwo V}

/-- `log q(x)`, the logarithm of the density of `q` -/
def logDensity (q : Measure V) (x : V) : ℝ := Real.log (q.rnDeriv volume x).toReal

/-- `H(q) = ∫ q(x) log q(x) dx`, the negative of the differential entropy (line 4344) -/
def negEntropy (q : Measure V) : ℝ := ∫ x, (q.rnDeriv volume x).toReal * logDensity q x

theorem negEntropy_eq {q : Measure V} [IsProbabilityMeasure q] (hq : q ≪ volume) :
    negEntropy q = ∫ x, logDensity q x ∂q := by
  rw [negEntropy]
  exact integral_rnDeriv_smul hq

theorem measurable_logDensity (q : Measure V) : Measurable (logDensity q) :=
  (q.measurable_rnDeriv volume).ennreal_toReal.log

/-- the divergence of the velocity is integrable, with a bound by second moments -/
theorem integral_abs_divergence_velocity_le (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) :
    ε.1 * ∫ x, |divergence (velocity ε q p) x| ∂q.meas ≤ ∫ y, ‖y‖ ^ 2 ∂p.meas + ∫ x, ‖x‖ ^ 2 ∂q.meas := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε q q
  obtain ⟨i1, e1⟩ := integral_divergence_condMean ε (q := q) (Or.inl hp)
  obtain ⟨i2, e2⟩ := integral_divergence_condMean ε (q := q) (ν := q) (Or.inr rfl)
  have h1 : ∫ x, |divergence (velocity ε q p) x| ∂q.meas ≤
      ∫ x, divergence (condMean ε q p) x ∂q.meas + ∫ x, divergence (condMean ε q q) x ∂q.meas := by
    rw [← integral_add i1 i2]
    refine integral_mono (integral_divergence_velocity ε q hp).1.abs (i1.add i2) fun x => ?_
    rw [divergence_velocity ε q hp x]
    have a1 := h.divergence_condMean_nonneg (Or.inl hp) x
    have a2 := h'.divergence_condMean_nonneg (Or.inr rfl) x
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := mul_le_mul_of_nonneg_left h1 ε.2.le
  have h3 : 0 ≤ ∫ x, ‖condMean ε q p x‖ ^ 2 ∂q.meas := integral_nonneg fun _ => by positivity
  have h4 : 0 ≤ ∫ x, ‖condMean ε q q x‖ ^ 2 ∂q.meas := integral_nonneg fun _ => by positivity
  rw [mul_add, e1, e2] at h2
  linarith

/-- change of variables in the logarithm of a density -/
theorem ae_logDensity_map {q : Measure V} [IsProbabilityMeasure q] (hq : q ≪ volume) {Φ Ψ : V → V}
    (hΦ : ContDiff ℝ 1 Φ) (hΨ : Continuous Ψ) (h1 : Function.LeftInverse Ψ Φ) (h2 : Function.RightInverse Ψ Φ)
    {L : V → ℝ} (hL : Measurable L) (hdet : ∀ x, (fderiv ℝ Φ x).det = Real.exp (L x)) :
    ∀ᵐ x ∂q, logDensity (q.map Φ) (Φ x) = logDensity q x - L x := by
  set ρ := q.rnDeriv volume with hρ
  have hρm : Measurable ρ := q.measurable_rnDeriv volume
  have hqρ : q = volume.withDensity ρ := (Measure.withDensity_rnDeriv_eq q volume hq).symm
  set σ : V → ℝ≥0∞ := fun y => ρ (Ψ y) * ENNReal.ofReal (Real.exp (-L (Ψ y))) with hσ
  have hσm : Measurable σ := (hρm.comp hΨ.measurable).mul
    ((hL.comp hΨ.measurable).neg.exp.ennreal_ofReal)
  have hmap : q.map Φ = volume.withDensity σ := by
    conv_lhs => rw [hqρ]
    refine (hΦ.differentiable one_ne_zero).map_withDensity_eq_withDensity volume ⟨h1.injective, h2.surjective⟩ fun x => ?_
    simp only [hσ]
    rw [h1 x, hdet, abs_of_pos (Real.exp_pos _), mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  have h3 : ∀ᵐ y ∂(q.map Φ), (q.map Φ).rnDeriv volume y = σ y := by
    have : (q.map Φ) ≪ volume := by rw [hmap]; exact withDensity_absolutelyContinuous _ _
    refine this ?_
    rw [hmap]
    exact Measure.rnDeriv_withDensity volume hσm
  have h4 := ae_of_ae_map hΦ.continuous.measurable.aemeasurable h3
  have h5 : ∀ᵐ x ∂q, 0 < ρ x := by
    rw [hρ]; exact Measure.rnDeriv_pos hq
  have h6 : ∀ᵐ x ∂q, ρ x < ⊤ := hq (Measure.rnDeriv_lt_top q volume)
  filter_upwards [h4, h5, h6] with x w4 w5 w6
  rw [logDensity, w4, logDensity]
  simp only [hσ]
  rw [h1 x, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (ENNReal.toReal_pos w5.ne' w6.ne).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **(ent-flow)** for an initial law with integrable logarithm of the density. Here `Φ_t` is the characteristic map -/
theorem IsFlow.entropy {ε : ℝ → Coeff} (hε : Continuous ε) (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo V}
    (hq : IsFlow ε p q) (h0 : (q 0).meas ≪ volume) (hL : Integrable (logDensity (q 0).meas) (q 0).meas)
    {Φ : ℝ → V → V} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => Φ s x) (velocity (ε t) (q t) p (Φ t x)) (Ici 0) t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ᵐ x ∂(q 0).meas, logDensity (q T).meas (Φ T x) = logDensity (q 0).meas x -
      ∫ t in (0 : ℝ)..T, divergence (velocity (ε t) (q t) p) (Φ t x)) ∧
    Integrable (logDensity (q T).meas) (q T).meas ∧
    IntervalIntegrable (fun t => ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas) volume 0 T ∧
    negEntropy (q T).meas - negEntropy (q 0).meas =
      -∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas := by
  obtain ⟨-, Φ', h1, h2, h3, h4, h5, -, h7, -, h9, h10⟩ := characteristic_flow.{0} hε hp hq
  have hΦe (t : ℝ) (ht : 0 ≤ t) : Φ t = Φ' t := funext fun x => by
    rw [h3 t ht (fun s => Φ s x) (fun s hs => (hΦ s hs.1 x).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩, hΦ0]
  -- a jointly continuous integrand
  have hqc : Continuous fun t : ℝ => q (max t 0) := by
    obtain ⟨Ω₀, _, P₀, _, X₀, hX₀, hqX⟩ := hq
    simp only [hqX _ (le_max_right _ _)]; exact hX₀.continuous_lawOf_max
  have hm : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  set G : ℝ → V → ℝ := fun t x => divergence (velocity (ε (max t 0)) (q (max t 0)) p) (Φ' (max t 0) x) with hG
  have hΦc : Continuous fun z : ℝ × V => Φ' (max z.1 0) z.2 :=
    h4.continuousOn.comp_continuous ((hm.comp continuous_fst).prodMk continuous_snd) fun z =>
      ⟨le_max_right _ _, mem_univ _⟩
  have hdc : Continuous fun z : ℝ × V => divergence (velocity (ε (max z.1 0)) (q (max z.1 0)) p) z.2 :=
    continuous_divergence (v := fun t : ℝ => velocity (ε (max t 0)) (q (max t 0)) p)
      (continuous_fderiv_velocity (ε := fun t : ℝ => ε (max t 0)) (hε.comp hm) hqc hp)
  have hGc : Continuous (Function.uncurry G) := hdc.comp (continuous_fst.prodMk hΦc)
  have hGt {t : ℝ} (ht : 0 ≤ t) (x : V) : G t x = divergence (velocity (ε t) (q t) p) (Φ' t x) := by
    simp only [hG, max_eq_left ht]
  have hint {t : ℝ} (ht : 0 ≤ t) (F : V → ℝ) (hF : AEStronglyMeasurable F (q t).meas) :
      ∫ x, F x ∂(q t).meas = ∫ x, F (Φ' t x) ∂(q 0).meas := by
    rw [h9 t ht] at hF ⊢
    exact integral_map (h5 t ht).1.continuous.measurable.aemeasurable hF
  have hdm (t : ℝ) (ht : 0 ≤ t) : Continuous (divergence (velocity (ε t) (q t) p)) := by
    have := hdc.comp (continuous_const.prodMk continuous_id : Continuous fun x : V => (t, x))
    simpa only [Function.comp_def, max_eq_left ht] using this
  -- integrability on `[0,T] × V`
  set M : ℝ → ℝ := fun t => (ε (max t 0)).1⁻¹ * (∫ y, ‖y‖ ^ 2 ∂p.meas + ∫ x, ‖x‖ ^ 2 ∂(q (max t 0)).meas) with hM
  have hMc : Continuous M := ((continuous_subtypeVal.comp (hε.comp hm)).inv₀ fun t => (ε (max t 0)).2.ne').mul
    (continuous_const.add (continuous_integral_norm_sq.comp hqc))
  have hbd {t : ℝ} (ht : 0 ≤ t) : ∫ x, |G t x| ∂(q 0).meas ≤ M t := by
    have h11 := integral_abs_divergence_velocity_le (ε t) (q t) hp
    rw [hint ht _ (hdm t ht).abs.aestronglyMeasurable] at h11
    simp only [hM, max_eq_left ht, hGt ht]
    rwa [le_inv_mul_iff₀ (ε t).2]
  have hGi {t : ℝ} (ht : 0 ≤ t) : Integrable (G t) (q 0).meas := by
    have h11 := (integral_divergence_velocity (ε t) (q t) hp).1
    rw [h9 t ht] at h11
    have h12 := h11.comp_measurable (h5 t ht).1.continuous.measurable
    exact h12.congr (ae_of_all _ fun x => (hGt ht x).symm)
  have hprod : Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 T)).prod (q 0).meas) := by
    refine (integrable_prod_iff hGc.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hGi ht.1.le
    · refine Integrable.mono' (g := M) (hMc.integrableOn_Ioc) ?_ ?_
      · exact (hGc.norm.stronglyMeasurable.integral_prod_right (ν := (q 0).meas)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hbd ht.1.le
  set L : V → ℝ := fun x => ∫ t in Ioc 0 T, G t x with hLdef
  have hLe (x : V) : ∫ t in (0 : ℝ)..T, divergence (velocity (ε t) (q t) p) (Φ' t x) = L x := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => (hGt ht.1.le x).symm
  have hLm : Measurable L :=
    (hGc.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 T))).measurable
  have hLi : Integrable L (q 0).meas := hprod.integral_prod_right
  -- the logarithm of the density
  obtain ⟨hC1, Ψ, hΨ1, hΨ2, hΨ3⟩ := h5 T hT
  have hlog := ae_logDensity_map h0 hC1 hΨ1.continuous hΨ2 hΨ3 hLm fun x => by rw [h7 T hT, hLe]
  rw [← h9 T hT] at hlog
  have hqT := h10 h0 T hT
  have hLT : Integrable (logDensity (q T).meas) (q T).meas := by
    have h11 : Integrable (fun x => logDensity (q T).meas (Φ' T x)) (q 0).meas :=
      (hL.sub hLi).congr (hlog.mono fun x hx => hx.symm)
    have h12 := (integrable_map_measure (μ := (q 0).meas) (f := Φ' T) (g := logDensity (q T).meas)
      (measurable_logDensity _).aestronglyMeasurable hC1.continuous.measurable.aemeasurable).2 h11
    rwa [← h9 T hT] at h12
  have hII : IntegrableOn (fun t => ∫ x, divergence (velocity (ε t) (q t) p) x ∂(q t).meas) (Ioc 0 T) := by
    refine hprod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hint ht.1.le _ (hdm t ht.1.le).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x => hGt ht.1.le x)
  refine ⟨?_, hLT, (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hII, ?_⟩
  · filter_upwards [hlog] with x hx
    rw [hΦe T hT, hx, ← hLe x]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    simp only [hΦe t ht.1]
  · rw [negEntropy_eq hqT, negEntropy_eq h0, hint hT _ (measurable_logDensity _).aestronglyMeasurable,
      integral_congr_ae hlog, integral_sub hL hLi, sub_sub_cancel_left, intervalIntegral.integral_of_le hT]
    congr 1
    simp only [hLdef]
    rw [← integral_integral_swap hprod]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hint ht.1.le _ (hdm t ht.1.le).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x => hGt ht.1.le x)

end SGF
