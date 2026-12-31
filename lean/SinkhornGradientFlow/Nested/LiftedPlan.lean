module
public import SinkhornGradientFlow.Nested.PlanGain
import SinkhornGradientFlow.Nested.DisplacedPlan
import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-! # The optimal plan of the displaced marginals, lifted to the labels

Manuscript, l. 5279–5303: the lifted plan `π_δ` maximizes `𝒥_δ`, and `𝒥_δ(π_δ) - 𝒥_δ(π') = KL(π' | π_δ)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory SGF.Lin
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {m L : ℝ} {ε : Coeff} {p : PTwo V} {H J : V → V}

/-- a plan of the form `e^{F - a(X) - b(Y)} π` maximizes `∫ F dϖ - KL(ϖ | π)`, and the defect is a relative entropy -/
theorem gain_of_tilt {F : V × V → ℝ} (hF : ∀ ϖ : Measure (V × V), IsCoupling ϖ p.meas p.meas → Integrable F ϖ) {a b : V → ℝ} (ha : Integrable a p.meas) (hb : Integrable b p.meas)
    (mG : Measurable fun z : V × V => F z - a z.1 - b z.2) {ϖ₀ : Measure (V × V)} (h₀ : IsCoupling ϖ₀ p.meas p.meas)
    (e : ϖ₀ = (optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (Real.exp (F z - a z.1 - b z.2))) :
    klDiv ϖ₀ (optimalPlan ε p p) ≠ ⊤ ∧ (∫ z, F z ∂ϖ₀) - (klDiv ϖ₀ (optimalPlan ε p p)).toReal = ∫ x, a x ∂p.meas + ∫ x, b x ∂p.meas ∧
    ∀ ϖ, IsCoupling ϖ p.meas p.meas → klDiv ϖ (optimalPlan ε p p) ≠ ⊤ → klDiv ϖ ϖ₀ ≠ ⊤ ∧
      ((∫ z, F z ∂ϖ₀) - (klDiv ϖ₀ (optimalPlan ε p p)).toReal) - ((∫ z, F z ∂ϖ) - (klDiv ϖ (optimalPlan ε p p)).toReal) = (klDiv ϖ ϖ₀).toReal := by
  have := h₀.isProbabilityMeasure
  obtain ⟨G, hG⟩ : ∃ G : V × V → ℝ, G = fun z => F z - a z.1 - b z.2 := ⟨_, rfl⟩
  rw [← hG] at mG
  have e' : ϖ₀ = (optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (Real.exp (G z)) := by rw [e, hG]
  have l1 : ∫⁻ z, ENNReal.ofReal (Real.exp (G z)) ∂optimalPlan ε p p = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← e']; exact measure_univ
  have ie : Integrable (fun z => Real.exp (G z)) (optimalPlan ε p p) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun z => (Real.exp_pos _).le)).1 (by rw [l1]; exact ENNReal.one_ne_top)
  have i1 : ∫ z, Real.exp (G z) ∂optimalPlan ε p p = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (Real.exp_pos _).le) ie.1, l1, ENNReal.toReal_one]
  have et : ϖ₀ = (optimalPlan ε p p).tilted G := by rw [e', Measure.tilted, i1]; simp only [div_one]
  have iG {ϖ : Measure (V × V)} (h : IsCoupling ϖ p.meas p.meas) : Integrable G ϖ ∧ ∫ z, G z ∂ϖ = ∫ z, F z ∂ϖ - ∫ x, a x ∂p.meas - ∫ x, b x ∂p.meas := by
    have j1 := hF ϖ h
    have j2 := h.integrable_comp_fst ha
    have j3 := h.integrable_comp_snd hb
    rw [hG, ← h.integral_comp_fst ha.1, ← h.integral_comp_snd hb.1]
    refine ⟨(j1.sub j2).sub j3, ?_⟩
    rw [← integral_sub j1 j2]
    exact integral_sub (j1.sub j2) j3
  have k0 : klDiv ϖ₀ (optimalPlan ε p p) ≠ ⊤ := by
    rw [et]; exact klDiv_tilted_left_ne_top (et ▸ (iG h₀).1)
  have key (ϖ : Measure (V × V)) (h : IsCoupling ϖ p.meas p.meas) (hk : klDiv ϖ (optimalPlan ε p p) ≠ ⊤) : klDiv ϖ ϖ₀ ≠ ⊤ ∧
      (klDiv ϖ ϖ₀).toReal = (klDiv ϖ (optimalPlan ε p p)).toReal - (∫ z, F z ∂ϖ - ∫ x, a x ∂p.meas - ∫ x, b x ∂p.meas) := by
    have := h.isProbabilityMeasure
    rw [et]
    refine ⟨klDiv_tilted_right_ne_top (iG h).1 ie hk, ?_⟩
    rw [toReal_klDiv_tilted_right (iG h).1 ie hk, i1, Real.log_one, add_zero, (iG h).2]
  have k1 := (key ϖ₀ h₀ k0).2
  rw [klDiv_self, ENNReal.toReal_zero] at k1
  refine ⟨k0, by linarith, fun ϖ h hk => ?_⟩
  obtain ⟨h1, h2⟩ := key ϖ h hk
  exact ⟨h1, by rw [h2]; linarith⟩

theorem withDensity_map_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {Φ : α → β} (hΦ : Measurable Φ) {h : β → ℝ≥0∞} (hh : Measurable h) :
    (μ.map Φ).withDensity h = (μ.withDensity fun x => h (Φ x)).map Φ := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), setLIntegral_map hs hh hΦ]

/-- the plan `π_δ` for one value of `δ` -/
theorem exists_lifted (hG : HasGaussianMoment p.meas) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    {δ : ℝ} (hφ : MeasurableEmbedding fun x => x + δ • H x) (hψ : MeasurableEmbedding fun x => x + δ • J x) :
    ∃ ϖ₀ : Measure (V × V), (∀ q ν : PTwo V, q.meas = p.meas.map (fun x => x + δ • H x) → ν.meas = p.meas.map (fun y => y + δ • J y) →
        ϖ₀.map (fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν ∧
        payoff ε q ν - payoff ε p p = ε.1 * planGain ε p H J δ ϖ₀) ∧
      IsCoupling ϖ₀ p.meas p.meas ∧ klDiv ϖ₀ (optimalPlan ε p p) ≠ ⊤ ∧
      ∀ ϖ, IsCoupling ϖ p.meas p.meas → klDiv ϖ (optimalPlan ε p p) ≠ ⊤ →
        klDiv ϖ ϖ₀ ≠ ⊤ ∧ planGain ε p H J δ ϖ₀ - planGain ε p H J δ ϖ = (klDiv ϖ ϖ₀).toReal := by
  have hε := ε.2
  have disp {K : V → V} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (hm : MeasurableEmbedding fun x => x + δ • K x) :
      ∃ q : PTwo V, q.meas = p.meas.map fun x => x + δ • K x := by
    have cK := hK.continuous
    have := (Measure.isProbabilityMeasure_map_iff (μ := p.meas) hm.measurable.aemeasurable).2 inferInstance
    refine SGF.EndText.exists_law_of_memLp ((memLp_map_measure_iff (by fun_prop) hm.measurable.aemeasurable).2 ?_)
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuous cK
    exact p.memLp_id.add ((MemLp.of_bound cK.aestronglyMeasurable M (ae_of_all _ hM)).const_smul δ)
  obtain ⟨q, hq⟩ := disp hH hHc hφ
  obtain ⟨ν, hν⟩ := disp hJ hJc hψ
  obtain ⟨f, g, hfg⟩ := exists_isDualPair ε q ν
  obtain ⟨f₀, g₀, h₀⟩ := exists_isDualPair ε p p
  obtain ⟨cD, cE, K, K0, hD, hE⟩ := planSlope_bound ε hH hHc hJ hJc
  have mf := hfg.measurable_left
  have mg := hfg.measurable_right
  have mf₀ := h₀.measurable_left
  have mg₀ := h₀.measurable_right
  have mφ := hφ.measurable
  have mψ := hψ.measurable
  obtain ⟨hΦ, hc, -⟩ := exists_lift hφ hψ hq hν
  obtain ⟨S, hS⟩ : ∃ S : V × V → ℝ, S = fun z => (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 := ⟨_, rfl⟩
  have mS : Measurable S := by rw [hS]; fun_prop
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : V × V → ℝ, S₀ = fun z => (⟪z.1, z.2⟫ - f₀ z.1 - g₀ z.2) / ε.1 := ⟨_, rfl⟩
  have mS₀ : Measurable S₀ := by rw [hS₀]; fun_prop
  obtain ⟨ϖ₀, e₀⟩ : ∃ ϖ₀ : Measure (V × V), ϖ₀ = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (Real.exp (S (z.1 + δ • H z.1, z.2 + δ • J z.2))) := ⟨_, rfl⟩
  have em : ϖ₀.map (fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2)) = optimalPlan ε q ν := by
    have hp : q.meas.prod ν.meas = (p.meas.prod p.meas).map fun z => (z.1 + δ • H z.1, z.2 + δ • J z.2) := by
      rw [hq, hν]; exact Measure.map_prod_map _ _ mφ mψ
    rw [hfg.optimalPlan_eq, hp, withDensity_map_comp hΦ.measurable (by fun_prop), e₀, hS]
  have h₁ : IsCoupling ϖ₀ p.meas p.meas := (hc ϖ₀).2 (em ▸ isCoupling_optimalPlan ε q ν)
  -- the two one-variable terms
  obtain ⟨a, ha⟩ : ∃ a : V → ℝ, a = fun x => (f (x + δ • H x) - f₀ x) / ε.1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : V → ℝ, b = fun x => (g (x + δ • J x) - g₀ x) / ε.1 := ⟨_, rfl⟩
  have jf : Integrable (fun x => f (x + δ • H x)) p.meas ∧ ∫ x, f (x + δ • H x) ∂p.meas = ∫ x, f x ∂q.meas := by
    have := hfg.integrable.1
    rw [hq] at this ⊢
    exact ⟨this.comp_measurable mφ, (integral_map mφ.aemeasurable mf.aestronglyMeasurable).symm⟩
  have jg : Integrable (fun x => g (x + δ • J x)) p.meas ∧ ∫ x, g (x + δ • J x) ∂p.meas = ∫ x, g x ∂ν.meas := by
    have := hfg.integrable.2
    rw [hν] at this ⊢
    exact ⟨this.comp_measurable mψ, (integral_map mψ.aemeasurable mg.aestronglyMeasurable).symm⟩
  have ia : Integrable a p.meas := ha ▸ (jf.1.sub h₀.integrable.1).div_const _
  have ib : Integrable b p.meas := hb ▸ (jg.1.sub h₀.integrable.2).div_const _
  have ja : ∫ x, a x ∂p.meas = (∫ x, f x ∂q.meas - ∫ x, f₀ x ∂p.meas) / ε.1 := by
    rw [ha, integral_div, integral_sub jf.1 h₀.integrable.1, jf.2]
  have jb : ∫ x, b x ∂p.meas = (∫ x, g x ∂ν.meas - ∫ x, g₀ x ∂p.meas) / ε.1 := by
    rw [hb, integral_div, integral_sub jg.1 h₀.integrable.2, jg.2]
  obtain ⟨F, hF⟩ : ∃ F : V × V → ℝ, F = fun z => δ * planSlope ε H J z + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1) := ⟨_, rfl⟩
  have mF : Measurable F := by
    have := cD.measurable
    have := cE.measurable
    rw [hF]; fun_prop
  have iF (ϖ : Measure (V × V)) (h : IsCoupling ϖ p.meas p.meas) : Integrable F ϖ := by
    have := h.isProbabilityMeasure
    refine (memLp_of_growth hG h mF (K := |δ| * K) (B := δ ^ 2 * K) fun z => ?_).integrable one_le_two
    rw [hF]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hD z) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]; exact mul_le_mul_of_nonneg_left (hE z) (sq_nonneg _)
  have mG : Measurable fun z : V × V => F z - a z.1 - b z.2 := by
    have ma : Measurable a := by rw [ha]; exact ((mf.comp mφ).sub mf₀).div_const _
    have mb : Measurable b := by rw [hb]; exact ((mg.comp mψ).sub mg₀).div_const _
    fun_prop
  have eS : ∀ z : V × V, S (z.1 + δ • H z.1, z.2 + δ • J z.2) = S₀ z + (F z - a z.1 - b z.2) := fun z => by
    rw [hS, hS₀, hF, ha, hb]
    simp only [planSlope, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have e : ϖ₀ = (optimalPlan ε p p).withDensity fun z => ENNReal.ofReal (Real.exp (F z - a z.1 - b z.2)) := by
    have : optimalPlan ε p p = (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (Real.exp (S₀ z)) := by rw [h₀.optimalPlan_eq, hS₀]
    rw [this, ← withDensity_mul _ (by fun_prop) (by fun_prop), e₀]
    congr 1
    funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, eS]
  obtain ⟨k0, k1, k2⟩ := gain_of_tilt iF ia ib mG h₁ e
  have hg (ϖ : Measure (V × V)) : planGain ε p H J δ ϖ = (∫ z, F z ∂ϖ) - (klDiv ϖ (optimalPlan ε p p)).toReal := by rw [planGain, hF]
  refine ⟨ϖ₀, fun q' ν' hq' hν' => ?_, h₁, k0, fun ϖ h hk => ?_⟩
  · obtain rfl : q' = q := PTwo.ext_meas (hq'.trans hq.symm)
    obtain rfl : ν' = ν := PTwo.ext_meas (hν'.trans hν.symm)
    refine ⟨em, ?_⟩
    rw [hg, k1, (payoff_spec ε q' ν').1 f g hfg, (payoff_spec ε p p).1 f₀ g₀ h₀, ja, jb]
    field_simp
    ring
  · rw [hg, hg]; exact k2 ϖ h hk

end SGF.Lin
