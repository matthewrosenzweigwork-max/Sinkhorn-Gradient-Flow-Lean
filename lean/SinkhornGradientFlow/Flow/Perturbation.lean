module
public import SinkhornGradientFlow.Plans.SelfFactor
public import SinkhornGradientFlow.Plans.DensityCoupling
public import TauCeti.InformationTheory.KullbackLeibler.Basic

/-! # The divergence of a perturbation which the self plan almost forgets

Support for the lower bound in Theorem 2.3 (manuscript lines 4600–4720). Let `(f,f)` be a dual pair of `(γ,γ)` which
solves the equation `∫ k(x,y) dγ(y) = 1` for every `x`, `k(x,y) = exp((⟪x,y⟫ - f(x) - f(y))/ε)`. If `0 ≤ u ≤ 2`,
`∫ u dγ = 1` and `|∫ k(x,y) u(y) dγ(y) - 1| ≤ δ` for all `x`, then `S_ε(uγ, γ) ≤ C δ`, where `C` depends on `γ`, `ε`
only. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q γ : PTwo V} {f u : V → ℝ} {δ : ℝ}

/-- the logarithm of the density of the self plan -/
def planLog (ε : Coeff) (f : V → ℝ) (z : V × V) : ℝ := (⟪z.1, z.2⟫ - f z.1 - f z.2) / ε.1

theorem planLog_eq (ε : Coeff) (f : V → ℝ) (z : V × V) : planLog ε f z = (⟪z.1, z.2⟫ - f z.1 - f z.2) / ε.1 := rfl

theorem measurable_planLog (hf : Measurable f) : Measurable (planLog ε f) := by unfold planLog; fun_prop

theorem planLog_swap (z : V × V) : planLog ε f z.swap = planLog ε f z := by
  simp only [planLog, Prod.fst_swap, Prod.snd_swap, real_inner_comm]
  ring

theorem integrable_planLog {q ν : PTwo V} (hq : Integrable f q.meas) (hν : Integrable f ν.meas) {π : Measure (V × V)}
    (hπ : IsCoupling π q.meas ν.meas) : Integrable (planLog ε f) π ∧
      ∫ z, planLog ε f z ∂π = (∫ z, ⟪z.1, z.2⟫ ∂π - ∫ x, f x ∂q.meas - ∫ x, f x ∂ν.meas) / ε.1 := by
  have h1 := integrable_inner_of_isCoupling hπ
  have h2 := hπ.integrable_comp_fst hq
  have h3 := hπ.integrable_comp_snd hν
  refine ⟨((h1.sub h2).sub h3).div_const _, ?_⟩
  simp only [planLog]
  rw [integral_div, ← hπ.integral_comp_fst hq.1, ← hπ.integral_comp_snd hν.1]
  congr 1
  exact (integral_sub (h1.sub h2) h3).trans (by rw [integral_sub' h1 h2])

/-- weak duality for the self plan: `A(q,q) ≤ 2 ∫ f dq + ε (∬ k dq dq - 1)` -/
theorem payoff_self_le (hf : Measurable f) (hfq : Integrable f q.meas)
    (hk : Integrable (fun z => Real.exp (planLog ε f z)) (q.meas.prod q.meas)) :
    payoff ε q q ≤ 2 * ∫ x, f x ∂q.meas + ε.1 * (∫ z, Real.exp (planLog ε f z) ∂(q.meas.prod q.meas) - 1) := by
  have hε := ε.2
  obtain ⟨φ, h⟩ := exists_isDualPair_self ε q
  have hφ := h.measurable_left
  have hKm : Measurable (planLog ε φ) := measurable_planLog hφ
  have hKf : Measurable (planLog ε f) := measurable_planLog hf
  set π := (q.meas.prod q.meas).withDensity fun z => ENNReal.ofReal (Real.exp (planLog ε φ z)) with hπdef
  have hπ : IsCoupling π q.meas q.meas := h.isCoupling
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨i1, e1⟩ := integrable_planLog (ε := ε) h.integrable.1 h.integrable.1 hπ
  obtain ⟨i2, e2⟩ := integrable_planLog (ε := ε) hfq hfq hπ
  have hexp (z : V × V) : Real.exp (planLog ε φ z) * Real.exp (planLog ε f z - planLog ε φ z) =
      Real.exp (planLog ε f z) := by rw [← Real.exp_add]; congr 1; ring
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (planLog ε φ z)) := hKm.exp.ennreal_ofReal
  have i3 : Integrable (fun z => Real.exp (planLog ε f z - planLog ε φ z)) π := by
    rw [hπdef, integrable_withDensity_iff hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hk.congr (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [mul_comm, hexp]
  have e3 : ∫ z, Real.exp (planLog ε f z - planLog ε φ z) ∂π = ∫ z, Real.exp (planLog ε f z) ∂(q.meas.prod q.meas) := by
    rw [hπdef, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hexp]
  have h1 := integral_mono ((i2.sub i1).add (integrable_const (1 : ℝ))) i3 fun z => Real.add_one_le_exp _
  rw [e3, integral_add' (i2.sub i1) (integrable_const _), integral_sub' i2 i1, e1, e2, integral_const, probReal_univ,
    one_smul] at h1
  rw [(payoff_spec ε q q).1 φ φ h]
  have h2 : (∫ z, ⟪z.1, z.2⟫ ∂π - ∫ x, f x ∂q.meas - ∫ x, f x ∂q.meas) / ε.1 -
      (∫ z, ⟪z.1, z.2⟫ ∂π - ∫ x, φ x ∂q.meas - ∫ x, φ x ∂q.meas) / ε.1 =
        (2 * ∫ x, φ x ∂q.meas - 2 * ∫ x, f x ∂q.meas) / ε.1 := by ring
  rw [h2, ← le_sub_iff_add_le, div_le_iff₀ hε] at h1
  linarith

/-- the density of the competitor for the cross plan -/
def perturbDensity (ε : Coeff) (f w : V → ℝ) (δ : ℝ) (z : V × V) : ℝ :=
  (Real.exp (planLog ε f z) + δ * w z.2) / (1 + δ)

/-- the pointwise convexity estimate -/
theorem mul_log_perturb_le {K w δ : ℝ} (hδ : 0 < δ) (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    (Real.exp K + δ * w) / (1 + δ) * Real.log ((Real.exp K + δ * w) / (1 + δ)) ≤
      (Real.exp K + δ * w) / (1 + δ) * K + δ * (2 + 2 * |K|) := by
  have h1 : 0 < 1 + δ := by linarith
  have hc := Real.convexOn_mul_log.2 (mem_Ici.2 (Real.exp_pos K).le) (mem_Ici.2 hw0)
    (by positivity : (0 : ℝ) ≤ (1 + δ)⁻¹) (by positivity : (0 : ℝ) ≤ δ * (1 + δ)⁻¹) (by field_simp)
  simp only [smul_eq_mul, Real.log_exp] at hc
  have e : (1 + δ)⁻¹ * Real.exp K + δ * (1 + δ)⁻¹ * w = (Real.exp K + δ * w) / (1 + δ) := by ring
  rw [e] at hc
  have h2 : w * Real.log w ≤ 2 := by
    rcases hw0.eq_or_lt with rfl | hw
    · simp
    · have := Real.log_le_sub_one_of_pos hw
      nlinarith
  have h3 : -(w * K) ≤ 2 * |K| := by nlinarith [neg_abs_le K, abs_nonneg K, le_abs_self K]
  have h4 : δ * (1 + δ)⁻¹ * (w * Real.log w - w * K) ≤ δ * (2 + 2 * |K|) := by
    have h5 : δ * (1 + δ)⁻¹ ≤ δ := mul_le_of_le_one_right hδ.le (inv_le_one_of_one_le₀ (by linarith))
    calc _ ≤ δ * (1 + δ)⁻¹ * (2 + 2 * |K|) := by gcongr; linarith
      _ ≤ _ := by gcongr
  refine hc.trans (le_of_eq_of_le ?_ (add_le_add_right h4 ((Real.exp K + δ * w) / (1 + δ) * K)))
  field_simp
  ring

/-- **the energy of a perturbation** which the self plan almost forgets -/
theorem sinkhornDiv_perturb_le (hf : IsDualPair ε γ γ f f)
    (hrow : ∀ x, Integrable (fun y => Real.exp (planLog ε f (x, y))) γ.meas ∧
      ∫ y, Real.exp (planLog ε f (x, y)) ∂γ.meas = 1)
    (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (hu2 : ∀ x, u x ≤ 2)
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (u x)) (hδ : 0 < δ)
    (hP : ∀ x, |∫ y, Real.exp (planLog ε f (x, y)) * u y ∂γ.meas - 1| ≤ δ) :
    sinkhornDiv ε q γ ≤ ε.1 * δ * (5 / 2 + 4 * ∫ z, |planLog ε f z| ∂(γ.meas.prod γ.meas)) := by
  have hε := ε.2
  have hfm := hf.measurable_left
  have hKm : Measurable (planLog ε f) := measurable_planLog hfm
  have hum : Measurable fun x => ENNReal.ofReal (u x) := hu.ennreal_ofReal
  have hut : ∀ᵐ x ∂γ.meas, ENNReal.ofReal (u x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  -- integration with respect to `q`
  have hqle : q.meas ≤ (2 : ℝ≥0∞) • γ.meas := by
    rw [hq, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    simpa using ENNReal.ofReal_le_ofReal (hu2 x)
  have hqi (F : V → ℝ) : ∫ x, F x ∂q.meas = ∫ x, u x * F x ∂γ.meas := by
    rw [hq, integral_withDensity_eq_integral_toReal_smul hum hut]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [ENNReal.toReal_ofReal (hu0 x), smul_eq_mul])
  have hqI {F : V → ℝ} (hF : Integrable F γ.meas) : Integrable F q.meas :=
    (hF.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure hqle
  have hprodle : q.meas.prod γ.meas ≤ (2 : ℝ≥0∞) • γ.meas.prod γ.meas := by
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono hqle le_rfl
  have hqI2 {F : V × V → ℝ} (hF : Integrable F (γ.meas.prod γ.meas)) : Integrable F (q.meas.prod γ.meas) :=
    (hF.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure hprodle
  have hγP : IsCoupling (γ.meas.prod γ.meas) γ.meas γ.meas := isCoupling_prod _ _
  have hexpm : Measurable fun z => Real.exp (planLog ε f z) := hKm.exp
  -- integrability of the density and its logarithm
  have hkγ : Integrable (fun z => Real.exp (planLog ε f z)) (γ.meas.prod γ.meas) := by
    have hP1 : IsProbabilityMeasure ((γ.meas.prod γ.meas).withDensity fun z => ENNReal.ofReal
      (Real.exp (planLog ε f z))) := hf.isCoupling.isProbabilityMeasure
    have h1 := (integrable_withDensity_ofReal_iff (P := γ.meas.prod γ.meas) (f := fun _ => (1 : ℝ)) hexpm
      fun z => (Real.exp_pos _).le).1 (integrable_const _)
    simpa using h1
  have hKγ : Integrable (planLog ε f) (γ.meas.prod γ.meas) := (integrable_planLog hf.integrable.1 hf.integrable.1 hγP).1
  have hkKγ : Integrable (fun z => Real.exp (planLog ε f z) * planLog ε f z) (γ.meas.prod γ.meas) :=
    (integrable_withDensity_ofReal_iff (P := γ.meas.prod γ.meas) hexpm fun z => (Real.exp_pos _).le).1
      (integrable_planLog (ε := ε) hf.integrable.1 hf.integrable.1 hf.isCoupling).1
  -- the smoothed function
  set Pu : V → ℝ := fun x => ∫ y, Real.exp (planLog ε f (x, y)) * u y ∂γ.meas with hPu
  have hPum : Measurable Pu :=
    (StronglyMeasurable.integral_prod_right (ν := γ.meas) (f := fun x y => Real.exp (planLog ε f (x, y)) * u y)
      (hexpm.mul (hu.comp measurable_snd)).stronglyMeasurable).measurable
  have hPq (x : V) : ∫ y, Real.exp (planLog ε f (x, y)) ∂q.meas = Pu x := by
    rw [hqi]; exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hP1 (x : V) : Pu x ≤ 1 + δ := by linarith [(abs_le.1 (hP x)).2]
  have hP2 (x : V) : 1 - δ ≤ Pu x := by linarith [(abs_le.1 (hP x)).1]
  have hkqγ := hqI2 hkγ
  -- the self plan
  have hkqq : Integrable (fun z => Real.exp (planLog ε f z)) (q.meas.prod q.meas) := by
    refine (hkqγ.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure ?_
    rw [← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hqle
  have hself : payoff ε q q ≤ 2 * ∫ x, f x ∂q.meas + ε.1 * δ := by
    refine (payoff_self_le hfm (hqI hf.integrable.1) hkqq).trans ?_
    have h1 : ∫ z, Real.exp (planLog ε f z) ∂(q.meas.prod q.meas) ≤ 1 + δ := by
      rw [integral_prod _ hkqq, integral_congr_ae (ae_of_all _ hPq)]
      have := integral_mono (hkqq.integral_prod_left.congr (ae_of_all _ hPq)) (integrable_const (1 + δ)) hP1
      simpa using this
    nlinarith
  -- the competitor for the cross plan
  have hsw (x y : V) : planLog ε f (y, x) = planLog ε f (x, y) := planLog_swap (x, y)
  have hu1 : ∫ x, u x ∂γ.meas = 1 := by
    have := hqi fun _ => 1
    simpa using this.symm
  have hui : Integrable u γ.meas := Integrable.of_bound hu.aestronglyMeasurable 2
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hu0 x)]; exact hu2 x)
  have hPuγ : Integrable Pu γ.meas := Integrable.of_bound hPum.aestronglyMeasurable (1 + δ) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ Pu x := integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hu0 y)
    rw [abs_of_nonneg h0]; exact hP1 x)
  have hPu1 : ∫ x, Pu x ∂γ.meas = 1 := by
    have hi : Integrable (fun z : V × V => Real.exp (planLog ε f z) * u z.2) (γ.meas.prod γ.meas) := by
      refine (hkγ.const_mul 2).mono' (hexpm.mul (hu.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu0 _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hu2 _) (Real.exp_pos _).le
    calc ∫ x, Pu x ∂γ.meas = ∫ x, ∫ y, Real.exp (planLog ε f (x, y)) * u y ∂γ.meas ∂γ.meas := rfl
      _ = ∫ y, ∫ x, Real.exp (planLog ε f (x, y)) * u y ∂γ.meas ∂γ.meas := integral_integral_swap hi
      _ = ∫ y, u y ∂γ.meas := integral_congr_ae (ae_of_all _ fun y => by
        simp only [integral_mul_const, ← hsw _ y]
        rw [(hrow y).2, one_mul])
      _ = 1 := hu1
  set w : V → ℝ := fun y => (1 + δ - Pu y) / δ with hw
  have hwm : Measurable w := (measurable_const.sub hPum).div_const _
  have hw0 (y : V) : 0 ≤ w y := div_nonneg (by linarith [hP1 y]) hδ.le
  have hw2 (y : V) : w y ≤ 2 := by rw [hw, div_le_iff₀ hδ]; linarith [hP2 y]
  have hδw (y : V) : δ * w y = 1 + δ - Pu y := by simp only [hw]; field_simp
  have h1δ : 0 < 1 + δ := by linarith
  set κ : V × V → ℝ := perturbDensity ε f w δ with hκ
  have hκe (z : V × V) : κ z = (Real.exp (planLog ε f z) + (1 + δ - Pu z.2)) / (1 + δ) := by
    rw [hκ, perturbDensity, hδw]
  have hκ0 (z : V × V) : 0 ≤ κ z :=
    div_nonneg (add_nonneg (Real.exp_pos _).le (mul_nonneg hδ.le (hw0 _))) h1δ.le
  have hκm : Measurable κ := (hexpm.add ((hwm.comp measurable_snd).const_mul δ)).div_const _
  have hrowκ (x : V) : ∫⁻ y, ENNReal.ofReal (κ (x, y)) ∂γ.meas = 1 := by
    have i1 : Integrable (fun y => (1 + δ - Pu y)) γ.meas := (integrable_const _).sub hPuγ
    have i2 : Integrable (fun y => κ (x, y)) γ.meas := by
      simp only [hκe]; exact ((hrow x).1.add i1).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun y => hκ0 _)]
    simp only [hκe]
    rw [integral_div, integral_add (hrow x).1 i1, (hrow x).2, integral_sub (integrable_const _) hPuγ, hPu1,
      integral_const, probReal_univ, one_smul]
    have : (1 + (1 + δ - 1)) / (1 + δ) = 1 := by field_simp; ring
    rw [this, ENNReal.ofReal_one]
  have hcolκ (y : V) : ∫⁻ x, ENNReal.ofReal (κ (x, y)) ∂q.meas = 1 := by
    have i0 : Integrable (fun x => Real.exp (planLog ε f (x, y))) q.meas := by
      simp only [← hsw _ y]; exact hqI (hrow y).1
    have i2 : Integrable (fun x => κ (x, y)) q.meas := by
      simp only [hκe]; exact (i0.add (integrable_const _)).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun y => hκ0 _)]
    simp only [hκe]
    rw [integral_div, integral_add i0 (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [← hsw _ y]
    rw [hPq y]
    have : (Pu y + (1 + δ - Pu y)) / (1 + δ) = 1 := by field_simp; ring
    rw [this, ENNReal.ofReal_one]
  set π := (q.meas.prod γ.meas).withDensity fun z => ENNReal.ofReal (κ z) with hπdef
  have hπ : IsCoupling π q.meas γ.meas := isCoupling_withDensity_of_lintegral_eq (by simp)
    hκm.ennreal_ofReal.aemeasurable (ae_of_all _ hrowκ) (ae_of_all _ hcolκ)
  -- its relative entropy
  set R := q.meas.prod γ.meas with hR
  have hKR : Integrable (planLog ε f) R := hqI2 hKγ
  obtain ⟨j1, j2⟩ := integrable_planLog (ε := ε) (hqI hf.integrable.1) hf.integrable.1 hπ
  have hκK : Integrable (fun z => κ z * planLog ε f z) R := (integrable_withDensity_ofReal_iff hκm hκ0).1 j1
  have hκi : Integrable κ R := by
    have hP0 : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have h1 := (integrable_withDensity_ofReal_iff (P := R) (f := fun _ => (1 : ℝ)) hκm hκ0).1 (integrable_const _)
    simpa using h1
  have hκ1 : ∫ z, κ z ∂R = 1 := by
    have hP0 : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have h1 := integral_withDensity_ofReal (P := R) (f := fun _ => (1 : ℝ)) hκm hκ0
    simpa using h1.symm
  have hκpos (z : V × V) : 0 < κ z :=
    div_pos (add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg hδ.le (hw0 _))) h1δ
  set G : V × V → ℝ := fun z => κ z * planLog ε f z + δ * (2 + 2 * |planLog ε f z|) with hG
  have hGi : Integrable G R := hκK.add (((integrable_const _).add (hKR.abs.const_mul 2)).const_mul δ)
  have hlog1 (z : V × V) : κ z * Real.log (κ z) ≤ G z := mul_log_perturb_le hδ (hw0 z.2) (hw2 z.2)
  have hlog2 (z : V × V) : -1 ≤ κ z * Real.log (κ z) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (hκpos z)) (hκ0 z)
    rw [mul_sub, mul_one, mul_inv_cancel₀ (hκpos z).ne'] at h1
    linarith [hκ0 z]
  have hlogi : Integrable (fun z => κ z * Real.log (κ z)) R := by
    refine (hGi.abs.add (integrable_const (1 : ℝ))).mono' (hκm.mul hκm.log).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    exact abs_le.2 ⟨by linarith [hlog2 z, abs_nonneg (G z)], by linarith [hlog1 z, le_abs_self (G z)]⟩
  have hac : π ≪ R := withDensity_absolutelyContinuous _ _
  have hKLtop : InformationTheory.klDiv π R ≠ ⊤ := by
    rw [InformationTheory.klDiv_ne_top_iff]
    refine ⟨hac, ?_⟩
    have h1 : llr π R =ᵐ[π] fun z => Real.log (κ z) := hac (by
      filter_upwards [Measure.rnDeriv_withDensity R hκm.ennreal_ofReal] with z hz
      rw [llr, hz, ENNReal.toReal_ofReal (hκ0 z)])
    exact ((integrable_withDensity_ofReal_iff hκm hκ0).2 hlogi).congr h1.symm
  have hKL : (InformationTheory.klDiv π R).toReal = ∫ z, κ z * Real.log (κ z) ∂R := by
    rw [hπdef, Measure.toReal_klDiv_withDensity_ofReal (ae_of_all _ hκ0) hκi]
    simp only [InformationTheory.klFun]
    have i1 : Integrable (fun z => κ z * Real.log (κ z) + 1) R := hlogi.add (integrable_const _)
    rw [integral_sub i1 hκi, integral_add hlogi (integrable_const _), hκ1, integral_const,
      probReal_univ, one_smul, add_sub_cancel_right]
  have hKb : ∫ z, κ z * Real.log (κ z) ∂R ≤ ∫ z, κ z * planLog ε f z ∂R + δ * (2 + 2 * ∫ z, |planLog ε f z| ∂R) := by
    refine (integral_mono hlogi hGi hlog1).trans_eq ?_
    have i2 : Integrable (fun z => 2 * |planLog ε f z|) R := hKR.abs.const_mul 2
    have i3 : Integrable (fun z => δ * (2 + 2 * |planLog ε f z|)) R := ((integrable_const _).add i2).const_mul δ
    simp only [hG]
    rw [integral_add hκK i3, integral_const_mul, integral_add (integrable_const _) i2, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hKR2 : ∫ z, |planLog ε f z| ∂R ≤ 2 * ∫ z, |planLog ε f z| ∂(γ.meas.prod γ.meas) := by
    have h1 := integral_mono_measure hprodle (ae_of_all _ fun z => abs_nonneg (planLog ε f z))
      (hKγ.abs.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    rwa [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul] at h1
  have hcross := (payoff_spec ε q γ).2.2 ⟨π, hπ, hKLtop, rfl⟩
  rw [hKL] at hcross
  rw [integral_withDensity_ofReal hκm hκ0, eq_div_iff hε.ne'] at j2
  rw [sinkhornDiv_eq_payoff, (payoff_spec ε γ γ).1 f f hf]
  set I1 := ∫ z, κ z * planLog ε f z ∂R
  set I2 := ∫ z, κ z * Real.log (κ z) ∂R
  set I3 := ∫ z, |planLog ε f z| ∂R
  set I4 := ∫ z, |planLog ε f z| ∂(γ.meas.prod γ.meas)
  have h1 : ε.1 * I2 ≤ ε.1 * (I1 + δ * (2 + 4 * I4)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hε.le
  nlinarith

end SGF
