module
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy
public import SinkhornGradientFlow.Flow.Perturbation
public import SinkhornGradientFlow.Flow.TrackingCompact
public import SinkhornGradientFlow.Flow.Empirical

/-! # N105 (osc-density), l. 4624, N106 (osc-energy), l. 4629, and N107 (osccross), l. 4648, for the density of the text -/
/-! Also the self plan of `q = Fγ`, l. 4633–4645. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}

/-- `Pu(x) = ∫ u(y) P(x,dy)` -/
def gaussAverage (ε : Coeff) (ρ : Fin d → ℝ) (u : E d → ℝ) (x : E d) : ℝ := ∫ y, u y ∂gaussRow ε ρ x

/-- `v = u / ⟨u, Pu⟩^{1/2}` of (osc-density) -/
def oscFactor (ε : Coeff) (ρ : Fin d → ℝ) (γ : PTwo (E d)) (u : E d → ℝ) (x : E d) : ℝ :=
  u x / √(∫ y, u y * gaussAverage ε ρ u y ∂γ.meas)

/-- `F = v Pv` of (osc-density) -/
def oscProduct (ε : Coeff) (ρ : Fin d → ℝ) (γ : PTwo (E d)) (u : E d → ℝ) (x : E d) : ℝ :=
  oscFactor ε ρ γ u x * gaussAverage ε ρ (oscFactor ε ρ γ u) x

section average
theorem measurable_gaussAverage {u : E d → ℝ} (hu : Measurable u) : Measurable (gaussAverage ε ρ u) :=
  (hu.stronglyMeasurable.integral_kernel (κ := gaussRowKernel ε ρ)).measurable

theorem gaussAverage_mem {u : E d → ℝ} (hu : Measurable u) {l r : ℝ} (hb : ∀ x, l ≤ u x ∧ u x ≤ r) (x : E d) :
    l ≤ gaussAverage ε ρ u x ∧ gaussAverage ε ρ u x ≤ r := by
  have hi : Integrable u (gaussRow ε ρ x) := Integrable.of_mem_Icc l r hu.aemeasurable (ae_of_all _ hb)
  have h1 := integral_mono (integrable_const l) hi fun y => (hb y).1
  have h2 := integral_mono hi (integrable_const r) fun y => (hb y).2
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

theorem gaussAverage_const_mul (c : ℝ) (u : E d → ℝ) (x : E d) :
    gaussAverage ε ρ (fun y => c * u y) x = c * gaussAverage ε ρ u x := integral_const_mul _ _

variable (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
include hγ hρ

theorem gaussAverage_eq (u : E d → ℝ) (x : E d) :
    gaussAverage ε ρ u x = ∫ y, Real.exp (planLog ε (gaussPot ε ρ) (x, y)) * u y ∂γ.meas := by
  have hm : Measurable fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y)) :=
    ((measurable_planLog measurable_gaussPot).comp measurable_prodMk_left).exp
  rw [← integral_withDensity_ofReal hm fun y => (Real.exp_pos _).le, gaussAverage, gausskernel hρ, hγ]
  rfl

theorem integrable_planExp (x : E d) : Integrable (fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y))) γ.meas := by
  have hm : Measurable fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y)) :=
    ((measurable_planLog measurable_gaussPot).comp measurable_prodMk_left).exp
  have h : Integrable (fun _ : E d => (1 : ℝ)) (gaussRow ε ρ x) := integrable_const _
  rw [gausskernel hρ, ← hγ] at h
  simpa using (integrable_withDensity_ofReal_iff hm fun y => (Real.exp_pos _).le).1 h

theorem integral_gaussAverage {u : E d → ℝ} (hu : Measurable u) {r : ℝ} (hb : ∀ x, |u x| ≤ r) :
    ∫ x, gaussAverage ε ρ u x ∂γ.meas = ∫ x, u x ∂γ.meas := by
  have h1 : (γ.meas ⊗ₘ gaussRowKernel ε ρ).map Prod.snd = γ.meas := by
    rw [← optimalPlan_gaussian hγ hρ]; exact (isCoupling_optimalPlan ε γ γ).snd_eq
  have hi : Integrable (fun z : E d × E d => u z.2) (γ.meas ⊗ₘ gaussRowKernel ε ρ) :=
    Integrable.of_bound (hu.comp measurable_snd).aestronglyMeasurable r (ae_of_all _ fun z => hb z.2)
  have h2 := Measure.integral_compProd hi
  have h3 : ∫ z : E d × E d, u z.2 ∂(γ.meas ⊗ₘ gaussRowKernel ε ρ) = ∫ x, u x ∂γ.meas := by
    rw [← integral_map (φ := Prod.snd) (by fun_prop) (hu.aestronglyMeasurable), h1]
  rw [← h3, h2]; rfl
end average

theorem compProd_planLog (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) :
    γ.meas ⊗ₘ gaussRowKernel ε ρ = (γ.meas.prod γ.meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp (planLog ε (gaussPot ε ρ) z)) := compProd_gaussRowKernel hγ hρ γ

section perturb
variable {u : E d → ℝ}

theorem osc_mass_mem (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) :
    81 / 100 ≤ ∫ y, u y * gaussAverage ε ρ u y ∂γ.meas ∧ ∫ y, u y * gaussAverage ε ρ u y ∂γ.meas ≤ 121 / 100 := by
  have h (x : E d) : 81 / 100 ≤ u x * gaussAverage ε ρ u x ∧ u x * gaussAverage ε ρ u x ≤ 121 / 100 := by
    have h1 := hb x; have h2 := gaussAverage_mem (ε := ε) (ρ := ρ) hu hb x
    constructor <;> nlinarith
  have hi : Integrable (fun y => u y * gaussAverage ε ρ u y) γ.meas :=
    Integrable.of_mem_Icc _ _ (hu.mul (measurable_gaussAverage hu)).aemeasurable (ae_of_all _ h)
  have h1 := integral_mono (integrable_const _) hi fun y => (h y).1
  have h2 := integral_mono hi (integrable_const _) fun y => (h y).2
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

theorem gaussAverage_oscFactor (x : E d) : gaussAverage ε ρ (oscFactor ε ρ γ u) x =
    gaussAverage ε ρ u x / √(∫ y, u y * gaussAverage ε ρ u y ∂γ.meas) := by
  have := gaussAverage_const_mul (ε := ε) (ρ := ρ) (√(∫ y, u y * gaussAverage ε ρ u y ∂γ.meas))⁻¹ u x
  rw [div_eq_inv_mul, ← this]
  congr 1; funext y; rw [oscFactor, div_eq_inv_mul]

theorem oscProduct_eq (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) (x : E d) :
    oscProduct ε ρ γ u x = u x * gaussAverage ε ρ u x / ∫ y, u y * gaussAverage ε ρ u y ∂γ.meas := by
  have h := (osc_mass_mem (ε := ε) (ρ := ρ) (γ := γ) hu hb).1
  rw [oscProduct, gaussAverage_oscFactor, oscFactor, div_mul_div_comm, Real.mul_self_sqrt (by linarith)]

theorem oscProduct_mem (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) (x : E d) :
    1 / 2 ≤ oscProduct ε ρ γ u x ∧ oscProduct ε ρ γ u x ≤ 2 := by
  have h := osc_mass_mem (ε := ε) (ρ := ρ) (γ := γ) hu hb
  have h1 := hb x; have h2 := gaussAverage_mem (ε := ε) (ρ := ρ) hu hb x
  rw [oscProduct_eq hu hb, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> nlinarith

theorem measurable_oscFactor (hu : Measurable u) : Measurable (oscFactor ε ρ γ u) := hu.div_const _
theorem measurable_oscProduct (hu : Measurable u) : Measurable (oscProduct ε ρ γ u) :=
  (measurable_oscFactor hu).mul (measurable_gaussAverage (measurable_oscFactor hu))

/-- (osc-density), l. 4624, and `∫ F dγ = 1`, `1/2 ≤ F ≤ 2` -/
theorem osc_density (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) :
    Measurable (oscProduct ε ρ γ u) ∧ (∀ x, 1 / 2 ≤ oscProduct ε ρ γ u x ∧ oscProduct ε ρ γ u x ≤ 2) ∧
    ∫ x, oscProduct ε ρ γ u x ∂γ.meas = 1 ∧
    ∃ q : PTwo (E d), q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x) := by
  have hm := measurable_oscProduct (ε := ε) (ρ := ρ) (γ := γ) hu
  have hM := oscProduct_mem (ε := ε) (ρ := ρ) (γ := γ) hu hb
  have h1 : ∫ x, oscProduct ε ρ γ u x ∂γ.meas = 1 := by
    simp only [oscProduct_eq hu hb]
    rw [integral_div, div_self (by linarith [(osc_mass_mem (ε := ε) (ρ := ρ) (γ := γ) hu hb).1])]
  refine ⟨hm, hM, h1, ?_⟩
  set μ := γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x) with hμ
  have h0 (x : E d) : 0 ≤ oscProduct ε ρ γ u x := by linarith [(hM x).1]
  have hi : Integrable (oscProduct ε ρ γ u) γ.meas := Integrable.of_mem_Icc _ _ hm.aemeasurable (ae_of_all _ hM)
  have hP : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1]
    simp⟩
  have hle : μ ≤ (2 : ℝ≥0∞) • γ.meas := by
    rw [hμ, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    simpa using ENNReal.ofReal_le_ofReal (hM x).2
  have hm2 : MemLp (fun x : E d => x) 2 μ := (γ.memLp_id.smul_measure (by simp)).mono_measure hle
  have hm' : HasFiniteMoment 2 ((⟨μ, hP⟩ : ProbabilityMeasure (E d)) : Measure (E d)) := hasFiniteMoment_iff_memLp_id.2 hm2
  exact ⟨WassersteinSpace.mk ⟨μ, hP⟩ hm', PTwo.meas_mk _ _⟩

variable (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
include hγ hρ

/-- the self plan of `q = Fγ` and its potential, l. 4633–4645 -/
theorem osc_selfPlan (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) {q : PTwo (E d)}
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x)) :
    IsDualPair ε q q (fun x => gaussPot ε ρ x + ε.1 * Real.log (gaussAverage ε ρ (oscFactor ε ρ γ u) x))
      (fun x => gaussPot ε ρ x + ε.1 * Real.log (gaussAverage ε ρ (oscFactor ε ρ γ u) x)) ∧
    optimalPlan ε q q = (γ.meas ⊗ₘ gaussRowKernel ε ρ).withDensity fun z =>
      ENNReal.ofReal (oscFactor ε ρ γ u z.1 * oscFactor ε ρ γ u z.2) := by
  have hε := ε.2
  have hZ := osc_mass_mem (ε := ε) (ρ := ρ) (γ := γ) hu hb
  set v := oscFactor ε ρ γ u with hv
  have hvm : Measurable v := measurable_oscFactor hu
  have hv0 (x : E d) : 0 < v x := div_pos (by linarith [(hb x).1]) (Real.sqrt_pos.2 (by linarith))
  have hPm := measurable_gaussAverage (ε := ε) (ρ := ρ) hvm
  have hP0 (x : E d) : 0 < gaussAverage ε ρ v x := by
    rw [hv, gaussAverage_oscFactor]
    exact div_pos (by linarith [(gaussAverage_mem (ε := ε) (ρ := ρ) hu hb x).1]) (Real.sqrt_pos.2 (by linarith))
  set fq : E d → ℝ := fun x => gaussPot ε ρ x + ε.1 * Real.log (gaussAverage ε ρ v x) with hfq
  have hfm : Measurable fq := measurable_gaussPot.add (hPm.log.const_mul _)
  have hFm := measurable_oscProduct (ε := ε) (ρ := ρ) (γ := γ) hu
  have hF (x : E d) : oscProduct ε ρ γ u x = v x * gaussAverage ε ρ v x := rfl
  have hkm : Measurable fun z => Real.exp (planLog ε (gaussPot (d := d) ε ρ) z) := (measurable_planLog measurable_gaussPot).exp
  have key (x y : E d) : gaussAverage ε ρ v x * (Real.exp ((⟪x, y⟫ - fq x - fq y) / ε.1) * oscProduct ε ρ γ u y) =
      Real.exp (planLog ε (gaussPot ε ρ) (x, y)) * v y := by
    have e : (⟪x, y⟫ - fq x - fq y) / ε.1 = planLog ε (gaussPot ε ρ) (x, y) - Real.log (gaussAverage ε ρ v x) -
        Real.log (gaussAverage ε ρ v y) := by simp only [hfq, planLog]; field_simp; ring
    rw [e, Real.exp_sub, Real.exp_sub, Real.exp_log (hP0 x), Real.exp_log (hP0 y), hF]
    have := (hP0 x).ne'; have := (hP0 y).ne'
    field_simp
  have hrow (x : E d) : ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - fq x - fq y) / ε.1)) ∂q.meas = 1 := by
    rw [hq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have e : ∀ y, ((fun x => ENNReal.ofReal (oscProduct ε ρ γ u x)) * fun y => ENNReal.ofReal (Real.exp ((⟪x, y⟫ - fq x - fq y) / ε.1))) y =
        ENNReal.ofReal ((gaussAverage ε ρ v x)⁻¹ * (Real.exp (planLog ε (gaussPot ε ρ) (x, y)) * v y)) := fun y => by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by rw [hF]; exact (mul_pos (hv0 _) (hP0 _)).le), ← key x y,
        inv_mul_cancel_left₀ (hP0 x).ne', mul_comm]
    rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal, integral_const_mul, ← gaussAverage_eq hγ hρ,
      inv_mul_cancel₀ (hP0 x).ne', ENNReal.ofReal_one]
    · refine Integrable.const_mul ?_ _
      refine (integrable_planExp hγ hρ x).mul_bdd (c := 2) hvm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (hv0 y).le, hv, oscFactor, div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
      have : 9 / 10 ≤ √(∫ y, u y * gaussAverage ε ρ u y ∂γ.meas) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
      linarith [(hb y).2]
    · exact ae_of_all _ fun y => mul_nonneg (inv_nonneg.2 (hP0 x).le) (mul_nonneg (Real.exp_pos _).le (hv0 y).le)
  have hsw (x y : E d) : (⟪x, y⟫ - fq x - fq y) / ε.1 = (⟪y, x⟫ - fq y - fq x) / ε.1 := by rw [real_inner_comm]; ring
  have hD : IsDualPair ε q q fq fq := by
    have hcol (y : E d) : ∫⁻ x, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - fq x - fq y) / ε.1)) ∂q.meas = 1 := by
      simp only [hsw _ y]; exact hrow y
    exact ⟨hfm, hfm, isCoupling_withDensity_of_lintegral_eq (by simp) (by fun_prop) (ae_of_all _ hrow) (ae_of_all _ hcol)⟩
  refine ⟨hD, ?_⟩
  rw [hD.optimalPlan_eq, compProd_planLog hγ hρ, hq, prod_withDensity (by fun_prop) (by fun_prop),
    ← withDensity_mul _ (by fun_prop) (by fun_prop), ← withDensity_mul _ (hkm.ennreal_ofReal) (by fun_prop)]
  congr 1; funext z
  have h0 (x : E d) : 0 ≤ oscProduct ε ρ γ u x := by rw [hF]; exact (mul_pos (hv0 _) (hP0 _)).le
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_mul (mul_nonneg (h0 _) (h0 _)), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have := key z.1 z.2
  rw [hF z.1]
  linear_combination v z.1 * this

/-- (osccross), l. 4648 -/
theorem osc_cross (hu : Measurable u) (hb : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) {q : PTwo (E d)}
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x)) :
    ∃ a : ℝ≥0∞, IsLeast {a | ∃ π, IsCoupling π γ.meas q.meas ∧ a = klDiv π ((γ.meas ⊗ₘ gaussRowKernel ε ρ).withDensity
        fun z => ENNReal.ofReal (oscProduct ε ρ γ u z.2))} a ∧ a ≠ ⊤ ∧
      sinkhornDiv ε q γ / ε.1 = a.toReal + ∫ x, Real.log (gaussAverage ε ρ (oscFactor ε ρ γ u) x) ∂q.meas := by
  have hε := ε.2
  have hf := isDualPair_gaussPot hγ hρ
  have hFm := measurable_oscProduct (ε := ε) (ρ := ρ) (γ := γ) hu
  have hM := oscProduct_mem (ε := ε) (ρ := ρ) (γ := γ) hu hb
  have h0 (x : E d) : 0 ≤ oscProduct ε ρ γ u x := by linarith [(hM x).1]
  have hkm : Measurable fun z => Real.exp (planLog ε (gaussPot (d := d) ε ρ) z) := (measurable_planLog measurable_gaussPot).exp
  set S := (γ.meas ⊗ₘ gaussRowKernel ε ρ).withDensity fun z => ENNReal.ofReal (oscProduct ε ρ γ u z.2) with hS
  have hSe : S = (γ.meas.prod q.meas).withDensity fun z => ENNReal.ofReal (Real.exp (planLog ε (gaussPot ε ρ) z)) := by
    have e1 : γ.meas.prod q.meas = (γ.meas.prod γ.meas).withDensity fun z => ENNReal.ofReal (oscProduct ε ρ γ u z.2) := by
      have := prod_withDensity (μ := γ.meas) (ν := γ.meas) (f := fun _ => 1) (g := fun x => ENNReal.ofReal (oscProduct ε ρ γ u x))
        measurable_const (by fun_prop)
      simpa [← hq] using this
    rw [e1, hS, compProd_planLog hγ hρ, ← withDensity_mul _ hkm.ennreal_ofReal (by fun_prop), ← withDensity_mul _ (by fun_prop) hkm.ennreal_ofReal,
      mul_comm]
  have hSP : IsProbabilityMeasure S := ⟨by
    rw [hS, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← lintegral_map (f := fun y => ENNReal.ofReal (oscProduct ε ρ γ u y)) (g := Prod.snd) (by fun_prop) (by fun_prop)]
    rw [← optimalPlan_gaussian hγ hρ]
    change ∫⁻ a, _ ∂(optimalPlan ε γ γ).snd = 1
    rw [(isCoupling_optimalPlan ε γ γ).snd_eq]
    have : q.meas univ = 1 := measure_univ
    rwa [hq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this⟩
  have hkey {π : Measure (E d × E d)} (hπ : IsCoupling π γ.meas q.meas) : (klDiv π S = ⊤ ↔ klDiv π (γ.meas.prod q.meas) = ⊤) ∧
      (klDiv π (γ.meas.prod q.meas) ≠ ⊤ → (klDiv π S).toReal = (klDiv π (γ.meas.prod q.meas)).toReal -
        (∫ z, ⟪z.1, z.2⟫ ∂π - ∫ x, gaussPot ε ρ x ∂γ.meas - ∫ x, gaussPot ε ρ x ∂q.meas) / ε.1) := by
    have := hπ.isProbabilityMeasure
    obtain ⟨i1, e1⟩ := integrable_planLog (ε := ε) (integrable_gaussPot (ε := ε) (ρ := ρ) γ) (integrable_gaussPot (ε := ε) (ρ := ρ) q) hπ
    have := klDiv_withDensity_exp (measurable_planLog measurable_gaussPot) hSe i1
    rwa [e1] at this
  obtain ⟨p1, ⟨π, hπ, hKL, hval⟩, p3⟩ := payoff_spec ε γ q
  have hle {π' : Measure (E d × E d)} (hπ' : IsCoupling π' γ.meas q.meas) (hK : klDiv π' (γ.meas.prod q.meas) ≠ ⊤) :
      (klDiv π S).toReal ≤ (klDiv π' S).toReal := by
    have h1 := p3 ⟨π', hπ', hK, rfl⟩
    rw [hval] at h1
    rw [(hkey hπ).2 hKL, (hkey hπ').2 hK]
    have h2 : ∀ a b c e : ℝ, a - (b - c - e) / ε.1 = -(b - ε.1 * a) / ε.1 + (c + e) / ε.1 := fun a b c e => by field_simp; ring
    rw [h2, h2]
    gcongr
  refine ⟨klDiv π S, ⟨⟨π, hπ, rfl⟩, ?_⟩, (hkey hπ).1.not.2 hKL, ?_⟩
  · rintro _ ⟨π', hπ', rfl⟩
    by_cases hK : klDiv π' (γ.meas.prod q.meas) = ⊤
    · rw [(hkey hπ').1.2 hK]; exact le_top
    · exact (ENNReal.toReal_le_toReal ((hkey hπ).1.not.2 hKL) ((hkey hπ').1.not.2 hK)).1 (hle hπ' hK)
  · have hs := (osc_selfPlan hγ hρ hu hb hq).1
    have e1 := (payoff_spec ε q q).1 _ _ hs
    have e2 := (payoff_spec ε γ γ).1 _ _ hf
    have i1 := integrable_gaussPot (ε := ε) (ρ := ρ) q
    have i2 : Integrable (fun x => ε.1 * Real.log (gaussAverage ε ρ (oscFactor ε ρ γ u) x)) q.meas := by
      have := hs.integrable.1.sub i1
      refine this.congr (ae_of_all _ fun x => ?_)
      simp
    rw [integral_add i1 i2, integral_const_mul] at e1
    rw [sinkhornDiv_eq_payoff, payoff_comm ε q γ, e1, e2, hval, (hkey hπ).2 hKL]
    field_simp
    ring

/-- (osc-energy), l. 4629 -/
theorem osc_energy : ∃ C : ℝ, ∀ u : E d → ℝ, Measurable u → (∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10) → ∀ q : PTwo (E d),
      (q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscProduct ε ρ γ u x)) → ∀ D₁ D₂ : ℝ,
      (∀ x, |gaussAverage ε ρ (oscFactor ε ρ γ u) x - 1| ≤ D₁) → (∀ x, |gaussAverage ε ρ (oscProduct ε ρ γ u) x - 1| ≤ D₂) →
      sinkhornDiv ε q γ ≤ C * (D₁ + D₂) := by
  have hε := ε.2
  refine ⟨ε.1 * (5 / 2 + 4 * ∫ z, |planLog ε (gaussPot ε ρ) z| ∂(γ.meas.prod γ.meas)), fun u hu hb q hq D₁ D₂ h1 h2 => ?_⟩
  have hM := oscProduct_mem (ε := ε) (ρ := ρ) (γ := γ) hu hb
  have hD1 : 0 ≤ D₁ := (abs_nonneg _).trans (h1 0)
  have hD2 : 0 ≤ D₂ := (abs_nonneg _).trans (h2 0)
  have key : ∀ δ > D₁ + D₂, sinkhornDiv ε q γ ≤ ε.1 * (5 / 2 + 4 * ∫ z, |planLog ε (gaussPot ε ρ) z| ∂(γ.meas.prod γ.meas)) * δ := fun δ hδ => by
    refine (sinkhornDiv_perturb_le (isDualPair_gaussPot hγ hρ) (fun x => ⟨integrable_planExp hγ hρ x, ?_⟩) (measurable_oscProduct hu)
      (fun x => by linarith [(hM x).1]) (fun x => (hM x).2) hq (by linarith : 0 < δ) fun x => ?_).trans_eq (by ring)
    · have := gaussAverage_eq hγ hρ (fun _ => 1) x
      simpa [gaussAverage] using this.symm
    · rw [← gaussAverage_eq hγ hρ]; linarith [h2 x]
  refine ge_of_tendsto (x := 𝓝[>] (D₁ + D₂)) ?_ (eventually_mem_nhdsWithin.mono key)
  exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
end perturb

end SGF
