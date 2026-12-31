module
public import SinkhornGradientFlow.Plans.SelfPlan
public import SinkhornGradientFlow.Plans.Payoff
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-! # Lemma 3.1

The lower bound (lower) for the Sinkhorn divergence by the squared distance of the smoothed factors, and
`S_ε(q,ν) = 0` if and only if `q = ν`; manuscript lines 2497–2600. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-- squared distance of two nonnegative functions of norm one in `L²` -/
theorem memLp_toReal_sub_and_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S T : Ω → ℝ≥0∞}
    (hS : Measurable S) (hT : Measurable T) (h1 : ∫⁻ z, S z ^ 2 ∂P = 1) (h2 : ∫⁻ z, T z ^ 2 ∂P = 1) :
    MemLp (fun z => (S z).toReal - (T z).toReal) 2 P ∧
      ∫ z, ((S z).toReal - (T z).toReal) ^ 2 ∂P = 2 * (1 - (∫⁻ z, S z * T z ∂P).toReal) := by
  have hfin : ∀ {S : Ω → ℝ≥0∞}, Measurable S → ∫⁻ z, S z ^ 2 ∂P = 1 → ∀ᵐ z ∂P, S z < ⊤ := fun {S} hS h1 => by
    filter_upwards [ae_lt_top (hS.pow_const 2) (by rw [h1]; exact ENNReal.one_ne_top)] with z hz
    exact lt_top_iff_ne_top.2 fun h => by simp [h] at hz
  have hmem : ∀ {S : Ω → ℝ≥0∞}, Measurable S → ∫⁻ z, S z ^ 2 ∂P = 1 → MemLp (fun z => (S z).toReal) 2 P := by
    intro S hS h1
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    have h3 : eLpNorm (fun z => (S z).toReal) 2 P ^ 2 = 1 := by
      rw [TauCeti.eLpNorm_two_sq_eq_lintegral hS.ennreal_toReal.aestronglyMeasurable, ← h1]
      refine lintegral_congr_ae ?_
      filter_upwards [hfin hS h1] with z hz
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
    exact lt_top_iff_ne_top.2 fun h => by simp [h] at h3
  have mS := hmem hS h1
  have mT := hmem hT h2
  refine ⟨mS.sub mT, ?_⟩
  have hprod : ∀ {S T : Ω → ℝ≥0∞}, Measurable S → Measurable T → ∫⁻ z, S z ^ 2 ∂P = 1 → ∫⁻ z, T z ^ 2 ∂P = 1 →
      ∫ z, (S z).toReal * (T z).toReal ∂P = (∫⁻ z, S z * T z ∂P).toReal := by
    intro S T hS hT h1 h2
    rw [← integral_toReal (f := fun z => S z * T z) (hS.mul hT).aemeasurable]
    · simp
    · filter_upwards [hfin hS h1, hfin hT h2] with z h3 h4 using ENNReal.mul_lt_top h3 h4
  have iSS : Integrable (fun z => (S z).toReal * (S z).toReal) P := mS.integrable_mul mS
  have iTT : Integrable (fun z => (T z).toReal * (T z).toReal) P := mT.integrable_mul mT
  have iST : Integrable (fun z => (S z).toReal * (T z).toReal) P := mS.integrable_mul mT
  have iA : Integrable (fun z => (S z).toReal * (S z).toReal + (T z).toReal * (T z).toReal) P := iSS.add iTT
  have h3 : ∀ z, ((S z).toReal - (T z).toReal) ^ 2 = ((S z).toReal * (S z).toReal + (T z).toReal * (T z).toReal) -
      2 * ((S z).toReal * (T z).toReal) := fun z => by ring
  simp_rw [h3]
  rw [integral_sub iA (iST.const_mul 2), integral_add iSS iTT, integral_const_mul, hprod hS hS h1 h1,
    hprod hT hT h2 h2, hprod hS hT h1 h2]
  simp_rw [← sq, h1, h2, ENNReal.toReal_one]
  ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}

theorem sinkhornDiv_eq_payoff (ε : Coeff) (q ν : PTwo V) :
    sinkhornDiv ε q ν = payoff ε q q / 2 + payoff ε ν ν / 2 - payoff ε q ν := by
  unfold sinkhornDiv payoff; ring

/-- the dual comparison: `ε (1 - ∬ K dσ_ν dσ_q) ≤ S_ε(q,ν)` -/
theorem IsDualPair.le_sinkhornDiv (hf : IsDualPair ε q q f f) (hg : IsDualPair ε ν ν g g) :
    ε.1 * (1 - (∫⁻ x, ∫⁻ y, gaussK ε x y ∂(selfFactor ε ν g) ∂(selfFactor ε q f)).toReal) ≤ sinkhornDiv ε q ν := by
  have hε := ε.2
  have mf := hf.measurable_left
  have mg := hg.measurable_left
  obtain ⟨f', g', h⟩ := exists_isDualPair ε q ν
  have mf' := h.measurable_left
  have mg' := h.measurable_right
  set P := q.meas.prod ν.meas
  set u : V × V → ℝ := fun z => (⟪z.1, z.2⟫ - f' z.1 - g' z.2) / ε.1 with hu
  set w : V × V → ℝ := fun z => (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 with hw
  -- `e^w` is integrable with the double integral of `K` as its integral
  have hI := lintegral_dualDensity_mul ε q ν mf mg (F := fun _ => 1) measurable_const
  simp only [mul_one] at hI
  have hI1 : ∫⁻ x, ∫⁻ y, gaussK ε x y ∂(selfFactor ε ν g) ∂(selfFactor ε q f) ≠ ⊤ := by
    rw [← lintegral_gaussConv_mul_self]
    have h1 := lintegral_mul_sq_le (P := (volume : Measure V)) (F := gaussConv ε (selfFactor ε q f))
      (G := gaussConv ε (selfFactor ε ν g)) (by fun_prop) (by fun_prop)
    rw [hf.lintegral_gaussConv_sq, hg.lintegral_gaussConv_sq] at h1
    intro h2
    simp [h2] at h1
  have iw : Integrable (fun z => Real.exp (w z)) P := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le), hI]
    exact lt_top_iff_ne_top.2 hI1
  have ew : ∫ z, Real.exp (w z) ∂P =
      (∫⁻ x, ∫⁻ y, gaussK ε x y ∂(selfFactor ε ν g) ∂(selfFactor ε q f)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), hI]
  -- the density of the optimal plan
  have hum : Measurable fun z => Real.exp (u z) := by fun_prop
  have hu0 : ∀ z, 0 ≤ Real.exp (u z) := fun z => (Real.exp_pos _).le
  have hp := h.isCoupling.isProbabilityMeasure
  have iu : Integrable (fun z => Real.exp (u z)) P := by
    simpa using (integrable_withDensity_ofReal_iff (P := P) hum hu0 (f := fun _ => 1)).1 (integrable_const _)
  have eu : ∫ z, Real.exp (u z) ∂P = 1 := by
    have := integral_withDensity_ofReal (P := P) hum hu0 (f := fun _ => 1)
    simpa using this.symm
  have hπ := h.isCoupling
  have i1 := hπ.integrable_comp_fst (hf.integrable.1.sub h.integrable.1)
  have i2 := hπ.integrable_comp_snd (hg.integrable.1.sub h.integrable.2)
  have i3 := (integrable_withDensity_ofReal_iff (P := P) hum hu0).1 ((i1.add i2).div_const ε.1)
  have e3 := integral_withDensity_ofReal (P := P) hum hu0
    (f := fun z => ((f - f') z.1 + (g - g') z.2) / ε.1)
  rw [integral_div, integral_add i1 i2, hπ.integral_comp_fst (hf.integrable.1.sub h.integrable.1).1,
    hπ.integral_comp_snd (hg.integrable.1.sub h.integrable.2).1, integral_sub' hf.integrable.1 h.integrable.1,
    integral_sub' hg.integrable.1 h.integrable.2] at e3
  have key : ∫ z, (Real.exp (u z) - Real.exp (w z)) ∂P ≤
      ∫ z, Real.exp (u z) * (((f - f') z.1 + (g - g') z.2) / ε.1) ∂P := by
    refine integral_mono (iu.sub iw) i3 fun z => ?_
    have h1 : ((f - f') z.1 + (g - g') z.2) / ε.1 = u z - w z := by
      simp only [hu, hw, Pi.sub_apply]; ring
    simp only [h1]
    have h2 : Real.exp (w z) = Real.exp (u z) * Real.exp (w z - u z) := by rw [← Real.exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w z - u z)) (hu0 z)
    rw [← h2] at h3
    linarith
  rw [integral_sub iu iw, eu, ew, ← e3, le_div_iff₀ hε] at key
  rw [sinkhornDiv_eq_payoff, (payoff_spec ε q q).1 f f hf, (payoff_spec ε ν ν).1 g g hg, (payoff_spec ε q ν).1 f' g' h]
  linarith

/-- (lower): the lower bound of Lemma 3.1 -/
theorem IsDualPair.smoothFactor_sub_le (hf : IsDualPair ε q q f f) (hg : IsDualPair ε ν ν g g) :
    MemLp (smoothFactor ε (selfFactor ε q f) - smoothFactor ε (selfFactor ε ν g)) 2 volume ∧
      ε.1 / 2 * ∫ z, (smoothFactor ε (selfFactor ε q f) z - smoothFactor ε (selfFactor ε ν g) z) ^ 2
        ≤ sinkhornDiv ε q ν := by
  obtain ⟨h1, h2⟩ := memLp_toReal_sub_and_integral_sq (measurable_gaussConv ε _) (measurable_gaussConv ε _)
    hf.lintegral_gaussConv_sq hg.lintegral_gaussConv_sq
  have h3 : ∀ (σ : Measure V), smoothFactor ε σ = fun z => (gaussConv ε σ z).toReal :=
    fun σ => funext (smoothFactor_eq ε σ)
  rw [h3, h3]
  refine ⟨h1, ?_⟩
  simp only
  rw [h2, lintegral_gaussConv_mul_self]
  exact (le_of_eq (by ring)).trans (hf.le_sinkhornDiv hg)

/-- a measure is determined by its integrals against `K(x,·)` if these are finite -/
theorem ext_of_lintegral_gaussK {σ τ : Measure V} [SigmaFinite σ] [SigmaFinite τ]
    (hfin : ∀ x, ∫⁻ y, gaussK ε x y ∂σ ≠ ⊤) (h : ∀ x, ∫⁻ y, gaussK ε x y ∂σ = ∫⁻ y, gaussK ε x y ∂τ) : σ = τ := by
  have hε := ε.2
  set w : V → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / (2 * ε.1))) with hw
  have hwm : Measurable w := by fun_prop
  have hK : ∀ (ρ : Measure V) (u : V), ∫⁻ y, ENNReal.ofReal (Real.exp ⟪u, y⟫) ∂ρ.withDensity w =
      ENNReal.ofReal (Real.exp (ε.1 * ‖u‖ ^ 2 / 2)) * ∫⁻ y, gaussK ε (ε.1 • u) y ∂ρ := by
    intro ρ u
    rw [lintegral_withDensity_eq_lintegral_mul _ hwm (by fun_prop), ← lintegral_const_mul _ (by unfold gaussK; fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, gaussK, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    congr 2
    simp only [conj_trivial]
    field_simp
    ring
  have hfin' : ∀ x, ∫⁻ y, gaussK ε x y ∂τ ≠ ⊤ := fun x => h x ▸ hfin x
  have hf1 : ∀ (ρ : Measure V), (∀ x, ∫⁻ y, gaussK ε x y ∂ρ ≠ ⊤) → IsFiniteMeasure (ρ.withDensity w) := fun ρ hρ =>
    ⟨by have := hK ρ 0
        simp only [inner_zero_left, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul] at this
        rw [this]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 (hρ _))⟩
  have := hf1 σ hfin
  have := hf1 τ hfin'
  have h1 : σ.withDensity w = τ.withDensity w := by
    refine Measure.ext_of_integral_exp_inner_eq (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le), hK]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 (hfin _))
    · simp only
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), hK, hK, h]
  have h2 : ∀ ρ : Measure V, (ρ.withDensity w).withDensity (fun y => (w y)⁻¹) = ρ := fun ρ =>
    withDensity_inv_same hwm (ae_of_all _ fun y => by simp [hw, Real.exp_pos]) (ae_of_all _ fun y => ENNReal.ofReal_ne_top)
  rw [← h2 σ, h1, h2 τ]

/-- `q = (K σ_q) σ_q` -/
theorem IsDualPair.eq_withDensity_factor (h : IsDualPair ε q q f f) :
    q.meas = (selfFactor ε q f).withDensity fun x => ∫⁻ y, gaussK ε x y ∂(selfFactor ε q f) := by
  ext s hs
  rw [← (isCoupling_optimalPlan ε q q).measure_prod_univ hs, ← lintegral_indicator_one (hs.prod .univ),
    h.lintegral_optimalPlan (measurable_one.indicator (hs.prod .univ)), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx, indicator]

theorem sinkhornDiv_self (ε : Coeff) (q : PTwo V) : sinkhornDiv ε q q = 0 := by unfold sinkhornDiv; ring

theorem sinkhornDiv_eq_zero_iff (ε : Coeff) (q ν : PTwo V) : sinkhornDiv ε q ν = 0 ↔ q = ν := by
  refine ⟨fun h0 => ?_, fun h => h ▸ sinkhornDiv_self ε q⟩
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
  obtain ⟨g, hg⟩ := exists_isDualPair_self ε ν
  obtain ⟨h1, h2⟩ := hf.smoothFactor_sub_le hg
  have hε := ε.2
  have h3 : ∫ z, (smoothFactor ε (selfFactor ε q f) z - smoothFactor ε (selfFactor ε ν g) z) ^ 2 = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun z => sq_nonneg _)
    rw [h0] at h2
    nlinarith
  have h3 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) h1.integrable_sq).1 h3
  have hfin : ∀ {q : PTwo V} {f : V → ℝ}, IsDualPair ε q q f f → ∀ᵐ z, gaussConv ε (selfFactor ε q f) z < ⊤ :=
    fun {q f} hf => by
      filter_upwards [ae_lt_top ((measurable_gaussConv ε (selfFactor ε q f)).pow_const 2)
        (by rw [hf.lintegral_gaussConv_sq]; exact ENNReal.one_ne_top)] with z hz
      exact lt_top_iff_ne_top.2 fun h => by simp [h] at hz
  have h4 : gaussConv ε (selfFactor ε q f) =ᵐ[volume] gaussConv ε (selfFactor ε ν g) := by
    filter_upwards [h3, hfin hf, hfin hg] with z h5 h6 h7
    simp only [Pi.zero_apply, Pi.sub_apply, sq_eq_zero_iff, sub_eq_zero, smoothFactor_eq] at h5
    exact (ENNReal.toReal_eq_toReal_iff' h6.ne h7.ne).1 h5
  have h5 : ∀ x, ∫⁻ y, gaussK ε x y ∂(selfFactor ε q f) = ∫⁻ y, gaussK ε x y ∂(selfFactor ε ν g) := fun x => by
    rw [gaussConv_gaussk, gaussConv_gaussk]
    refine lintegral_congr_ae ?_
    filter_upwards [h4] with z hz
    rw [hz]
  have h6 := ext_of_lintegral_gaussK
    (fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hf.lintegral_gaussK_le_one x)) h5
  have h7 : q.meas = ν.meas := by rw [hf.eq_withDensity_factor, hg.eq_withDensity_factor, h6]
  exact WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h7)

theorem self_factor (ε : Coeff) :
    (∀ (q : PTwo V) (v : V), ∫⁻ z, ENNReal.ofReal (Real.exp ⟪v, z.1 - z.2⟫) ∂optimalPlan ε q q ≤
      ENNReal.ofReal (Real.exp (ε.1 * ‖v‖ ^ 2 / 2))) ∧
    (∀ (q : PTwo V) (a : ℝ), 0 < a → a < 1 / (2 * ε.1) →
      ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z.1 - z.2‖ ^ 2)) ∂optimalPlan ε q q ≤
        ENNReal.ofReal ((1 - 2 * a * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2))) ∧
    (∀ (q ν : PTwo V) (f g : V → ℝ), IsDualPair ε q q f f → IsDualPair ε ν ν g g →
      MemLp (smoothFactor ε (selfFactor ε q f) - smoothFactor ε (selfFactor ε ν g)) 2 volume ∧
      ε.1 / 2 * ∫ z, (smoothFactor ε (selfFactor ε q f) z - smoothFactor ε (selfFactor ε ν g) z) ^ 2
        ≤ sinkhornDiv ε q ν) ∧
    ∀ q ν : PTwo V, sinkhornDiv ε q ν = 0 ↔ q = ν :=
  ⟨lintegral_exp_inner_sub_le ε, fun q _ ha ha' => lintegral_exp_sq_sub_le ε q ha ha',
    fun _ _ _ _ hf hg => hf.smoothFactor_sub_le hg, sinkhornDiv_eq_zero_iff ε⟩

end SGF
