module
public import SinkhornGradientFlow.Plans.Tilt
public import SinkhornGradientFlow.Plans.DensityCoupling

/-! # A coupling made of tilted laws is given by a dual pair

Identification step of Lemma 3.2 of the manuscript (lines 1285-1310). Let `μ` have a Gaussian moment and let the laws
`μ.tilted ((x - x₀)·y/ε)`, averaged over `q`, give `r`. Then these laws are the conditional laws (s2:row) of a dual
pair for `(ε, q, r)`. No moment assumption on `q` or `r` enters. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integral_tilted_eq_div (ρ : Measure V) (h : V → ℝ) (t : V) :
    ∫ y, h y ∂(ρ.tilted fun y => ⟪t, y⟫) = laplace h ρ t / laplace (fun _ => 1) ρ t := by
  have := integral_exponentialFamilyMeasure_eq_div (ν := ρ) (T := fun y : V => y) (η := t) h
  rw [exponentialFamilyMeasure_def] at this
  rw [this, laplace_one, laplace]

theorem exists_isDualPair_of_tilted {ε : Coeff} {q r : PTwo V} {μ : Measure V} [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) (x₀ : V)
    (hr : ∀ h : V →ᵇ ℝ, ∫ y, h y ∂r.meas = ∫ x, ∫ y, h y ∂(μ.tilted fun y => ⟪(ε.1)⁻¹ • (x - x₀), y⟫) ∂q.meas) :
    ∃ f g, IsDualPair ε q r f g ∧ ∀ x, rowLaw ε r g x = μ.tilted fun y => ⟪(ε.1)⁻¹ • (x - x₀), y⟫ := by
  have hε := ε.2
  let t : V → V := fun x => (ε.1)⁻¹ • (x - x₀)
  let Z : V → ℝ := fun x => laplace (fun _ => 1) μ (t x)
  have hZ0 : ∀ x, 0 < Z x := fun x => laplace_one_pos hb hμ _
  have hZm : Measurable Z := by
    have h1 := (analyticOnNhd_laplace hb hμ aestronglyMeasurable_const (w := fun _ => 1) (M := 1) (by simp)).continuous
    exact (h1.comp (by fun_prop : Continuous t)).measurable
  let D : V × V → ℝ := fun z => Real.exp ⟪t z.1, z.2⟫ / Z z.1
  have hDm : Measurable D := by
    have : Measurable fun z : V × V => Real.exp ⟪t z.1, z.2⟫ := by fun_prop
    exact this.div (hZm.comp measurable_fst)
  have hD0 : ∀ z, 0 < D z := fun z => div_pos (Real.exp_pos _) (hZ0 _)
  have hDe : Measurable fun z => ENNReal.ofReal (D z) := hDm.ennreal_ofReal
  have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (D (x, y)) ∂μ = 1 := by
    intro x
    have hi := (integrable_exp_inner_of_gaussian hb hμ (t x)).div_const (Z x)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hD0 (x, y)).le), integral_div,
      show ∫ y, Real.exp ⟪t x, y⟫ ∂μ = Z x by simp only [Z, laplace_one], div_self (hZ0 x).ne', ENNReal.ofReal_one]
  -- the coupling
  let P := (q.meas.prod μ).withDensity fun z => ENNReal.ofReal (D z)
  have hfst : P.fst = q.meas := by
    ext A hA
    rw [Measure.fst_apply hA, ← prod_univ, withDensity_apply _ (hA.prod .univ), ← Measure.prod_restrict,
      lintegral_prod _ hDe.aemeasurable, Measure.restrict_univ, lintegral_congr hrow]
    simp
  have hP : IsProbabilityMeasure P := ⟨by rw [← Measure.fst_univ, hfst, measure_univ]⟩
  have hsnd : P.snd = r.meas := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
    have h1 : Integrable (fun z : V × V => h z.2) P :=
      (h.integrable P.snd).comp_measurable measurable_snd
    have h2 := (integrable_withDensity_ofReal_iff hDm fun z => (hD0 z).le).1 h1
    rw [Measure.snd, integral_map measurable_snd.aemeasurable h.continuous.aestronglyMeasurable,
      integral_withDensity_ofReal hDm fun z => (hD0 z).le, integral_prod _ h2, hr]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [integral_tilted_eq_div, laplace, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [D, Z, t]; ring)
  -- the density of `r` with respect to `μ`
  let G : V → ℝ≥0∞ := fun y => ∫⁻ x, ENNReal.ofReal (D (x, y)) ∂q.meas
  have hGm : Measurable G := hDe.lintegral_prod_left'
  have hrG : r.meas = μ.withDensity G := by
    ext A hA
    rw [← hsnd, Measure.snd_apply hA, ← univ_prod, withDensity_apply _ (MeasurableSet.univ.prod hA),
      ← Measure.prod_restrict, lintegral_prod_symm _ hDe.aemeasurable, Measure.restrict_univ, withDensity_apply _ hA]
  have hG0 : ∀ y, G y ≠ 0 := fun y h0 => by
    have h1 := (lintegral_eq_zero_iff (hDe.comp (measurable_prodMk_right (y := y)))).1 h0
    obtain ⟨x, hx⟩ := h1.exists
    exact (ENNReal.ofReal_pos.2 (hD0 (x, y))).ne' hx
  have hG1 : ∫⁻ y, G y ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hrG, measure_univ]
  let l : V → ℝ := fun y => Real.log (G y).toReal
  have hlm : Measurable l := hGm.ennreal_toReal.log
  have hl : ∀ᵐ y ∂μ, ENNReal.ofReal (Real.exp (l y)) = G y := by
    filter_upwards [ae_lt_top hGm (by rw [hG1]; exact ENNReal.one_ne_top)] with y hy
    rw [Real.exp_log (ENNReal.toReal_pos (hG0 y) hy.ne), ENNReal.ofReal_toReal hy.ne]
  have hrl : r.meas = μ.withDensity fun y => ENNReal.ofReal (Real.exp (l y)) := by
    rw [hrG]; exact withDensity_congr_ae (hl.mono fun y hy => hy.symm)
  have hl1 : ∫⁻ y, ENNReal.ofReal (Real.exp (l y)) ∂μ = 1 := by rw [lintegral_congr_ae hl, hG1]
  have hli : Integrable (fun y => Real.exp (l y)) μ :=
    ⟨hlm.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)).2
      (by rw [hl1]; exact ENNReal.one_lt_top)⟩
  have hli1 : ∫ y, Real.exp (l y) ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) hli.1, hl1]; rfl
  have hrt : r.meas = μ.tilted l := by rw [hrl, Measure.tilted, hli1]; simp only [div_one]
  -- the dual pair
  refine ⟨fun x => ε.1 * Real.log (Z x), fun y => ⟪x₀, y⟫ + ε.1 * l y, ⟨by fun_prop, by fun_prop, ?_⟩, fun x => ?_⟩
  · have hE : Measurable fun z : V × V =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - ε.1 * Real.log (Z z.1) - (⟪x₀, z.2⟫ + ε.1 * l z.2)) / ε.1)) := by
      fun_prop
    have h1 : (q.meas.prod r.meas).withDensity (fun z : V × V =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - ε.1 * Real.log (Z z.1) - (⟪x₀, z.2⟫ + ε.1 * l z.2)) / ε.1))) = P := by
      rw [hrl, prod_withDensity_right (by fun_prop), ← withDensity_mul _ (by fun_prop) hE]
      congr with z
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have h2 : D z = Real.exp (⟪t z.1, z.2⟫ - Real.log (Z z.1)) := by rw [Real.exp_sub, Real.exp_log (hZ0 _)]
      rw [h2]
      congr 2
      simp only [t, inner_smul_left, inner_sub_left, conj_trivial]
      field_simp
      ring
    rw [h1]
    exact ⟨hfst, hsnd⟩
  · rw [rowLaw, hrt, tilted_tilted hli]
    congr with y
    simp only [Pi.add_apply, inner_smul_left, inner_sub_left, conj_trivial]
    field_simp
    ring

end SGF
