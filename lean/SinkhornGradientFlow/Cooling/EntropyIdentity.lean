module
public import SinkhornGradientFlow.Cooling.FlowData
public import SinkhornGradientFlow.Cooling.ImageEntropy

/-! # The entropy along the characteristics of a coefficient with jumps (l. 10686–10699) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolText
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {e : ℝ → Coeff} {p : PTwo V} {q : ℝ → PTwo V}

/-- the entropy identity for bounded initial positions with a bounded logarithm of the density -/
theorem entropy_along_flow (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (hq : ContinuousOn q (Ici 0))
    {Φ : ℝ → V → V} (h0 : ∀ x, Φ 0 x = x) (hsol : ∀ T ≥ 0, ∀ x, Solves (curveVel e q p) T fun t => Φ t x)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ)) (hinj : ∀ t ≥ 0, Function.Injective (Φ t))
    (hbd : ∀ T r : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, ∀ x, ‖x‖ ≤ r → |divergence (curveVel e q p s) (Φ s x)| ≤ B)
    {κ : Measure V} [IsProbabilityMeasure κ] (hκ : κ ≪ volume) {r L : ℝ} (hr : ∀ᵐ x ∂κ, ‖x‖ ≤ r) (hL : ∀ᵐ x ∂κ, |logDensity κ x| ≤ L) :
    ∃ D : ℝ → ℝ, Measurable D ∧ (∀ t ≥ 0, D t = ∫ x, divergence (velocity (e t) (q t) p) x ∂(κ.map (Φ t))) ∧ (∀ T : ℝ, ∃ B : ℝ, ∀ s ∈ Icc 0 T, |D s| ≤ B) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable D volume a b) ∧
      ∀ t ≥ 0, κ.map (Φ t) ≪ volume ∧ Integrable (logDensity (κ.map (Φ t))) (κ.map (Φ t)) ∧
        -∫ x, logDensity (κ.map (Φ t)) x ∂(κ.map (Φ t)) = -∫ x, logDensity κ x ∂κ + ∫ s in (0 : ℝ)..t, D s := by
  set G : ℝ → V → ℝ := fun s x => divergence (curveVel e q p s) (Φ (max s 0) x) with hG
  have hΦc : Continuous fun z : ℝ × V => Φ (max z.1 0) z.2 :=
    hΦ.comp_continuous (f := fun z : ℝ × V => (max z.1 0, z.2)) (by fun_prop) fun z => ⟨le_max_right _ _, mem_univ _⟩
  have hGm : StronglyMeasurable (Function.uncurry G) :=
    (stronglyMeasurable_divergence_curveVel hp he hq).comp_measurable (measurable_fst.prodMk hΦc.measurable)
  have hΦt (t : ℝ) (ht : 0 ≤ t) : Continuous (Φ t) := by
    have : Continuous fun x => Φ (max t 0) x := hΦc.comp (by fun_prop : Continuous fun x : V => (t, x))
    rwa [max_eq_left ht] at this
  set D : ℝ → ℝ := fun s => ∫ x, G s x ∂κ with hD
  have hDm : StronglyMeasurable D := hGm.integral_prod_right
  have hGB (T : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, ∀ᵐ x ∂κ, |G s x| ≤ B := by
    obtain ⟨B, hB0, hB⟩ := hbd T r
    refine ⟨B, hB0, fun s hs => ?_⟩
    filter_upwards [hr] with x hx
    simp only [hG, max_eq_left hs.1]
    exact hB s hs x hx
  have hDB (T : ℝ) : ∃ B : ℝ, ∀ s ∈ Icc 0 T, |D s| ≤ B := by
    obtain ⟨B, hB0, hB⟩ := hGB T
    refine ⟨B, fun s hs => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := κ) (f := G s) (hB s hs)
    rwa [probReal_univ, mul_one] at this
  have hDi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable D volume a b := by
    obtain ⟨B, hB⟩ := hDB (max a b)
    refine (intervalIntegrable_const (c := B)).mono_fun hDm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have h1 : s ∈ Icc 0 (max a b) := ⟨(le_min ha hb).trans hs.1.le, hs.2⟩
    exact (hB s h1).trans (le_abs_self B)
  have hDe (t : ℝ) (ht : 0 ≤ t) : D t = ∫ x, divergence (velocity (e t) (q t) p) x ∂(κ.map (Φ t)) := by
    have h1 : Continuous fun x : V => divergence (velocity (e t) (q t) p) x :=
      (continuous_divergence_triple hp).comp (by fun_prop : Continuous fun x : V => (((e t, q t) : Coeff × PTwo V), x))
    rw [integral_map (hΦt t ht).measurable.aemeasurable h1.aestronglyMeasurable]
    simp only [hD, hG, max_eq_left ht, curveVel_of_nonneg ht]
  refine ⟨D, hDm.measurable, hDe, hDB, hDi, fun t ht => ?_⟩
  -- the logarithm of the Jacobian
  have hJe (x : V) : logJac (curveVel e q p) Φ t x = ∫ s in Ioc 0 t, G s x := by
    rw [logJac, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hG, max_eq_left hs.1.le]
  have hJm : Measurable (logJac (curveVel e q p) Φ t) := by
    rw [funext hJe]
    exact (hGm.integral_prod_left (μ := volume.restrict (Ioc 0 t))).measurable
  have hemb : MeasurableEmbedding (Φ t) := (hΦt t ht).measurableEmbedding (hinj t ht)
  obtain ⟨hac, hlog⟩ := image_logDensity hκ hemb hJm (map_logJac hp he hq h0 hsol hΦ ht hJm)
  obtain ⟨B, hB0, hB⟩ := hGB t
  have hprod : Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 t)).prod κ) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable B ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hGm.measurable.norm measurable_const)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hB s ⟨hs.1.le, hs.2⟩
  have hswap : ∫ x, logJac (curveVel e q p) Φ t x ∂κ = ∫ s in (0 : ℝ)..t, D s := by
    simp only [hJe]
    rw [intervalIntegral.integral_of_le ht]
    exact (integral_integral_swap hprod).symm
  have hJi : Integrable (logJac (curveVel e q p) Φ t) κ := by
    rw [funext hJe]
    exact hprod.integral_prod_right
  have hli : Integrable (logDensity κ) κ := Integrable.of_bound (measurable_logDensity κ).aestronglyMeasurable L hL
  have hi : Integrable (logDensity (κ.map (Φ t))) (κ.map (Φ t)) := by
    rw [hemb.integrable_map_iff]
    exact (hli.sub hJi).congr (hlog.mono fun x hx => hx.symm)
  refine ⟨hac, hi, ?_⟩
  rw [hemb.integral_map, integral_congr_ae hlog, integral_sub hli hJi, hswap]
  ring

end SGF.CoolText
