module
public import SinkhornGradientFlow.Plans.BasePoint
public import SinkhornGradientFlow.Plans.LimitPair
public import SinkhornGradientFlow.Plans.LaplaceConvergence
import SinkhornGradientFlow.Plans.VaryingIntegrand
import TauCeti.MeasureTheory.Measure.Tight.Moment

/-! # Convergence of the conditional means along a subsequence

Compactness step of Lemma 3.2 of the manuscript (lines 1276-1310). Base points in a fixed ball whose conditional laws
have a uniform Gaussian moment give a subsequence along which the conditional means converge with all derivatives to the
conditional mean of the limit marginals. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem IsDualPair.integral_integral_rowLaw {ε : Coeff} {q r : PTwo V} {f g : V → ℝ} (h : IsDualPair ε q r f g)
    (φ : V →ᵇ ℝ) : ∫ x, ∫ y, φ y ∂(rowLaw ε r g x) ∂q.meas = ∫ y, φ y ∂r.meas := by
  have h2 : (optimalPlan ε q r).map Prod.snd = r.meas := (isCoupling_optimalPlan ε q r).snd_eq
  have hi : Integrable (fun z : V × V => φ z.2) (optimalPlan ε q r) :=
    (φ.integrable ((optimalPlan ε q r).map Prod.snd)).comp_measurable measurable_snd
  rw [← h2, integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable, h.optimalPlan_eq_compProd,
    Measure.integral_compProd (by rw [← h.optimalPlan_eq_compProd]; exact hi)]
  rfl

/-- a uniform Gaussian moment gives a weakly convergent subsequence -/
theorem exists_subseq_of_gaussian {μn : ℕ → ProbabilityMeasure V} {b C : ℝ} (hb : 0 < b)
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn n : Measure V))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn n : Measure V) ≤ C) :
    ∃ (μ : ProbabilityMeasure V) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (μn ∘ σ) atTop (𝓝 μ) := by
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure V) : Measure V) | μ ∈ range μn} := by
    refine isTightMeasureSet_of_lintegral_edist_rpow_le (0 : V) (p := 2) (by norm_num)
      (C := ENNReal.ofReal (b⁻¹ * C)) ENNReal.ofReal_ne_top ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hC n) (by positivity)))
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hG n).const_mul _)
      (ae_of_all _ fun y => by positivity)]
    refine lintegral_mono fun y => ?_
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two, le_inv_mul_iff₀ hb]
    linarith [Real.add_one_le_exp (b * ‖y‖ ^ 2)]
  obtain ⟨μ, -, σ, hσ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (x := μn) fun n => subset_closure ⟨n, rfl⟩
  exact ⟨μ, σ, hσ, hlim⟩

theorem exists_subseq_condMean {εn : ℕ → Coeff} {ε : Coeff} {qn rn : ℕ → PTwo V} {q r : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hr : Tendsto (fun n => (rn n : ProbabilityMeasure V)) atTop (𝓝 r))
    {fn gn : ℕ → V → ℝ} (h : ∀ n, IsDualPair (εn n) (qn n) (rn n) (fn n) (gn n)) {b C R : ℝ} (hb : 0 < b)
    {xn : ℕ → V} (hxR : ∀ n, ‖xn n‖ ≤ R)
    (hx : ∀ n, Integrable (fun y => Real.exp ((⟪xn n, y⟫ - gn n y) / (εn n).1)) (rn n).meas)
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (rowLaw (εn n) (rn n) (gn n) (xn n)))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(rowLaw (εn n) (rn n) (gn n) (xn n)) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ x, TendstoContDiffAt ℝ ⊤
      (fun i => condMean (εn (σ i)) (qn (σ i)) (rn (σ i))) (condMean ε q r) atTop x := by
  let μn : ℕ → ProbabilityMeasure V := fun n =>
    ⟨rowLaw (εn n) (rn n) (gn n) (xn n), isProbabilityMeasure_tilted (hx n)⟩
  obtain ⟨μ, σ₁, hσ₁, hμ₁⟩ := exists_subseq_of_gaussian (μn := μn) hb hG hC
  obtain ⟨x₀, -, σ₂, hσ₂, hx₂⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : V)) (r := R))
    (x := xn ∘ σ₁) fun n => by simpa using hxR (σ₁ n)
  let σ := σ₁ ∘ σ₂
  have hσ : StrictMono σ := hσ₁.comp hσ₂
  have hμ : Tendsto (fun i => μn (σ i)) atTop (𝓝 μ) := hμ₁.comp hσ₂.tendsto_atTop
  have hxl : Tendsto (fun i => xn (σ i)) atTop (𝓝 x₀) := hx₂
  have hGσ : ∀ i, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn (σ i) : Measure V) := fun i => hG (σ i)
  have hCσ : ∀ i, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn (σ i) : Measure V) ≤ C := fun i => hC (σ i)
  obtain ⟨hGμ, -⟩ := gaussian_of_tendsto hμ hGσ hCσ
  have hc : Tendsto (fun i => ((εn (σ i)).1)⁻¹) atTop (𝓝 (ε.1)⁻¹) :=
    (((continuous_subtypeVal.tendsto ε).comp hε).comp hσ.tendsto_atTop).inv₀ ε.2.ne'
  have haff := tendstoContDiffAt_affine hc hxl
  have hmap : ∀ x, Tendsto (fun p : ℕ × V => (p.1, ((εn (σ p.1)).1)⁻¹ • (p.2 - xn (σ p.1)))) (atTop ×ˢ 𝓝 x)
      (atTop ×ˢ 𝓝 ((ε.1)⁻¹ • (x - x₀))) := fun x => tendsto_fst.prodMk (haff x).tendsto
  -- the limit laws average to `r`
  have hlaw : ∀ φ : V →ᵇ ℝ, ∫ y, φ y ∂r.meas =
      ∫ x, ∫ y, φ y ∂((μ : Measure V).tilted fun y => ⟪(ε.1)⁻¹ • (x - x₀), y⟫) ∂q.meas := by
    intro φ
    have hcont : ∀ {ρ : Measure V}, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ → Continuous (laplace φ ρ) :=
      fun hρ => (analyticOnNhd_laplace hb hρ φ.continuous.aestronglyMeasurable φ.norm_coe_le_norm).continuous
    have hbd : ∀ {ρ : Measure V} [IsProbabilityMeasure ρ], Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ → ∀ t,
        |laplace φ ρ t / laplace (fun _ => 1) ρ t| ≤ ‖φ‖ := by
      intro ρ _ hρ t
      have := isProbabilityMeasure_tilted (integrable_exp_inner_of_gaussian hb hρ t)
      rw [← integral_tilted_eq_div]
      simpa using norm_integral_le_of_norm_le_const (μ := ρ.tilted fun y => ⟪t, y⟫)
        (ae_of_all _ φ.norm_coe_le_norm)
    let G : V →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => laplace φ (μ : Measure V) ((ε.1)⁻¹ • (x - x₀)) / laplace (fun _ => 1) (μ : Measure V) ((ε.1)⁻¹ • (x - x₀)))
      (((hcont hGμ).comp (by fun_prop)).div ((contDiff_laplace_one hb hGμ).continuous.comp (by fun_prop))
        fun x => (laplace_one_pos hb hGμ _).ne') ‖φ‖ fun x => hbd hGμ _
    have h1 := tendsto_integral_varying (hq.comp hσ.tendsto_atTop) (G := G) (M := ‖φ‖)
      (H := fun i x => laplace φ (μn (σ i) : Measure V) (((εn (σ i)).1)⁻¹ • (x - xn (σ i))) /
        laplace (fun _ => 1) (μn (σ i) : Measure V) (((εn (σ i)).1)⁻¹ • (x - xn (σ i))))
      (fun i => (((hcont (hGσ i)).comp (by fun_prop)).measurable).div
        (((contDiff_laplace_one hb (hGσ i)).continuous.comp (by fun_prop)).measurable))
      (fun i x => hbd (hGσ i) _) (fun x => hbd hGμ _)
      (fun x => ((tendsto_laplace hb hμ hGσ hCσ φ _).tendsto.comp (hmap x)).div
        ((tendsto_laplace_one hb hμ hGσ hCσ _).tendsto.comp (hmap x)) (laplace_one_pos hb hGμ _).ne')
    have h2 : Tendsto (fun i => ∫ y, φ y ∂(rn (σ i)).meas) atTop (𝓝 (∫ y, φ y ∂r.meas)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hr.comp hσ.tendsto_atTop) φ
    refine (tendsto_nhds_unique (h1.congr fun i => ?_) h2).symm.trans
      (integral_congr_ae (ae_of_all _ fun x => (integral_tilted_eq_div _ _ _).symm))
    rw [← (h (σ i)).integral_integral_rowLaw φ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [rowLaw_eq_tilted (hx (σ i)) x, integral_tilted_eq_div]
    rfl
  obtain ⟨f, g, hfg, hrow⟩ := exists_isDualPair_of_tilted hb hGμ x₀ hlaw
  refine ⟨σ, hσ, fun x => ?_⟩
  have e1 : condMean ε q r = tiltMean (μ : Measure V) ∘ fun x => (ε.1)⁻¹ • (x - x₀) :=
    funext fun x => by rw [hfg.condMean_eq, hrow, Function.comp_apply, tiltMean]
  have e2 : (fun i => condMean (εn (σ i)) (qn (σ i)) (rn (σ i))) = fun i =>
      tiltMean (μn (σ i) : Measure V) ∘ fun x => ((εn (σ i)).1)⁻¹ • (x - xn (σ i)) :=
    funext fun i => funext fun x => (h (σ i)).condMean_eq_tiltMean (hx (σ i)) x
  have hs : ∀ {ρ : Measure V}, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ → ∀ t,
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tiltMean ρ) t := fun hρ t =>
    (analyticOnNhd_tiltMean hb hρ t trivial).contDiffAt
  rw [e1, e2]
  exact (tendsto_tiltMean hb hμ hGσ hCσ _).comp (haff x) (Eventually.of_forall fun z => hs (hGσ _) _)
    (Eventually.of_forall fun z => by fun_prop) (hs hGμ _) (by fun_prop)

end SGF
