module
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.Flow.LaplaceGrowth
import SinkhornGradientFlow.Plans.MeansConverge
import SinkhornGradientFlow.Plans.MeansSubsequence
import SinkhornGradientFlow.Plans.VaryingIntegrand
import SinkhornGradientFlow.Plans.SelfPlan

/-! # Convergence of the conditional integrals

Manuscript, lines 2674–2687, in the proof of Lemma 3.2: the conditional integrals of a continuous function of polynomial growth converge with all
derivatives. `exists_subseq_rowLaw` repeats the compactness step of `exists_subseq_condMean` (Plans/MeansSubsequence) and keeps the conditional laws;
`exists_base_moment` and `exists_base_self` are the two choices of base points in Plans/MeansConverge. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SGF.CoverText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the conditional integrals as quotients of Laplace transforms of the law at a base point, and their smoothness -/
theorem row_integral_eq {ρ : Measure V} [IsProbabilityMeasure ρ] {b : ℝ} (hb : 0 < b) (hρ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ) {φ : V → ℝ}
    (hφ : Continuous φ) {A : ℝ} {j : ℕ} (hg : ∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) :
    ContDiff ℝ ∞ fun t => laplace φ ρ t / laplace (fun _ => 1) ρ t :=
  (contDiff_laplace_growth hb hρ hφ hg).div (contDiff_laplace_one hb hρ) fun t => (laplace_one_pos hb hρ t).ne'

theorem exists_subseq_rowLaw {εn : ℕ → Coeff} {ε : Coeff} {qn rn : ℕ → PTwo V} {q r : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hr : Tendsto (fun n => (rn n : ProbabilityMeasure V)) atTop (𝓝 r))
    {fn gn : ℕ → V → ℝ} (h : ∀ n, IsDualPair (εn n) (qn n) (rn n) (fn n) (gn n)) {b C R : ℝ} (hb : 0 < b)
    {xn : ℕ → V} (hxR : ∀ n, ‖xn n‖ ≤ R)
    (hx : ∀ n, Integrable (fun y => Real.exp ((⟪xn n, y⟫ - gn n y) / (εn n).1)) (rn n).meas)
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (rowLaw (εn n) (rn n) (gn n) (xn n)))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(rowLaw (εn n) (rn n) (gn n) (xn n)) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f g, IsDualPair ε q r f g ∧ ∀ (φ : V → ℝ), Continuous φ → ∀ (A : ℝ) (j : ℕ), (∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) →
      ContDiff ℝ ∞ (fun x => ∫ y, φ y ∂rowLaw ε r g x) ∧ ∀ x, TendstoContDiffAt ℝ ⊤
        (fun i x => ∫ y, φ y ∂rowLaw (εn (σ i)) (rn (σ i)) (gn (σ i)) x) (fun x => ∫ y, φ y ∂rowLaw ε r g x) atTop x := by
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
  refine ⟨σ, hσ, f, g, hfg, fun φ hφ A j hA => ?_⟩
  have e1 : (fun x => ∫ y, φ y ∂rowLaw ε r g x) = (fun t => laplace φ (μ : Measure V) t / laplace (fun _ => 1) (μ : Measure V) t) ∘ fun x => (ε.1)⁻¹ • (x - x₀) :=
    funext fun x => by rw [hrow, integral_tilted_eq_div, Function.comp_apply]
  have e2 : (fun i x => ∫ y, φ y ∂rowLaw (εn (σ i)) (rn (σ i)) (gn (σ i)) x) = fun i =>
      (fun t => laplace φ (μn (σ i) : Measure V) t / laplace (fun _ => 1) (μn (σ i) : Measure V) t) ∘ fun x => ((εn (σ i)).1)⁻¹ • (x - xn (σ i)) :=
    funext fun i => funext fun x => by rw [rowLaw_eq_tilted (hx (σ i)) x, integral_tilted_eq_div, Function.comp_apply]; rfl
  have aff : ∀ (c : ℝ) (a : V), ContDiff ℝ ∞ fun x : V => c • (x - a) := fun c a => by fun_prop
  rw [e1, e2]
  refine ⟨(row_integral_eq hb hGμ hφ hA).comp (aff _ _), fun x => ?_⟩
  exact (tendstoContDiffAt_div (tendsto_laplace_growth hb hμ hGσ hCσ hφ hA _) (tendsto_laplace_one hb hμ hGσ hCσ _)
      (fun i => contDiff_laplace_growth hb (hGσ i) hφ hA) (fun i => contDiff_laplace_one hb (hGσ i)) (contDiff_laplace_growth hb hGμ hφ hA)
      (contDiff_laplace_one hb hGμ) (fun i t => (laplace_one_pos hb (hGσ i) t).ne') fun t => (laplace_one_pos hb hGμ t).ne').comp (haff x)
    (Eventually.of_forall fun z => (row_integral_eq hb (hGσ _) hφ hA).contDiffAt) (Eventually.of_forall fun z => (aff _ _).contDiffAt)
    (row_integral_eq hb hGμ hφ hA).contDiffAt (aff _ _).contDiffAt

/-- if base points exist in one ball with one bound, the conditional integrals converge with all derivatives -/
theorem tendsto_rowLaw_of_base {εn : ℕ → Coeff} {ε : Coeff} {qn rn : ℕ → PTwo V} {q r : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hr : Tendsto (fun n => (rn n : ProbabilityMeasure V)) atTop (𝓝 r)) {b R : ℝ} {C : ℝ≥0∞} (hb : 0 < b)
    (hC : C ≠ ⊤) (H : ∀ n f g, IsDualPair (εn n) (qn n) (rn n) f g → ∃ x₀, ‖x₀‖ ≤ R ∧
      Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / (εn n).1)) (rn n).meas ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂(rowLaw (εn n) (rn n) g x₀) ≤ C)
    {fn gn : ℕ → V → ℝ} {f g : V → ℝ} (h : ∀ n, IsDualPair (εn n) (qn n) (rn n) (fn n) (gn n)) (h0 : IsDualPair ε q r f g)
    {φ : V → ℝ} (hφ : Continuous φ) {A : ℝ} {j : ℕ} (hA : ∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) :
    ContDiff ℝ ∞ (fun x => ∫ y, φ y ∂rowLaw ε r g x) ∧ ∀ x, TendstoContDiffAt ℝ ⊤
      (fun n x => ∫ y, φ y ∂rowLaw (εn n) (rn n) (gn n) x) (fun x => ∫ y, φ y ∂rowLaw ε r g x) atTop x := by
  choose xn hxR hx hxC using fun n => H n _ _ (h n)
  have hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (rowLaw (εn n) (rn n) (gn n) (xn n)) := fun n =>
    (integrable_iff_lintegral_ne_top b).2 ((hxC n).trans_lt hC.lt_top).ne
  have hCn : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(rowLaw (εn n) (rn n) (gn n) (xn n)) ≤ C.toReal := fun n => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (hG n).1]
    exact ENNReal.toReal_mono hC (hxC n)
  have sub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ContDiff ℝ ∞ (fun x => ∫ y, φ y ∂rowLaw ε r g x) ∧
      ∀ x, TendstoContDiffAt ℝ ⊤ (fun i x => ∫ y, φ y ∂rowLaw (εn (ns (σ i))) (rn (ns (σ i))) (gn (ns (σ i))) x) (fun x => ∫ y, φ y ∂rowLaw ε r g x) atTop x := by
    intro ns hns
    obtain ⟨σ, hσ, f', g', h', hlim⟩ := exists_subseq_rowLaw (hε.comp hns) (hq.comp hns) (hr.comp hns) (fun i => h (ns i)) hb
      (fun i => hxR (ns i)) (fun i => hx (ns i)) (fun i => hG (ns i)) fun i => hCn (ns i)
    have e : (fun x => ∫ y, φ y ∂rowLaw ε r g x) = fun x => ∫ y, φ y ∂rowLaw ε r g' x := funext fun x => by rw [h0.rowLaw_eq h' x]
    rw [e]
    exact ⟨σ, hσ.tendsto_atTop, hlim φ hφ A j hA⟩
  refine ⟨(sub id tendsto_id).choose_spec.2.1, tendstoContDiffAt_of_subseq fun ns hns => ?_⟩
  obtain ⟨σ, hσ, -, hlim⟩ := sub ns hns
  exact ⟨σ, hσ, hlim⟩

/-- base points for second marginals with a uniform Gaussian moment -/
theorem exists_base_moment {εn : ℕ → Coeff} {qn νn : ℕ → PTwo V} {q : PTwo V}
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q)) {a : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmom : ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C) :
    ∃ (R : ℝ) (C' : ℝ≥0∞), C' ≠ ⊤ ∧ ∀ n f g, IsDualPair (εn n) (qn n) (νn n) f g → ∃ x₀, ‖x₀‖ ≤ R ∧
      Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / (εn n).1)) (νn n).meas ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(rowLaw (εn n) (νn n) g x₀) ≤ C' := by
  obtain ⟨R, -, hR⟩ := exists_closedBall_compl_le hq (δ := 4⁻¹) (by simp)
  have hC1 : C + 1 ≠ ⊤ := by simp [hC]
  refine ⟨R, 4 * (C + 1), ENNReal.mul_ne_top (by simp) hC1, fun n f g h => ?_⟩
  refine h.exists_base_le (F := fun z => ENNReal.ofReal (Real.exp (a * ‖z.2‖ ^ 2))) (by fun_prop) (by simp) hC1 ?_ (hR n)
  rw [(isCoupling_optimalPlan (εn n) (qn n) (νn n)).lintegral_comp_snd
    (f := fun y => ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2))) (by fun_prop)]
  exact (hmom n).trans le_self_add

/-- base points for the self plans -/
theorem exists_base_self {εn : ℕ → Coeff} {ε : Coeff} {qn : ℕ → PTwo V} {q : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε)) (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q)) :
    ∃ (b R : ℝ) (C' : ℝ≥0∞), 0 < b ∧ C' ≠ ⊤ ∧ ∀ n f g, IsDualPair (εn n) (qn n) (qn n) f g → ∃ x₀, ‖x₀‖ ≤ R ∧
      Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / (εn n).1)) (qn n).meas ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂(rowLaw (εn n) (qn n) g x₀) ≤ C' := by
  obtain ⟨R, -, hR⟩ := exists_closedBall_compl_le hq (δ := 4⁻¹) (by simp)
  obtain ⟨m, hm⟩ := ((continuous_subtypeVal.tendsto ε).comp hε).bddAbove_range
  have hm' : ∀ n, (εn n).1 ≤ m := fun n => hm ⟨n, rfl⟩
  have hm0 : 0 < m := (εn 0).2.trans_le (hm' 0)
  let a := 1 / (4 * m)
  have ha : 0 < a := by positivity
  let C := ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(Module.finrank ℝ V : ℝ) / 2))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hC : ENNReal.ofReal (Real.exp (a * R ^ 2)) * (4 * C) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
  refine ⟨a / 2, R, _, half_pos ha, hC, fun n f g h => ?_⟩
  have hεn := (εn n).2
  have h1 : a * (εn n).1 ≤ 1 / 4 := by
    simp only [a]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hm' n]
  have h2 : ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z.1 - z.2‖ ^ 2)) ∂optimalPlan (εn n) (qn n) (qn n) ≤ C := by
    refine (lintegral_exp_sq_sub_le (εn n) (qn n) ha (by rw [lt_div_iff₀ (by positivity)]; linarith)).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) ?_)
    have : (0 : ℝ) ≤ Module.finrank ℝ V := by positivity
    linarith
  obtain ⟨x₀, hx₀, hx, hx2⟩ := h.exists_base_le
    (F := fun z => ENNReal.ofReal (Real.exp (a * ‖z.1 - z.2‖ ^ 2))) (by fun_prop) hC0 ENNReal.ofReal_ne_top h2 (hR n)
  refine ⟨x₀, hx₀, hx, (lintegral_exp_sq_le_of_shift _ ha.le hx₀).trans ?_⟩
  gcongr

/-- the passage from convergence at every point to locally uniform convergence of the derivatives -/
theorem tendstoLocallyUniformly_of {F : ℕ → V → ℝ} {G : V → ℝ} (h : ContDiff ℝ ∞ G ∧ ∀ x, TendstoContDiffAt ℝ ⊤ F G atTop x) (i : ℕ) :
    TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ i (F n)) (iteratedFDeriv ℝ i G) atTop := by
  have k := tendstoContDiffAt_iff_tendstoLocallyUniformlyOn (𝕜 := ℝ) (n := ⊤) (l := atTop) (f := F) isOpen_univ
    fun k _ => (h.1.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  simp only [mem_univ, true_imp_iff, tendstoLocallyUniformlyOn_univ, le_top] at k
  exact k.1 h.2 i

/-- **l. 2674-2687**, in the setting of Lemma 3.2: the conditional expectations of a continuous function of polynomial
growth converge with all derivatives on compact sets -/
theorem row_integrals_converge {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V} (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C)
    {φ : V → ℝ} (hφ : Continuous φ) (hg : ∃ (A : ℝ) (j : ℕ), ∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) :
    (∀ (fn gn : ℕ → V → ℝ) (f g : V → ℝ), (∀ n, IsDualPair (εn n) (qn n) (νn n) (fn n) (gn n)) → IsDualPair ε q ν f g →
      ∀ i : ℕ, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw (εn n) (νn n) (gn n) x)
        (iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw ε ν g x) atTop) ∧
    ∀ (fn gn : ℕ → V → ℝ) (f g : V → ℝ), (∀ n, IsDualPair (εn n) (qn n) (qn n) (fn n) (gn n)) → IsDualPair ε q q f g →
      ∀ i : ℕ, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw (εn n) (qn n) (gn n) x)
        (iteratedFDeriv ℝ i fun x => ∫ y, φ y ∂rowLaw ε q g x) atTop := by
  obtain ⟨a, ha, C, hC⟩ := hmom
  obtain ⟨A, j, hA⟩ := hg
  obtain ⟨R, C₁, h1, H1⟩ := exists_base_moment (εn := εn) hq ENNReal.coe_ne_top hC
  obtain ⟨b, R', C₂, hb, h2, H2⟩ := exists_base_self hε hq
  exact ⟨fun fn gn f g h h0 => tendstoLocallyUniformly_of (tendsto_rowLaw_of_base hε hq hν ha h1 H1 h h0 hφ hA),
    fun fn gn f g h h0 => tendstoLocallyUniformly_of (tendsto_rowLaw_of_base hε hq hq hb h2 H2 h h0 hφ hA)⟩

end SGF.CoverText
