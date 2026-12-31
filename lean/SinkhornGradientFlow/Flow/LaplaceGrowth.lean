module
public import SinkhornGradientFlow.Plans.LaplaceConvergence

/-! # Laplace transforms with weights of polynomial growth

Tools for lines 2674–2687 of the manuscript. Weak convergence with a uniform Gaussian moment gives the convergence of `∫ e^{t·y} φ(y) dμₙ(y)` with all
derivatives for every continuous `φ` of polynomial growth. The bounded case is `tendsto_laplace`; the general case follows from it for the laws
tilted by `e^{b|y|²/2}`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μn : ℕ → ProbabilityMeasure V} {μ : ProbabilityMeasure V} {b C : ℝ}

section calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- products of real functions that converge with all derivatives -/
theorem tendstoContDiffAt_mul {F G : ℕ → E → ℝ} {F₀ G₀ : E → ℝ} {x : E} (hF : TendstoContDiffAt ℝ ⊤ F F₀ atTop x) (hG : TendstoContDiffAt ℝ ⊤ G G₀ atTop x)
    (cF : ∀ n, ContDiff ℝ ∞ (F n)) (cG : ∀ n, ContDiff ℝ ∞ (G n)) (cF₀ : ContDiff ℝ ∞ F₀) (cG₀ : ContDiff ℝ ∞ G₀) :
    TendstoContDiffAt ℝ ⊤ (fun n x => F n x * G n x) (fun x => F₀ x * G₀ x) atTop x := by
  have h := hF.prodMk hG (Eventually.of_forall fun _ => (cF _).contDiffAt) (Eventually.of_forall fun _ => (cG _).contDiffAt) cF₀.contDiffAt cG₀.contDiffAt
  have m : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * z.2 := contDiff_fst.mul contDiff_snd
  exact (m.contDiffAt.tendstoContDiffAt_const).comp h (Eventually.of_forall fun _ => m.contDiffAt)
    (Eventually.of_forall fun _ => ((cF _).prodMk (cG _)).contDiffAt) m.contDiffAt (cF₀.prodMk cG₀).contDiffAt

/-- quotients of real functions that converge with all derivatives -/
theorem tendstoContDiffAt_div {F G : ℕ → E → ℝ} {F₀ G₀ : E → ℝ} {x : E} (hF : TendstoContDiffAt ℝ ⊤ F F₀ atTop x) (hG : TendstoContDiffAt ℝ ⊤ G G₀ atTop x)
    (cF : ∀ n, ContDiff ℝ ∞ (F n)) (cG : ∀ n, ContDiff ℝ ∞ (G n)) (cF₀ : ContDiff ℝ ∞ F₀) (cG₀ : ContDiff ℝ ∞ G₀)
    (hn : ∀ n x, G n x ≠ 0) (h0 : ∀ x, G₀ x ≠ 0) :
    TendstoContDiffAt ℝ ⊤ (fun n x => F n x / G n x) (fun x => F₀ x / G₀ x) atTop x := by
  have h := hF.prodMk hG (Eventually.of_forall fun _ => (cF _).contDiffAt) (Eventually.of_forall fun _ => (cG _).contDiffAt) cF₀.contDiffAt cG₀.contDiffAt
  have m : ∀ z : ℝ × ℝ, z.2 ≠ 0 → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ => z.1 / z.2) z := fun z hz => contDiffAt_fst.div contDiffAt_snd hz
  exact TendstoContDiffAt.comp (f := fun n x => (F n x, G n x)) (f₀ := fun x => (F₀ x, G₀ x)) ((m (F₀ x, G₀ x) (h0 x)).tendstoContDiffAt_const) h
    (Eventually.of_forall fun p => m (F p.1 p.2, G p.1 p.2) (hn _ _))
    (Eventually.of_forall fun _ => ((cF _).prodMk (cG _)).contDiffAt) (m _ (h0 x)) (cF₀.prodMk cG₀).contDiffAt

end calculus

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- polynomial growth against a Gaussian -/
theorem pow_le_gaussian (hb : 0 < b) (j : ℕ) (y : V) :
    (1 + ‖y‖) ^ j ≤ j.factorial * Real.exp (1 + 1 / (2 * b)) * Real.exp (b / 2 * ‖y‖ ^ 2) := by
  have h := Real.pow_div_factorial_le_exp (1 + ‖y‖) (by positivity) j
  rw [div_le_iff₀ (by positivity)] at h
  have e : 1 + ‖y‖ ≤ 1 + 1 / (2 * b) + b / 2 * ‖y‖ ^ 2 := by
    have : b / 2 * ‖y‖ ^ 2 - ‖y‖ + 1 / (2 * b) = (b * ‖y‖ - 1) ^ 2 / (2 * b) := by field_simp; ring
    have : 0 ≤ (b * ‖y‖ - 1) ^ 2 / (2 * b) := by positivity
    linarith
  calc _ ≤ Real.exp (1 + ‖y‖) * j.factorial := h
    _ ≤ Real.exp (1 + 1 / (2 * b) + b / 2 * ‖y‖ ^ 2) * j.factorial := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- the weight divided by the Gaussian, as a bounded continuous function -/
theorem exists_bounded_weight (hb : 0 < b) {φ : V → ℝ} (hφ : Continuous φ) {A : ℝ} {j : ℕ} (hg : ∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) :
    ∃ w : V →ᵇ ℝ, ∀ y, φ y = Real.exp (b / 2 * ‖y‖ ^ 2) * w y := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hg 0)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun y => φ y / Real.exp (b / 2 * ‖y‖ ^ 2)) (hφ.div (by fun_prop) fun y => (Real.exp_pos _).ne')
    (A * (j.factorial * Real.exp (1 + 1 / (2 * b)))) fun y => ?_, fun y => ?_⟩
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), mul_assoc]
    exact (hg y).trans (mul_le_mul_of_nonneg_left (pow_le_gaussian hb j y) hA)
  · change φ y = Real.exp (b / 2 * ‖y‖ ^ 2) * (φ y / Real.exp (b / 2 * ‖y‖ ^ 2))
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']

section half
variable {ρ : Measure V} [IsProbabilityMeasure ρ]

/-- the constant `∫ e^{b|y|²/2} dρ` -/
def halfMass (b : ℝ) (ρ : Measure V) : ℝ := ∫ y, Real.exp (b / 2 * ‖y‖ ^ 2) ∂ρ

theorem integrable_half (hb : 0 < b) (hρ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ) : Integrable (fun y => Real.exp (b / 2 * ‖y‖ ^ 2)) ρ :=
  hρ.mono' (by fun_prop) (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem one_le_halfMass (hb : 0 < b) (hρ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ) : 1 ≤ halfMass b ρ := by
  calc (1 : ℝ) = ∫ _, 1 ∂ρ := by simp
    _ ≤ _ := integral_mono (integrable_const _) (integrable_half hb hρ) fun y => Real.one_le_exp (by positivity)

theorem integral_half (h : V → ℝ) :
    ∫ y, h y ∂(ρ.tilted fun y => b / 2 * ‖y‖ ^ 2) = (∫ y, Real.exp (b / 2 * ‖y‖ ^ 2) * h y ∂ρ) / halfMass b ρ := by
  rw [integral_tilted, halfMass, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  ring

/-- the Laplace transform of `φ` in terms of the tilted law -/
theorem laplace_eq_half (hb : 0 < b) (hρ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ) {φ w : V → ℝ} (h : ∀ y, φ y = Real.exp (b / 2 * ‖y‖ ^ 2) * w y) :
    laplace φ ρ = fun t => halfMass b ρ * laplace w (ρ.tilted fun y => b / 2 * ‖y‖ ^ 2) t := by
  funext t
  rw [laplace, laplace, integral_half, mul_div_cancel₀ _ (zero_lt_one.trans_le (one_le_halfMass hb hρ)).ne']
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [h]; ring)

theorem half_gaussian (hb : 0 < b) (hρ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ) :
    Integrable (fun y => Real.exp (b / 2 * ‖y‖ ^ 2)) (ρ.tilted fun y => b / 2 * ‖y‖ ^ 2) ∧
      ∫ y, Real.exp (b / 2 * ‖y‖ ^ 2) ∂(ρ.tilted fun y => b / 2 * ‖y‖ ^ 2) ≤ ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂ρ := by
  have e : ∀ y : V, Real.exp (b / 2 * ‖y‖ ^ 2) * Real.exp (b / 2 * ‖y‖ ^ 2) = Real.exp (b * ‖y‖ ^ 2) := fun y => by rw [← Real.exp_add]; ring_nf
  constructor
  · rw [integrable_tilted_iff (integrable_half hb hρ)]
    exact hρ.congr (ae_of_all _ fun y => (e y).symm)
  · rw [integral_half, integral_congr_ae (ae_of_all _ e)]
    exact div_le_self (integral_nonneg fun _ => (Real.exp_pos _).le) (one_le_halfMass hb hρ)

theorem contDiff_laplace_growth (hb : 0 < b) (hρ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ) {φ : V → ℝ} (hφ : Continuous φ) {A : ℝ} {j : ℕ}
    (hg : ∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) : ContDiff ℝ ∞ (laplace φ ρ) := by
  obtain ⟨w, hw⟩ := exists_bounded_weight hb hφ hg
  rw [laplace_eq_half hb hρ hw]
  exact contDiff_const.mul (contDiffOn_univ.1 (analyticOnNhd_laplace (half_pos hb) (half_gaussian hb hρ).1 w.continuous.aestronglyMeasurable
    w.norm_coe_le_norm).contDiffOn_of_completeSpace)

end half

/-- the Laplace transforms with a continuous weight of polynomial growth converge with all derivatives -/
theorem tendsto_laplace_growth (hb : 0 < b) (hμ : Tendsto μn atTop (𝓝 μ)) (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn n : Measure V))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn n : Measure V) ≤ C) {φ : V → ℝ} (hφ : Continuous φ) {A : ℝ} {j : ℕ} (hg : ∀ y, |φ y| ≤ A * (1 + ‖y‖) ^ j) (t : V) :
    TendstoContDiffAt ℝ ⊤ (fun n => laplace φ (μn n : Measure V)) (laplace φ (μ : Measure V)) atTop t := by
  obtain ⟨hGμ, -⟩ := gaussian_of_tendsto hμ hG hC
  obtain ⟨w, hw⟩ := exists_bounded_weight hb hφ hg
  -- integrals against the Gaussian converge
  have key : ∀ ψ : V →ᵇ ℝ, Tendsto (fun n => ∫ y, Real.exp (b / 2 * ‖y‖ ^ 2) * ψ y ∂(μn n : Measure V)) atTop
      (𝓝 (∫ y, Real.exp (b / 2 * ‖y‖ ^ 2) * ψ y ∂(μ : Measure V))) := fun ψ =>
    tendsto_integral_of_sq_le hμ hG hC (by fun_prop) (K := ‖ψ‖ ^ 2) (by positivity) fun y => by
      have h1 : ψ y ^ 2 ≤ ‖ψ‖ ^ 2 := by rw [← sq_abs, ← Real.norm_eq_abs]; gcongr; exact ψ.norm_coe_le_norm y
      have h2 : Real.exp (b / 2 * ‖y‖ ^ 2) ^ 2 = Real.exp (b * ‖y‖ ^ 2) := by rw [sq, ← Real.exp_add]; ring_nf
      rw [mul_pow, h2, mul_comm]; gcongr
  have kZ : Tendsto (fun n => halfMass b (μn n : Measure V)) atTop (𝓝 (halfMass b (μ : Measure V))) := by
    simpa [halfMass] using key (BoundedContinuousFunction.const V 1)
  let T : (ρ : ProbabilityMeasure V) → Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (ρ : Measure V) → ProbabilityMeasure V := fun ρ h =>
    ⟨(ρ : Measure V).tilted fun y => b / 2 * ‖y‖ ^ 2, isProbabilityMeasure_tilted (integrable_half hb h)⟩
  have hT : Tendsto (fun n => T (μn n) (hG n)) atTop (𝓝 (T μ hGμ)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun ψ => ?_
    change Tendsto (fun n => ∫ y, ψ y ∂((μn n : Measure V).tilted fun y => b / 2 * ‖y‖ ^ 2)) atTop (𝓝 (∫ y, ψ y ∂((μ : Measure V).tilted fun y => b / 2 * ‖y‖ ^ 2)))
    simp_rw [integral_half]
    exact (key ψ).div kZ (zero_lt_one.trans_le (one_le_halfMass hb hGμ)).ne'
  have h1 := tendsto_laplace (half_pos hb) hT (fun n => (half_gaussian hb (hG n)).1) (fun n => (half_gaussian hb (hG n)).2.trans (hC n)) w t
  have cd : ∀ (ρ : ProbabilityMeasure V) (h : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (ρ : Measure V)), ContDiff ℝ ∞ (laplace w (T ρ h : Measure V)) := fun ρ h =>
    contDiffOn_univ.1 (analyticOnNhd_laplace (half_pos hb) (half_gaussian hb h).1 w.continuous.aestronglyMeasurable w.norm_coe_le_norm).contDiffOn_of_completeSpace
  rw [laplace_eq_half hb hGμ hw]
  simp_rw [fun n => laplace_eq_half hb (hG n) hw]
  exact tendstoContDiffAt_mul (tendstoContDiffAt_constFamily kZ t) h1 (fun _ => contDiff_const) (fun n => cd _ (hG n)) contDiff_const (cd _ hGμ)

end SGF
