module
public import SinkhornGradientFlow.Plans.Tilt
public import SinkhornGradientFlow.Plans.SmoothConvergence

/-! # Weak convergence with Gaussian moments

Tools for Lemma 3.2 of the manuscript (line 1240). If probability measures converge weakly and have a uniform Gaussian
moment, then the integrals `∫ e^{t·y} w(y) dμₙ(y)` with a bounded continuous weight and the means of the tilted laws
converge with all their derivatives in `t`, uniformly on compact sets. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μn : ℕ → ProbabilityMeasure V} {μ : ProbabilityMeasure V} {b C : ℝ}

/-- the Gaussian moment passes to the weak limit -/
theorem gaussian_of_tendsto (hμ : Tendsto μn atTop (𝓝 μ))
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn n : Measure V))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn n : Measure V) ≤ C) :
    Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μ : Measure V) ∧
      ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μ : Measure V) ≤ C := by
  have hC0 : 0 ≤ C := (integral_nonneg fun y => (Real.exp_pos _).le).trans (hC 0)
  have h0 : ∀ y : V, 0 ≤ Real.exp (b * ‖y‖ ^ 2) := fun y => (Real.exp_pos _).le
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂(μ : Measure V) ≤ ENNReal.ofReal C := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (by fun_prop) h0
      fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
    obtain ⟨n, hn⟩ := hc.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hG n) (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have h2 : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μ : Measure V) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ h0)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hC0).1 h1

/-- weak convergence tests continuous functions whose square is controlled by a uniform exponential moment -/
theorem tendsto_integral_of_sq_le (hμ : Tendsto μn atTop (𝓝 μ))
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn n : Measure V))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn n : Measure V) ≤ C) {φ : V → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : 0 ≤ K) (hφK : ∀ y, φ y ^ 2 ≤ K * Real.exp (b * ‖y‖ ^ 2)) :
    Tendsto (fun n => ∫ y, φ y ∂(μn n : Measure V)) atTop (𝓝 (∫ y, φ y ∂(μ : Measure V))) := by
  obtain ⟨hGμ, hCμ⟩ := gaussian_of_tendsto hμ hG hC
  have hC0 : 0 ≤ C := (integral_nonneg fun y => (Real.exp_pos _).le).trans (hC 0)
  -- the truncation error is uniformly small
  let ψ : ℝ → V →ᵇ ℝ := fun L => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => max (-|L|) (min (φ y) |L|)) (by fun_prop) |L| fun y => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg L]) (min_le_right _ _)⟩
  have hψ : ∀ L y, ψ L y = max (-|L|) (min (φ y) |L|) := fun L y => rfl
  have herr : ∀ L > 0, ∀ ρ : Measure V, IsProbabilityMeasure ρ → Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ →
      ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂ρ ≤ C → |∫ y, φ y ∂ρ - ∫ y, ψ L y ∂ρ| ≤ K * C / L := by
    intro L hL ρ _ hρ hρC
    have hb1 : ∀ y, |φ y - ψ L y| ≤ K / L * Real.exp (b * ‖y‖ ^ 2) := by
      intro y
      have h1 : |φ y - ψ L y| ≤ φ y ^ 2 / L := by
        rw [hψ, abs_of_pos hL, le_div_iff₀ hL]
        rcases le_total (φ y) L with h | h
        · rw [min_eq_left h]
          rcases le_total (-L) (φ y) with h' | h'
          · rw [max_eq_right h', sub_self, abs_zero, zero_mul]; positivity
          · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith
        · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith
      refine h1.trans ?_
      rw [div_mul_eq_mul_div]
      gcongr
      exact hφK y
    have hψi : Integrable (fun y => ψ L y) ρ := (ψ L).integrable ρ
    have hd : Integrable (fun y => φ y - ψ L y) ρ :=
      (hρ.const_mul (K / L)).mono' (by fun_prop) (ae_of_all _ hb1)
    have hφi : Integrable φ ρ := (hd.add hψi).congr (ae_of_all _ fun y => by simp)
    rw [← integral_sub hφi hψi, ← Real.norm_eq_abs]
    calc _ ≤ ∫ y, K / L * Real.exp (b * ‖y‖ ^ 2) ∂ρ := norm_integral_le_of_norm_le (hρ.const_mul _) (ae_of_all _ hb1)
      _ = K / L * ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂ρ := integral_const_mul _ _
      _ ≤ K / L * C := by gcongr
      _ = K * C / L := by ring
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨L, hL, hLδ⟩ : ∃ L > 0, K * C / L < δ / 3 := by
    refine ⟨(K * C + 1) / (δ / 3), by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity), mul_div_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ (ψ L)) (δ / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := herr L hL _ inferInstance (hG n) (hC n)
  have h2 := herr L hL _ inferInstance hGμ hCμ
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- the weighted Laplace transforms converge with all derivatives -/
theorem tendsto_laplace (hb : 0 < b) (hμ : Tendsto μn atTop (𝓝 μ))
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn n : Measure V))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn n : Measure V) ≤ C) (w : V →ᵇ ℝ) (t : V) :
    TendstoContDiffAt ℝ ⊤ (fun n => laplace w (μn n : Measure V)) (laplace w (μ : Measure V)) atTop t := by
  have hC0 : 0 ≤ C := (integral_nonneg fun y => (Real.exp_pos _).le).trans (hC 0)
  have hw : ∀ ρ : Measure V, AEStronglyMeasurable w ρ := fun ρ => w.continuous.aestronglyMeasurable
  refine tendstoContDiffAt_of_bounded
    (fun n => contDiffOn_univ.1 (analyticOnNhd_laplace hb (hG n) (hw _) w.norm_coe_le_norm).contDiffOn_of_completeSpace)
    (fun k R => ⟨k.factorial * (‖w‖ * (Real.exp ((|R| + 1) ^ 2 / (4 * b)) * C)), fun n x hx => ?_⟩)
    (fun x => ?_) t
  · refine (norm_iteratedFDeriv_laplace_le hb (hG n) (hw _) w.norm_coe_le_norm k x).trans ?_
    have := hx.trans (le_abs_self R)
    gcongr
    exact hC n
  · refine tendsto_integral_of_sq_le hμ hG hC (φ := fun y => Real.exp ⟪x, y⟫ * w y) (by fun_prop)
      (K := ‖w‖ ^ 2 * Real.exp ((‖(2 : ℝ) • x‖ + 0) ^ 2 / (4 * b))) (by positivity) fun y => ?_
    have h1 := exp_inner_add_le hb ((2 : ℝ) • x) y 0
    rw [zero_mul, add_zero, inner_smul_left, conj_trivial, two_mul, Real.exp_add] at h1
    have h2 : w y ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      gcongr
      exact w.norm_coe_le_norm y
    calc _ = w y ^ 2 * (Real.exp ⟪x, y⟫ * Real.exp ⟪x, y⟫) := by ring
      _ ≤ ‖w‖ ^ 2 * (Real.exp ((‖(2 : ℝ) • x‖ + 0) ^ 2 / (4 * b)) * Real.exp (b * ‖y‖ ^ 2)) := by gcongr
      _ = _ := by ring

theorem tendsto_laplace_one (hb : 0 < b) (hμ : Tendsto μn atTop (𝓝 μ))
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn n : Measure V))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn n : Measure V) ≤ C) (t : V) :
    TendstoContDiffAt ℝ ⊤ (fun n => laplace (fun _ => 1) (μn n : Measure V))
      (laplace (fun _ => 1) (μ : Measure V)) atTop t :=
  tendsto_laplace hb hμ hG hC (BoundedContinuousFunction.const V 1) t

theorem contDiff_laplace_one {ρ : Measure V} (hb : 0 < b) (hρ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ) :
    ContDiff ℝ ∞ (laplace (fun _ => 1) ρ) :=
  contDiffOn_univ.1 (analyticOnNhd_laplace hb hρ aestronglyMeasurable_const (M := 1) (by simp)).contDiffOn_of_completeSpace

/-- the means of the tilted laws converge with all derivatives -/
theorem tendsto_tiltMean (hb : 0 < b) (hμ : Tendsto μn atTop (𝓝 μ))
    (hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (μn n : Measure V))
    (hC : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(μn n : Measure V) ≤ C) (t : V) :
    TendstoContDiffAt ℝ ⊤ (fun n => tiltMean (μn n : Measure V)) (tiltMean (μ : Measure V)) atTop t := by
  obtain ⟨hGμ, hCμ⟩ := gaussian_of_tendsto hμ hG hC
  have hlog : ∀ {ρ : Measure V} [IsProbabilityMeasure ρ], Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ →
      ContDiff ℝ ∞ fun t => Real.log (laplace (fun _ => 1) ρ t) := fun hρ =>
    (contDiff_laplace_one hb hρ).log fun t => (laplace_one_pos hb hρ t).ne'
  have h1 : ∀ t, TendstoContDiffAt ℝ ⊤ (fun n => Real.log ∘ laplace (fun _ => 1) (μn n : Measure V))
      (Real.log ∘ laplace (fun _ => 1) (μ : Measure V)) atTop t := by
    intro t
    have hp : ∀ {ρ : Measure V} [IsProbabilityMeasure ρ], Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) ρ → ∀ t,
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log (laplace (fun _ => 1) ρ t) := fun hρ t =>
      Real.contDiffAt_log.2 (laplace_one_pos hb hρ t).ne'
    exact (hp hGμ t).tendstoContDiffAt_const.comp (tendsto_laplace_one hb hμ hG hC t)
      (Eventually.of_forall fun z => hp (hG _) _)
      (Eventually.of_forall fun z => (contDiff_laplace_one hb (hG _)).contDiffAt) (hp hGμ t)
      (contDiff_laplace_one hb hGμ).contDiffAt
  have h2 := (h1 t).fderiv_right (m := ⊤) le_rfl
  have hr : ContDiff ℝ ∞ (riesz (V := V)) := riesz.contDiff
  have h3 := (hr.contDiffAt.tendstoContDiffAt_const).comp h2 (Eventually.of_forall fun _ => hr.contDiffAt)
    (Eventually.of_forall fun z => ((hlog (hG _)).fderiv_right (m := ∞) le_rfl).contDiffAt) hr.contDiffAt
    ((hlog hGμ).fderiv_right (m := ∞) le_rfl).contDiffAt
  rw [tiltMean_eq hb hGμ]
  simp_rw [fun n => tiltMean_eq hb (hG n)]
  exact h3

end SGF
