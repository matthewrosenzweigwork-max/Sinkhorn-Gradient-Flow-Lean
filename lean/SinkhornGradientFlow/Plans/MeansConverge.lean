module
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import SinkhornGradientFlow.Plans.MeansSubsequence
import SinkhornGradientFlow.Plans.VaryingIntegrand

/-! # Lemma 3.2: convergence of the conditional means

Manuscript, line 1240. Weak convergence of the marginals, convergence of the regularization and a uniform Gaussian
moment of the second marginals give convergence of the conditional means with all derivatives on compact sets. For the
self means no moment of the marginals is needed beyond the second. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- if base points exist in one ball with one bound, the conditional means converge with all derivatives -/
theorem tendsto_condMean_of_base {εn : ℕ → Coeff} {ε : Coeff} {qn rn : ℕ → PTwo V} {q r : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hr : Tendsto (fun n => (rn n : ProbabilityMeasure V)) atTop (𝓝 r)) {b R : ℝ} {C : ℝ≥0∞} (hb : 0 < b)
    (hC : C ≠ ⊤) (H : ∀ n f g, IsDualPair (εn n) (qn n) (rn n) f g → ∃ x₀, ‖x₀‖ ≤ R ∧
      Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / (εn n).1)) (rn n).meas ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂(rowLaw (εn n) (rn n) g x₀) ≤ C) (x : V) :
    TendstoContDiffAt ℝ ⊤ (fun n => condMean (εn n) (qn n) (rn n)) (condMean ε q r) atTop x := by
  refine tendstoContDiffAt_of_subseq (fun ns hns => ?_) x
  choose fn gn h using fun n => exists_isDualPair (εn n) (qn n) (rn n)
  choose xn hxR hx hxC using fun n => H n _ _ (h n)
  have hG : ∀ n, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (rowLaw (εn n) (rn n) (gn n) (xn n)) := fun n =>
    (integrable_iff_lintegral_ne_top b).2 ((hxC n).trans_lt hC.lt_top).ne
  have hCn : ∀ n, ∫ y, Real.exp (b * ‖y‖ ^ 2) ∂(rowLaw (εn n) (rn n) (gn n) (xn n)) ≤ C.toReal := fun n => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (hG n).1]
    exact ENNReal.toReal_mono hC (hxC n)
  obtain ⟨σ, hσ, hlim⟩ := exists_subseq_condMean (hε.comp hns) (hq.comp hns) (hr.comp hns) (fun i => h (ns i)) hb
    (fun i => hxR (ns i)) (fun i => hx (ns i)) (fun i => hG (ns i)) fun i => hCn (ns i)
  exact ⟨σ, hσ.tendsto_atTop, hlim⟩

/-- convergence of `B_{qₙ,νₙ}` -/
theorem tendsto_condMean_of_moment {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    {a : ℝ} (ha : 0 < a) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmom : ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C) (x : V) :
    TendstoContDiffAt ℝ ⊤ (fun n => condMean (εn n) (qn n) (νn n)) (condMean ε q ν) atTop x := by
  obtain ⟨R, -, hR⟩ := exists_closedBall_compl_le hq (δ := 4⁻¹) (by simp)
  have hC1 : C + 1 ≠ ⊤ := by simp [hC]
  refine tendsto_condMean_of_base hε hq hν (R := R) (C := 4 * (C + 1)) ha (ENNReal.mul_ne_top (by simp) hC1)
    (fun n f g h => ?_) x
  refine h.exists_base_le (F := fun z => ENNReal.ofReal (Real.exp (a * ‖z.2‖ ^ 2))) (by fun_prop) (by simp) hC1 ?_ (hR n)
  rw [(isCoupling_optimalPlan (εn n) (qn n) (νn n)).lintegral_comp_snd
    (f := fun y => ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2))) (by fun_prop)]
  exact (hmom n).trans le_self_add

/-- convergence of `B_{qₙ,qₙ}`; no moment bound is needed -/
theorem tendsto_condMean_self {εn : ℕ → Coeff} {ε : Coeff} {qn : ℕ → PTwo V} {q : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q)) (x : V) :
    TendstoContDiffAt ℝ ⊤ (fun n => condMean (εn n) (qn n) (qn n)) (condMean ε q q) atTop x := by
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
  refine tendsto_condMean_of_base hε hq hq (R := R) (half_pos ha) hC (fun n f g h => ?_) x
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

theorem conditional_means_converge {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C) :
    (∀ n, (∀ f g, IsDualPair (εn n) (qn n) (νn n) f g → ∀ x, RowFinite (εn n) (νn n) g x) ∧
      ∀ f g, IsDualPair (εn n) (qn n) (qn n) f g → ∀ x, RowFinite (εn n) (qn n) g x) ∧
    (∀ n, AnalyticOnNhd ℝ (condMean (εn n) (qn n) (νn n)) univ ∧
      AnalyticOnNhd ℝ (condMean (εn n) (qn n) (qn n)) univ) ∧
    TendstoLocallySmoothly (fun n => condMean (εn n) (qn n) (νn n)) (condMean ε q ν) ∧
    TendstoLocallySmoothly (fun n => condMean (εn n) (qn n) (qn n)) (condMean ε q q) := by
  obtain ⟨a, ha, C, hC⟩ := hmom
  have hG : ∀ n, HasGaussianMoment (νn n).meas := fun n =>
    ⟨a, ha, (integrable_iff_lintegral_ne_top a).2 ((hC n).trans_lt ENNReal.coe_lt_top).ne⟩
  have h1 := tendsto_condMean_of_moment hε hq hν ha ENNReal.coe_ne_top hC
  have h2 := tendsto_condMean_self hε hq
  have hGν : HasGaussianMoment ν.meas := by
    have hi := fun n => (integrable_iff_lintegral_ne_top (μ := (νn n).meas) a).2
      ((hC n).trans_lt ENNReal.coe_lt_top).ne
    refine ⟨a, ha, (gaussian_of_tendsto hν (C := (C : ℝ≥0∞).toReal) hi fun n => ?_).1⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (hi n).1]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hC n)
  have hs : ∀ {r : PTwo V}, HasGaussianMoment r.meas ∨ r = q → ContDiff ℝ ∞ (condMean ε q r) := fun hr =>
    contDiffOn_univ.1 (analyticOnNhd_condMean ε hr).contDiffOn_of_completeSpace
  exact ⟨fun n => ⟨fun f g h => h.rowFinite (Or.inl (hG n)), fun f g h => h.rowFinite (Or.inr rfl)⟩,
    fun n => ⟨analyticOnNhd_condMean _ (Or.inl (hG n)), analyticOnNhd_condMean _ (Or.inr rfl)⟩,
    (tendstoLocallySmoothly_iff (hs (Or.inl hGν))).2 h1, (tendstoLocallySmoothly_iff (hs (Or.inr rfl))).2 h2⟩

end SGF
