module
public import SinkhornGradientFlow.DefsB.Rest2
import SinkhornGradientFlow.Flow.RowIntegrals
import SinkhornGradientFlow.Plans.VaryingIntegrand
import SinkhornGradientFlow.Plans.LaplaceConvergence
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Flow.RowCov

/-! # Weak convergence of the optimal plans

Manuscript, lines 2689–2696 and 2744–2747, in the proof of Lemma 3.2: under its hypotheses the plans `π_{qₙ,νₙ}` and `π_{qₙ,qₙ}` converge weakly to the
plans of the limits. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SGF.CoverText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- convergence of points and weak convergence of laws, tested with a bounded continuous function of both -/
theorem tendsto_integral_pair {ι : Type*} {L : Filter ι} {X : ι → V} {x : V} {ρ : ι → Measure V} [hρi : ∀ i, IsProbabilityMeasure (ρ i)] {ρ₀ : Measure V}
    [IsProbabilityMeasure ρ₀] (hX : Tendsto X L (𝓝 x)) (hρ : ∀ ψ : V →ᵇ ℝ, Tendsto (fun i => ∫ y, ψ y ∂ρ i) L (𝓝 (∫ y, ψ y ∂ρ₀))) (φ : (V × V) →ᵇ ℝ) :
    Tendsto (fun i => ∫ y, φ (X i, y) ∂ρ i) L (𝓝 (∫ y, φ (x, y) ∂ρ₀)) := by
  let R : ι → ProbabilityMeasure V := fun i => ⟨ρ i, hρi i⟩
  let R₀ : ProbabilityMeasure V := ⟨ρ₀, inferInstance⟩
  have h1 : Tendsto R L (𝓝 R₀) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hρ
  have h2 : Tendsto (fun i => diracProba (X i)) L (𝓝 (diracProba x)) := (continuous_diracProba.tendsto x).comp hX
  have h3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    ((ProbabilityMeasure.continuous_prod.tendsto (diracProba x, R₀)).comp (h2.prodMk_nhds h1)) φ
  have e : ∀ (z : V) (P : ProbabilityMeasure V), ∫ w, φ w ∂((diracProba z).prod P : Measure (V × V)) = ∫ y, φ (z, y) ∂(P : Measure V) := fun z P => by
    have : ((diracProba z).prod P : Measure (V × V)) = (Measure.dirac z).prod (P : Measure V) := rfl
    rw [this, Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable φ.continuous.aestronglyMeasurable]
  simp only [Function.comp_def, e] at h3
  exact h3

/-- the integral of a bounded continuous function against the optimal plan, by the conditional laws -/
theorem integral_optimalPlan {ε : Coeff} {q r : PTwo V} {f g : V → ℝ} (h : IsDualPair ε q r f g) (φ : (V × V) →ᵇ ℝ) :
    ∫ z, φ z ∂optimalPlan ε q r = ∫ x, ∫ y, φ (x, y) ∂rowLaw ε r g x ∂q.meas := by
  rw [h.optimalPlan_eq_compProd, Measure.integral_compProd]
  · rfl
  · rw [← h.optimalPlan_eq_compProd]; exact φ.integrable _

theorem plan_tendsto_of_base {εn : ℕ → Coeff} {ε : Coeff} {qn rn : ℕ → PTwo V} {q r : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hr : Tendsto (fun n => (rn n : ProbabilityMeasure V)) atTop (𝓝 r)) {b R : ℝ} {C : ℝ≥0∞} (hb : 0 < b)
    (hC : C ≠ ⊤) (H : ∀ n f g, IsDualPair (εn n) (qn n) (rn n) f g → ∃ x₀, ‖x₀‖ ≤ R ∧
      Integrable (fun y => Real.exp ((⟪x₀, y⟫ - g y) / (εn n).1)) (rn n).meas ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂(rowLaw (εn n) (rn n) g x₀) ≤ C)
    (m : ∀ n, HasGaussianMoment (rn n).meas ∨ rn n = qn n) (m0 : HasGaussianMoment r.meas ∨ r = q) (φ : (V × V) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, φ z ∂optimalPlan (εn n) (qn n) (rn n)) atTop (𝓝 (∫ z, φ z ∂optimalPlan ε q r)) := by
  choose fn gn h using fun n => exists_isDualPair (εn n) (qn n) (rn n)
  obtain ⟨f, g, h0⟩ := exists_isDualPair ε q r
  have pn : ∀ n x, IsProbabilityMeasure (rowLaw (εn n) (rn n) (gn n) x) := fun n x => (h n).isProbabilityMeasure_rowLaw (m n) x
  have p0 : ∀ x, IsProbabilityMeasure (rowLaw ε r g x) := fun x => h0.isProbabilityMeasure_rowLaw m0 x
  have lim : ∀ ψ : V →ᵇ ℝ, ContDiff ℝ ∞ (fun x => ∫ y, ψ y ∂rowLaw ε r g x) ∧ ∀ x, TendstoContDiffAt ℝ ⊤
      (fun n x => ∫ y, ψ y ∂rowLaw (εn n) (rn n) (gn n) x) (fun x => ∫ y, ψ y ∂rowLaw ε r g x) atTop x := fun ψ =>
    tendsto_rowLaw_of_base hε hq hr hb hC H h h0 ψ.continuous (A := ‖ψ‖) (j := 0) fun y => by simpa using ψ.norm_coe_le_norm y
  have bd : ∀ (ρ : Measure V) [IsProbabilityMeasure ρ] (x : V), |∫ y, φ (x, y) ∂ρ| ≤ ‖φ‖ := fun ρ _ x => by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := fun y => φ (x, y)) (ae_of_all _ fun y => φ.norm_coe_le_norm (x, y))
  let G : V →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∫ y, φ (x, y) ∂rowLaw ε r g x)
    (continuous_iff_continuousAt.2 fun x => tendsto_integral_pair (X := id) tendsto_id (fun ψ => (lim ψ).1.continuous.tendsto x) φ) ‖φ‖ fun x => bd _ x
  have key := tendsto_integral_varying hq (H := fun n x => ∫ y, φ (x, y) ∂rowLaw (εn n) (rn n) (gn n) x) (G := G) (M := ‖φ‖)
    (fun n => (φ.continuous.measurable.stronglyMeasurable.integral_kernel_prod_right' (κ := rowKernel (εn n) (rn n) (h n).measurable_right)).measurable)
    (fun n x => bd _ x) (fun x => bd _ x) fun x => tendsto_integral_pair (ι := ℕ × V) (X := Prod.snd) (ρ := fun p => rowLaw (εn p.1) (rn p.1) (gn p.1) p.2)
      tendsto_snd (fun ψ => ((lim ψ).2 x).tendsto) φ
  rw [integral_optimalPlan h0]
  simp_rw [fun n => integral_optimalPlan (h n) φ]
  exact key

/-- **l. 2689-2696 and 2744-2747**: the optimal plans converge weakly, under the hypotheses of Lemma 3.2 -/
theorem optimalPlan_tendsto {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V} (hε : Tendsto εn atTop (𝓝 ε))
    (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν))
    (hmom : ∃ a > 0, ∃ C : ℝ≥0, ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ C) (φ : (V × V) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, φ z ∂optimalPlan (εn n) (qn n) (νn n)) atTop (𝓝 (∫ z, φ z ∂optimalPlan ε q ν)) ∧
      Tendsto (fun n => ∫ z, φ z ∂optimalPlan (εn n) (qn n) (qn n)) atTop (𝓝 (∫ z, φ z ∂optimalPlan ε q q)) := by
  obtain ⟨a, ha, C, hC⟩ := hmom
  obtain ⟨R, C₁, h1, H1⟩ := exists_base_moment (εn := εn) hq ENNReal.coe_ne_top hC
  obtain ⟨b, R', C₂, hb, h2, H2⟩ := exists_base_self hε hq
  have hi := fun n => (integrable_iff_lintegral_ne_top (μ := (νn n).meas) a).2 ((hC n).trans_lt ENNReal.coe_lt_top).ne
  have hGν : HasGaussianMoment ν.meas := by
    refine ⟨a, ha, (gaussian_of_tendsto hν (C := (C : ℝ≥0∞).toReal) hi fun n => ?_).1⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (hi n).1]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hC n)
  exact ⟨plan_tendsto_of_base hε hq hν ha h1 H1 (fun n => .inl ⟨a, ha, hi n⟩) (.inl hGν) φ,
    plan_tendsto_of_base hε hq hq hb h2 H2 (fun n => .inr rfl) (.inr rfl) φ⟩

end SGF.CoverText
