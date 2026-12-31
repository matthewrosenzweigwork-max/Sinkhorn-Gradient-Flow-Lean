module
public import SinkhornGradientFlow.Plans.MeansConverge
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import Mathlib.Analysis.Calculus.MeanValue
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-! # Regularity of the velocity field along a continuous curve of laws

Joint continuity of the velocity and of its spatial derivative (lines 3079–3086 of the manuscript), from Lemma 3.2.
Local bounds suffice below, so the growth estimate (rowgrowth) is not needed. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {ε : T → Coeff}
  {q : T → PTwo V} {p : PTwo V}

/-- continuity in a parameter and the position, from convergence along sequences of parameters -/
theorem continuous_of_tendstoContDiffAt {F : T → V → V}
    (h : ∀ (t : T) (tn : ℕ → T), Tendsto tn atTop (𝓝 t) → ∀ x, TendstoContDiffAt ℝ ⊤ (fun n => F (tn n)) (F t) atTop x) :
    Continuous (Function.uncurry F) ∧ Continuous fun z : T × V => fderiv ℝ (F z.1) z.2 := by
  constructor <;> refine SeqContinuous.continuous fun zn z hz => ?_
  · have h1 := ((continuous_fst.tendsto z).comp hz)
    have h2 := ((continuous_snd.tendsto z).comp hz)
    exact (h z.1 _ h1 z.2).tendsto.comp (tendsto_id.prodMk h2)
  · have h1 := ((continuous_fst.tendsto z).comp hz)
    have h2 := ((continuous_snd.tendsto z).comp hz)
    exact ((h z.1 _ h1 z.2).tendsto_fderiv le_top).comp (tendsto_id.prodMk h2)

theorem tendsto_prob_of_continuous (hq : Continuous q) {t : T} {tn : ℕ → T} (h : Tendsto tn atTop (𝓝 t)) :
    Tendsto (fun n => (q (tn n) : ProbabilityMeasure V)) atTop (𝓝 (q t)) :=
  ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto (q t)).comp ((hq.tendsto t).comp h)

theorem continuous_condMean_target (hε : Continuous ε) (hq : Continuous q) (hp : HasGaussianMoment p.meas) :
    Continuous (Function.uncurry fun t => condMean (ε t) (q t) p) ∧
      Continuous fun z : T × V => fderiv ℝ (condMean (ε z.1) (q z.1) p) z.2 := by
  obtain ⟨a, ha, hi⟩ := hp
  refine continuous_of_tendstoContDiffAt (F := fun t => condMean (ε t) (q t) p) fun t tn ht x => ?_
  have hC : ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p.meas ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 hi
  exact tendsto_condMean_of_moment (νn := fun _ => p) ((hε.tendsto t).comp ht) (tendsto_prob_of_continuous hq ht)
    tendsto_const_nhds ha hC (fun _ => le_rfl) x

theorem continuous_condMean_self (hε : Continuous ε) (hq : Continuous q) :
    Continuous (Function.uncurry fun t => condMean (ε t) (q t) (q t)) ∧
      Continuous fun z : T × V => fderiv ℝ (condMean (ε z.1) (q z.1) (q z.1)) z.2 :=
  continuous_of_tendstoContDiffAt (F := fun t => condMean (ε t) (q t) (q t)) fun _ _ ht x =>
    tendsto_condMean_self ((hε.tendsto _).comp ht) (tendsto_prob_of_continuous hq ht) x

/-- the velocity is jointly continuous -/
theorem continuous_uncurry_velocity (hε : Continuous ε) (hq : Continuous q) (hp : HasGaussianMoment p.meas) :
    Continuous (Function.uncurry fun t => velocity (ε t) (q t) p) :=
  (continuous_condMean_target hε hq hp).1.sub (continuous_condMean_self hε hq).1

theorem differentiable_velocity (ε : Coeff) (q : PTwo V) (hp : HasGaussianMoment p.meas) :
    Differentiable ℝ (velocity ε q p) := fun x => (analyticOnNhd_velocity ε q hp x (mem_univ x)).differentiableAt

/-- the spatial derivative of the velocity is jointly continuous -/
theorem continuous_fderiv_velocity (hε : Continuous ε) (hq : Continuous q) (hp : HasGaussianMoment p.meas) :
    Continuous fun z : T × V => fderiv ℝ (velocity (ε z.1) (q z.1) p) z.2 := by
  have e : (fun z : T × V => fderiv ℝ (velocity (ε z.1) (q z.1) p) z.2) = fun z =>
      fderiv ℝ (condMean (ε z.1) (q z.1) p) z.2 - fderiv ℝ (condMean (ε z.1) (q z.1) (q z.1)) z.2 := by
    funext z
    exact fderiv_sub (analyticOnNhd_condMean _ (Or.inl hp) z.2 (mem_univ _)).differentiableAt
      (analyticOnNhd_condMean _ (Or.inr rfl) z.2 (mem_univ _)).differentiableAt
  rw [e]
  exact (continuous_condMean_target hε hq hp).2.sub (continuous_condMean_self hε hq).2

/-- the velocity is Lipschitz on balls, uniformly for parameters in a compact set -/
theorem exists_lipschitzOnWith_velocity (hε : Continuous ε) (hq : Continuous q) (hp : HasGaussianMoment p.meas)
    {S : Set T} (hS : IsCompact S) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ S, LipschitzOnWith K (velocity (ε t) (q t) p) (Metric.closedBall 0 R) := by
  obtain ⟨C, hC⟩ := (hS.prod (isCompact_closedBall (0 : V) R)).exists_bound_of_continuousOn
    (continuous_fderiv_velocity hε hq hp).continuousOn
  refine ⟨C.toNNReal, fun t ht => (convex_closedBall (0 : V) R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => differentiable_velocity (ε t) (q t) hp x) fun x hx => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC (t, x) ⟨ht, hx⟩).trans (Real.le_coe_toNNReal C)

end SGF
