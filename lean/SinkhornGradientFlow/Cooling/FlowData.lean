module
public import SinkhornGradientFlow.Cooling.Jacobian
public import SinkhornGradientFlow.Cooling.Moment

/-! # The characteristics of a flow, collected (l. 10677–10699) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolText
open CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {e : ℝ → Coeff} {p : PTwo V} {q : ℝ → PTwo V}

/-- the characteristics of a flow, with the bounds of their divergence -/
theorem exists_flow_data (hp : HasGaussianMoment p.meas) (he : AntitoneOn (fun t => (e t).1) (Ici 0)) (hq : IsFlow e p q) :
    ContinuousOn q (Ici 0) ∧ (∃ M : ℝ, ∀ t ≥ 0, ∫ x, ‖x‖ ^ 2 ∂(q t).meas ≤ M) ∧
    ∃ Φ : ℝ → V → V, (∀ x, Φ 0 x = x) ∧ (∀ T ≥ 0, ∀ x, Solves (curveVel e q p) T fun t => Φ t x) ∧
      ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ) ∧ (∀ t ≥ 0, Function.Injective (Φ t)) ∧
      (∀ t ≥ 0, (q t).meas = (q 0).meas.map (Φ t)) ∧
      (∀ x, ∀ t ≥ 0, IntervalIntegrable (fun s => velocity (e s) (q s) p (Φ s x)) volume 0 t ∧ Φ t x = x + ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (Φ s x)) ∧
      ∀ T r : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, ∀ x, ‖x‖ ≤ r → |divergence (curveVel e q p s) (Φ s x)| ≤ B := by
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq
  have hqc : ContinuousOn q (Ici 0) := (continuous_lawOf.comp_continuousOn hX.continuousOn).congr hqX
  obtain ⟨M, hM⟩ := (cooling_moment hp e he hX).2.2
  refine ⟨hqc, ⟨M ^ 2, fun t ht => ?_⟩, ?_⟩
  · rw [hqX t ht, ← norm_sq_eq_integral_lawOf]
    gcongr
    exact hM t ht
  obtain ⟨-, Φ, h0, hcont, hint, huniq, hlaw⟩ := prescribed_characteristics.{0} hp e he hqc
  obtain ⟨C, K, hCK⟩ := exists_field_constants hp e hqc
  have hm := stronglyMeasurable_curveVel hp he hqc
  have hg : ∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖curveVel e q p t x‖ ≤ C T * (1 + ‖x‖) := fun T t ht => (hCK T t ht _ (cut_mem he ht.2)).1
  have hL : ∀ T R, ∀ t ∈ Icc 0 T, LipschitzOnWith (K T R) (curveVel e q p t) (Metric.closedBall 0 R) :=
    fun T R t ht => ((hCK T t ht _ (cut_mem he ht.2)).2 R).1
  obtain ⟨Ψ, g0, gsol, -, -, ginj⟩ := exists_characteristics hm hg hL
  have hcongr (y : ℝ → V) {t : ℝ} (ht : 0 ≤ t) :
      ∫ s in (0 : ℝ)..t, velocity (e s) (q s) p (y s) = ∫ s in (0 : ℝ)..t, curveVel e q p s (y s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [curveVel_of_nonneg hs.1]
  have heq (t : ℝ) (ht : 0 ≤ t) (x : V) : Ψ t x = Φ t x := by
    have := huniq t ht (fun s => Ψ s x) (gsol t ht x).1 (fun s hs => by rw [hcongr _ hs.1]; exact (gsol t ht x).2 s hs) t ⟨ht, le_rfl⟩
    rwa [g0] at this
  have hsol : ∀ T ≥ 0, ∀ x, Solves (curveVel e q p) T fun t => Φ t x := fun T hT x => by
    refine ⟨hcont.comp (f := fun t => (t, x)) (by fun_prop) fun t ht => ⟨ht.1, mem_univ x⟩, fun t ht => ?_⟩
    have h1 := (hint x t ht.1).2
    rw [hcongr _ ht.1] at h1
    simp only [h0]
    exact h1
  refine ⟨Φ, h0, hsol, hcont, fun t ht x y hxy => ginj t ht (by rw [heq t ht, heq t ht]; exact hxy),
    fun t ht => (hlaw Ω P X hX hqX t ht).2, hint, fun T r => ?_⟩
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, le_rfl, fun s hs => absurd (hs.1.trans hs.2) (not_le.2 hT)⟩
  obtain ⟨S, hS, hmem⟩ := exists_compact_params (e := e) hqc T
  obtain ⟨B, hB⟩ := (hS.prod (isCompact_closedBall (0 : V) ((1 + r) * Real.exp (C T * T)))).exists_bound_of_continuousOn
    (continuous_divergence_triple hp).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s hs x hx => ?_⟩
  have h3 := (hsol T hT x).one_add_norm_le hm hg ⟨le_rfl, hT⟩ hs
  rw [h0] at h3
  have h4 : (1 + ‖x‖) * Real.exp (C T * T) ≤ (1 + r) * Real.exp (C T * T) := by gcongr
  exact (hB ((cut e s, q (max s 0)), Φ s x) ⟨hmem s hs _ (cut_mem he hs.2), mem_closedBall_zero_iff.2 (by linarith)⟩).trans (le_max_left _ _)

end SGF.CoolText
