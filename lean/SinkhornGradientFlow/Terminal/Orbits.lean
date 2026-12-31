module
public import SinkhornGradientFlow.Terminal.Scaled
import SinkhornGradientFlow.Empirical.Descent
import SinkhornGradientFlow.Functional.Lojasiewicz.Convergence
import TauCeti.Analysis.ODE.APrioriBound
import TauCeti.Analysis.Calculus.Morse.GradientFlow

/-! # Descent, global existence and convergence of the positions

Manuscript, Section 6.2, lines 8245–8306. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Gradient
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

theorem descentConst_pos (N : ℕ) [NeZero N] : 0 < descentConst N := by
  have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)
  unfold descentConst; linarith

theorem avgNorm_smul (h : ℝ) (X : Fin N → V) : avgNorm (h • X) = |h| * avgNorm X := by
  rw [← norm_scaled, ← norm_scaled, map_smul, norm_smul, Real.norm_eq_abs]

theorem avgNorm_eq_zero {X : Fin N → V} (h : avgNorm X = 0) : X = 0 := by
  have h1 : scaled X = 0 := norm_eq_zero.1 ((norm_scaled X).trans h)
  rw [← unscaled_scaled X, h1, map_zero]

variable (ε : Coeff) {ν : PTwo V}

/-- **(sc:descent)**, discrete time: for `0 < h < L_N⁻¹` the energy decreases by at least
`h/2 ‖∇E(X)‖₂² = ½ ‖∇E(X)‖₂ ‖X⁺ - X‖₂` in one step -/
theorem energy_descent_step (ν : PTwo V) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) (X : Fin N → V) :
    h / 2 * avgNorm (posVelocity ε ν X) ^ 2 ≤
        sinkhornDiv ε (empirical X) ν - sinkhornDiv ε (empirical (particleStep ε ν h X)) ν ∧
      h / 2 * avgNorm (posVelocity ε ν X) ^ 2 =
        1 / 2 * avgNorm (posVelocity ε ν X) * avgNorm (particleStep ε ν h X - X) := by
  have hL : h * descentConst N < 1 := by
    have := mul_lt_mul_of_pos_right hh' (descentConst_pos N)
    rwa [inv_mul_cancel₀ (descentConst_pos N).ne'] at this
  constructor
  · have h1 := (empirical_descent ε (N := N) ν).2 X h hh
    rw [avgNorm_sq]
    change _ ≤ -h * (1 - h * descentConst N / 2) * ((N : ℝ)⁻¹ * ∑ i, ‖posVelocity ε ν X i‖ ^ 2) at h1
    have h0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, ‖posVelocity ε ν X i‖ ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hh.le h0) (sub_nonneg.2 hL.le)]
  · rw [particleStep_eq, add_sub_cancel_left, avgNorm_smul, abs_of_pos hh]
    ring

/-- the evolution in continuous time in the coordinates `X/√N` -/
theorem hasDerivWithinAt_scaled (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V} {t : ℝ} {s : Set ℝ} :
    HasDerivWithinAt x (posVelocity ε ν (x t)) s t ↔
      HasDerivWithinAt (fun t => scaled (x t)) (-∇ (scaledEnergy ε ν) (scaled (x t))) s t := by
  rw [gradient_scaledEnergy ε hν, neg_neg, unscaled_scaled]
  refine ⟨fun h => HasFDerivAt.comp_hasDerivWithinAt (f := x) t (scaled (N := N) (V := V)).hasFDerivAt h, fun h => ?_⟩
  simpa [Function.comp_def] using unscaled.hasFDerivAt.comp_hasDerivWithinAt t h

/-- **(sc:descent)**, continuous time: `-dE(X(t))/dt = ‖∇E(X(t))‖₂² = ‖∇E(X(t))‖₂ ‖X'(t)‖₂` -/
theorem energy_descent_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V} {v : Fin N → V} {t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x v s t) (hv : v = posVelocity ε ν (x t)) :
    HasDerivWithinAt (fun t => sinkhornDiv ε (empirical (x t)) ν) (-avgNorm (posVelocity ε ν (x t)) ^ 2) s t ∧
      avgNorm (posVelocity ε ν (x t)) ^ 2 = avgNorm (posVelocity ε ν (x t)) * avgNorm v := by
  subst hv
  refine ⟨?_, sq _⟩
  have h1 := (hasGradientAt_scaledEnergy ε hν (scaled (x t))).hasFDerivAt.comp_hasDerivWithinAt t
    (scaled.hasFDerivAt.comp_hasDerivWithinAt t hx)
  simp only [Function.comp_def, scaledEnergy_scaled, unscaled_scaled, InnerProductSpace.toDual_apply_apply, inner_neg_left,
    real_inner_self_eq_norm_sq, norm_scaled] at h1
  exact h1

/-- the iterates stay in a bounded set -/
theorem exists_norm_scaled_le_of_step (ν : PTwo V) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹) {X : ℕ → Fin N → V}
    (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) : ∃ R, ∀ k, ‖scaled (X k)‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isBounded_sublevel (N := N) ε ν (sinkhornDiv ε (empirical (X 0)) ν)).exists_norm_le
  have h1 : Antitone fun k => sinkhornDiv ε (empirical (X k)) ν := antitone_nat_of_succ_le fun k => by
    have h2 := (energy_descent_step ε ν hh hh' (X k)).1
    have h3 : 0 ≤ h / 2 * avgNorm (posVelocity ε ν (X k)) ^ 2 := by positivity
    simp only [hX k]; linarith
  exact ⟨R, fun k => hR _ (by simpa using h1 (Nat.zero_le k))⟩

/-- **the iterates converge** -/
theorem exists_tendsto_of_step (hν : ν.meas.support.Finite) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹)
    {X : ℕ → Fin N → V} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) : ∃ Y, Tendsto X atTop (𝓝 Y) := by
  obtain ⟨R, hR⟩ := exists_norm_scaled_le_of_step ε ν hh hh' hX
  have e1 : ∀ k, ‖∇ (scaledEnergy ε ν) (scaled (X k))‖ = avgNorm (posVelocity ε ν (X k)) := fun k => by
    rw [gradient_scaledEnergy ε hν, norm_neg, unscaled_scaled, norm_scaled]
  have e2 : ∀ k, ‖scaled (X (k + 1)) - scaled (X k)‖ = avgNorm (particleStep ε ν h (X k) - X k) := fun k => by
    rw [← map_sub, norm_scaled, hX]
  obtain ⟨Z, hZ⟩ := exists_tendsto_of_descent (X := fun k => scaled (X k)) (a := 1 / 2) (analyticAt_scaledEnergy ε hν) hR
    (by norm_num) (fun k => by
      obtain ⟨h1, h2⟩ := energy_descent_step ε ν hh hh' (X k)
      rw [e1, e2, ← h2, scaledEnergy_scaled, scaledEnergy_scaled, hX]; exact h1) fun k hk => by
      obtain ⟨h1, -⟩ := energy_descent_step ε ν hh hh' (X k)
      rw [scaledEnergy_scaled, scaledEnergy_scaled, hX] at hk
      rw [hk, sub_self] at h1
      have h3 : avgNorm (posVelocity ε ν (X k)) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h1 (by positivity)) (sq_nonneg _)
      rw [hX, particleStep_eq, avgNorm_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 h3), smul_zero, add_zero]
  exact ⟨unscaled Z, by simpa [Function.comp_def] using (unscaled.continuous.tendsto Z).comp hZ⟩

/-- the limit of the iterates is stationary -/
theorem posVelocity_eq_zero_of_step (hν : ν.meas.support.Finite) {h : ℝ} (hh : 0 < h)
    {X : ℕ → Fin N → V} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) {Y : Fin N → V} (hY : Tendsto X atTop (𝓝 Y)) :
    posVelocity ε ν Y = 0 := by
  have h1 : Tendsto (fun k => X (k + 1) - X k) atTop (𝓝 (Y - Y)) := ((tendsto_add_atTop_iff_nat 1).2 hY).sub hY
  have h2 : Tendsto (fun k => X (k + 1) - X k) atTop (𝓝 (h • posVelocity ε ν Y)) := by
    simp only [hX, particleStep_eq, add_sub_cancel_left]
    exact (((continuous_posVelocity ε hν).tendsto Y).comp hY).const_smul h
  have h3 := tendsto_nhds_unique h2 h1
  rw [sub_self] at h3
  exact (smul_eq_zero.1 h3).resolve_left hh.ne'

/-- the evolution in continuous time as an integral curve of minus the gradient -/
theorem isIntegralCurveOn_scaled (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) :
    IsIntegralCurveOn (fun t => scaled (x t)) (fun _ Z => -∇ (scaledEnergy ε ν) Z) (Ici 0) := fun t ht =>
  (hasDerivWithinAt_scaled ε hν).1 (hx t ht)

/-- **solutions in continuous time are global** -/
theorem exists_posVelocity_flow (hν : ν.meas.support.Finite) (x₀ : Fin N → V) :
    ∃ x : ℝ → Fin N → V, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t := by
  have hc : Continuous (scaledEnergy (N := N) ε ν) :=
    continuous_iff_continuousAt.2 fun Z => (analyticAt_scaledEnergy ε hν Z).continuousAt
  set K := {Z : PiLp 2 fun _ : Fin N => V | scaledEnergy ε ν Z ≤ scaledEnergy ε ν (scaled x₀)} with hK
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const) (isBounded_sublevel ε ν _)
  obtain ⟨γ, h0, h1⟩ := (contDiff_neg_gradient_scaledEnergy (N := N) ε hν).exists_isIntegralCurveOn_Ici_of_isCompact
    (x₀ := scaled x₀) hKc fun T hT γ hγ h0 t ht => by
      have h2 := hγ.antitoneOn_comp_neg_gradient (convex_Ico 0 T) fun t _ => (analyticAt_scaledEnergy ε hν _).differentiableAt
      have h3 := h2 (left_mem_Ico.2 hT) ht ht.1
      simpa [hK, h0] using h3
  refine ⟨fun t => unscaled (γ t), by simp [h0], fun t ht => ?_⟩
  have h2 := h1 t ht
  exact (hasDerivWithinAt_scaled ε hν (x := fun t => unscaled (γ t))).2 (by simpa using h2)

/-- **solutions in continuous time converge** -/
theorem exists_tendsto_of_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) : ∃ y, Tendsto x atTop (𝓝 y) := by
  have h1 := isIntegralCurveOn_scaled ε hν hx
  have h2 := h1.antitoneOn_comp_neg_gradient (convex_Ici 0) fun t _ => (analyticAt_scaledEnergy ε hν _).differentiableAt
  obtain ⟨R, hR⟩ := (isBounded_sublevel (N := N) ε ν (scaledEnergy ε ν (scaled (x 0)))).exists_norm_le
  obtain ⟨Z, hZ⟩ := exists_tendsto_of_gradientFlow (analyticAt_scaledEnergy ε hν) h1
    fun t ht => hR _ (h2 self_mem_Ici ht ht)
  exact ⟨unscaled Z, by simpa [Function.comp_def] using (unscaled.continuous.tendsto Z).comp hZ⟩

/-- the limit in continuous time is stationary -/
theorem posVelocity_eq_zero_of_flow (hν : ν.meas.support.Finite) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) {y : Fin N → V} (hy : Tendsto x atTop (𝓝 y)) :
    posVelocity ε ν y = 0 := by
  -- the increments over a unit time tend to zero, and they are means of the velocity
  have hv := ((continuous_posVelocity ε hν).tendsto y).comp hy
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
  rw [zero_add]
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hv (η / 2) (half_pos hη)).and (eventually_ge_atTop 0))
  have h1 : ∀ t ≥ T, ‖x (t + 1) - x t - (1 : ℝ) • posVelocity ε ν y‖ ≤ η / 2 := fun t ht => by
    have h2 := (convex_Icc t (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => x s - s • posVelocity ε ν y) (f' := fun s => posVelocity ε ν (x s) - (1 : ℝ) • posVelocity ε ν y) (C := η / 2)
      (fun s (hs : s ∈ Icc t (t + 1)) => ((hx s ((hT s (ht.trans hs.1)).2)).mono fun u (hu : u ∈ Icc t (t + 1)) =>
        (hT t ht).2.trans hu.1).fun_sub ((hasDerivWithinAt_id s _).smul_const _))
      (fun s hs => by
        have := (hT s (ht.trans hs.1)).1
        rw [one_smul, ← dist_eq_norm]; exact this.le)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    have e : x (t + 1) - (t + 1) • posVelocity ε ν y - (x t - t • posVelocity ε ν y) =
        x (t + 1) - x t - (1 : ℝ) • posVelocity ε ν y := by rw [add_smul]; abel
    simpa [e] using h2
  have h3 : Tendsto (fun t => ‖x (t + 1) - x t - (1 : ℝ) • posVelocity ε ν y‖) atTop
      (𝓝 ‖y - y - (1 : ℝ) • posVelocity ε ν y‖) :=
    (((hy.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hy).sub_const _).norm
  have h4 := le_of_tendsto h3 (eventually_atTop.2 ⟨T, h1⟩)
  rw [sub_self, zero_sub, one_smul, norm_neg] at h4
  linarith

end SGF
