module
public import SinkhornGradientFlow.Dense.Class
import SinkhornGradientFlow.Generic.LogRatio
public import SinkhornGradientFlow.Scaling.LogCutoff

/-! # Compact perturbations of the Gaussian potential

Manuscript, l. 7592–7611: a potential of the class is approximated, locally with derivatives, by a compactly supported smooth perturbation of
`λ|x|²/2` with strict Hessian margins. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dense
section pre
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m L lam : ℝ}

/-- the quadratic form of a second derivative bounds its norm -/
theorem norm_iteratedFDeriv_two_le {g : V → ℝ} (hg : ContDiff ℝ 2 g) {K : ℝ} (hK : 0 ≤ K) {x : V}
    (h : ∀ v, |iteratedFDeriv ℝ 2 g x ![v, v]| ≤ K * ‖v‖ ^ 2) : ‖iteratedFDeriv ℝ 2 g x‖ ≤ K := by
  have hs : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [show ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← zero_add 1, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]]
  set B := fderiv ℝ (fderiv ℝ g) x with hB
  have hq : ∀ v, |B v v| ≤ K * ‖v‖ ^ 2 := fun v => by have := h v; rwa [iteratedFDeriv_two_apply] at this
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hK fun v hv => ContinuousLinearMap.opNorm_le_of_unit_norm hK fun w hw => ?_
  have e1 : B v w = (B (v + w) (v + w) - B (v - w) (v - w)) / 4 := by
    simp only [map_add, map_sub, add_apply, sub_apply]
    have := hs.eq v w
    rw [← hB] at this
    linarith
  have e2 := parallelogram_law_with_norm ℝ v w
  rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  refine (abs_sub _ _).trans ((add_le_add (hq _) (hq _)).trans ?_)
  rw [hv, hw] at e2
  nlinarith

/-- linear growth of the gradient and quadratic growth of the function -/
theorem growth_of_hessian {g : V → ℝ} (hg : ContDiff ℝ 2 g) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K) :
    ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ 1 g x‖ ≤ C * (1 + ‖x‖) ∧ ‖iteratedFDeriv ℝ 0 g x‖ ≤ C * (1 + ‖x‖ ^ 2) := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ g) := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have e1 : ∀ x, ‖iteratedFDeriv ℝ 1 g x‖ = ‖fderiv ℝ g x‖ := fun x => by rw [← zero_add 1, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  have e2 : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := fun x => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← zero_add 1, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  have h1 : ∀ x, ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ g 0‖ + K * ‖x‖ := fun x => by
    have h2 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g) (fun y _ => hd2 y) (fun y _ => (e2 y).symm.le.trans (h y)) (mem_univ 0) (mem_univ x)
    rw [sub_zero] at h2
    have := norm_le_norm_add_norm_sub' (fderiv ℝ g x) (fderiv ℝ g 0)
    linarith
  have h2 : ∀ x, |g x| ≤ |g 0| + (‖fderiv ℝ g 0‖ + K * ‖x‖) * ‖x‖ := fun x => by
    have h3 := (convex_closedBall (0 : V) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := ‖fderiv ℝ g 0‖ + K * ‖x‖) (fun y _ => hd y)
      (fun y hy => (h1 y).trans (by have := mem_closedBall_zero_iff.1 hy; gcongr)) (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    rw [sub_zero] at h3
    have := norm_le_norm_add_norm_sub' (g x) (g 0)
    simp only [Real.norm_eq_abs] at this h3
    linarith
  refine ⟨|g 0| + ‖fderiv ℝ g 0‖ + K, by positivity, fun x => ⟨?_, ?_⟩⟩
  · rw [e1]
    refine (h1 x).trans ?_
    nlinarith [norm_nonneg x, abs_nonneg (g 0), norm_nonneg (fderiv ℝ g 0), mul_nonneg (abs_nonneg (g 0)) (norm_nonneg x), mul_nonneg (norm_nonneg (fderiv ℝ g 0)) (norm_nonneg x)]
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (h2 x).trans ?_
    have h4 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (fderiv ℝ g 0))
    nlinarith [mul_nonneg (abs_nonneg (g 0)) (sq_nonneg ‖x‖)]

theorem contDiff_quadratic : ContDiff ℝ ∞ fun x : V => lam * ‖x‖ ^ 2 / 2 := (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _

theorem hessian_quadratic (x v : V) : iteratedFDeriv ℝ 2 (fun x : V => lam * ‖x‖ ^ 2 / 2) x ![v, v] = lam * ‖v‖ ^ 2 := by
  have e : (fun x : V => lam * ‖x‖ ^ 2 / 2) = fun x => (lam / 2) * ‖x‖ ^ 2 := by funext x; ring
  have h1 : fderiv ℝ (fun x : V => lam * ‖x‖ ^ 2 / 2) = fun x => lam • innerSL ℝ x := funext fun x => by
    rw [e, fderiv_const_mul ((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) x), fderiv_norm_sq_apply]
    ext v; simp; ring
  rw [iteratedFDeriv_two_apply, h1]
  have h2 : HasFDerivAt (fun x : V => lam • innerSL ℝ x) (lam • (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)) x := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).hasFDerivAt.const_smul lam
  rw [h2.fderiv]
  simp only [smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [show (innerSL ℝ v) v = ⟪v, v⟫ from rfl, real_inner_self_eq_norm_sq]

/-- **the cutoff error**, l. 7595–7608 -/
theorem cutoff_error_le [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {g : V → ℝ} (hg : ContDiff ℝ ∞ g) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K) :
    ∃ C ≥ 0, ∀ R, Real.exp 1 ≤ R → ∀ x v : V,
      |iteratedFDeriv ℝ 2 (fun y => logCutoff R y * g y) x ![v, v] - logCutoff R x * iteratedFDeriv ℝ 2 g x ![v, v]| ≤ C / Real.log R * ‖v‖ ^ 2 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  obtain ⟨C, hC, hgr⟩ := growth_of_hessian hg2 hK h
  obtain ⟨C1, hC1, h1⟩ := exists_logCutoff_bound (V := V) (k := 1) le_rfl
  obtain ⟨C2, hC2, h2⟩ := exists_logCutoff_bound (V := V) (k := 2) (by norm_num)
  refine ⟨2 * (C1 * (2 * C)) + C2 * (2 * C), by positivity, fun R hR x v => ?_⟩
  have hR1 : 1 < R := (Real.one_lt_exp_iff.2 one_pos).trans_le hR
  have hL : 0 < Real.log R := Real.log_pos hR1
  have cχ : ContDiff ℝ ∞ (logCutoff R : V → ℝ) := contDiff_logCutoff hR1
  have cχ2 : ContDiff ℝ 2 (logCutoff R : V → ℝ) := cχ.of_le (by simp)
  set c := logCutoff R x with hc
  have e0 : (fun y => logCutoff R y * g y) = fun y => (logCutoff R y - c) * g y + c * g y := by funext y; ring
  have e1 : iteratedFDeriv ℝ 2 (fun y => logCutoff R y * g y) x = iteratedFDeriv ℝ 2 (fun y => (logCutoff R y - c) * g y) x + c • iteratedFDeriv ℝ 2 g x := by
    rw [e0]
    have h3 : ContDiffAt ℝ 2 (fun y => (logCutoff R y - c) * g y) x := ((cχ2.sub contDiff_const).mul hg2).contDiffAt
    have h4 : ContDiffAt ℝ 2 (fun y => c * g y) x := (contDiff_const.mul hg2).contDiffAt
    refine (iteratedFDeriv_add_apply (f := fun y => (logCutoff R y - c) * g y) (g := fun y => c * g y) (i := 2) h3 h4).trans ?_
    congr 1
    exact iteratedFDeriv_const_smul_apply (a := c) (f := g) (i := 2) hg2.contDiffAt
  rw [e1, add_apply, smul_apply, smul_eq_mul, add_sub_cancel_right]
  have h3 : ‖iteratedFDeriv ℝ 2 (fun y => (logCutoff R y - c) * g y) x‖ ≤ (2 * (C1 * (2 * C)) + C2 * (2 * C)) / Real.log R := by
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := 2) (cχ2.sub contDiff_const) hg2 x (n := 2) (by norm_num)).trans ?_
    have hd : ∀ k, 1 ≤ k → iteratedFDeriv ℝ k (fun y => logCutoff R y - c) x = iteratedFDeriv ℝ k (logCutoff R) x := fun k hk => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, show fderiv ℝ (fun y => logCutoff R y - c) = fderiv ℝ (logCutoff R) from funext fun y => fderiv_sub_const c]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hd 1 le_rfl, hd 2 (by norm_num)]
    simp only [norm_iteratedFDeriv_zero, ← hc, sub_self, norm_zero, mul_zero, zero_mul, zero_add, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_ofNat]
    obtain ⟨a1, b1⟩ := h1 R hR x
    obtain ⟨a2, b2⟩ := h2 R hR x
    obtain ⟨g1, g0⟩ := hgr x
    rw [pow_one] at a1
    rw [norm_iteratedFDeriv_zero] at g0
    set X1 := ‖iteratedFDeriv ℝ 1 (logCutoff R) x‖
    set X2 := ‖iteratedFDeriv ℝ 2 (logCutoff R) x‖
    have n1 : 0 ≤ X1 := norm_nonneg _
    have n2 : 0 ≤ X2 := norm_nonneg _
    have p1 : X1 * ‖iteratedFDeriv ℝ 1 g x‖ ≤ C1 / Real.log R * (2 * C) := by
      calc _ ≤ X1 * (C * (1 + ‖x‖)) := by gcongr
        _ = C * (X1 + X1 * ‖x‖) := by ring
        _ ≤ C * (C1 / Real.log R + C1 / Real.log R) := by gcongr
        _ = _ := by ring
    have p2 : X2 * ‖g x‖ ≤ C2 / Real.log R * (2 * C) := by
      calc _ ≤ X2 * (C * (1 + ‖x‖ ^ 2)) := by gcongr
        _ = C * (X2 + X2 * ‖x‖ ^ 2) := by ring
        _ ≤ C * (C2 / Real.log R + C2 / Real.log R) := by gcongr
        _ = _ := by ring
    have e7 : ‖iteratedFDeriv ℝ (2 - 2) g x‖ = ‖g x‖ := norm_iteratedFDeriv_zero
    rw [e7]
    calc _ = 2 * (X1 * ‖iteratedFDeriv ℝ 1 g x‖) + X2 * ‖g x‖ := by ring
      _ ≤ 2 * (C1 / Real.log R * (2 * C)) + C2 / Real.log R * (2 * C) := by gcongr
      _ = _ := by ring
  exact abs_iteratedFDeriv_two_le h3 v

end pre

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L lam : ℝ}

/-- **l. 7592–7611**: a potential of the class is approximated, locally with derivatives, by compact smooth perturbations of `Q = λ|x|²/2` with strict margins -/
theorem compact_perturbation (h1 : m < lam) (h2 : lam < L) {U : V → ℝ} (hU : IsClass m L U) (h0 : U 0 = 0) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ (f : V → ℝ) (κ : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 0 ∧ 0 < κ ∧ IsClass (m + κ) (L - κ) (fun x => lam * ‖x‖ ^ 2 / 2 - f x) ∧
      Near R δ k (fun x => lam * ‖x‖ ^ 2 / 2 - f x) U := by
  have cU := hU.1
  have cU2 : ContDiff ℝ 2 U := hU.contDiff_two
  have cQ : ContDiff ℝ ∞ fun x : V => lam * ‖x‖ ^ 2 / 2 := contDiff_quadratic
  have cQ2 : ContDiff ℝ 2 fun x : V => lam * ‖x‖ ^ 2 / 2 := cQ.of_le (by simp)
  set g : V → ℝ := fun x => lam * ‖x‖ ^ 2 / 2 - U x with hgd
  have cg : ContDiff ℝ ∞ g := cQ.sub cU
  have cg2 : ContDiff ℝ 2 g := cQ2.sub cU2
  have hg2 : ∀ x v, iteratedFDeriv ℝ 2 g x ![v, v] = lam * ‖v‖ ^ 2 - iteratedFDeriv ℝ 2 U x ![v, v] := fun x v => by
    rw [hgd, hessian_sub cQ2 cU2, hessian_quadratic]
  have hgK : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ L - m := fun x => norm_iteratedFDeriv_two_le cg2 (by linarith) fun v => by
    rw [hg2, abs_le]
    have a1 := hU.2.1 x v
    have a2 := hU.2.2 x v
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  obtain ⟨C, hC, hcut⟩ := cutoff_error_le cg (by linarith) hgK
  -- the mixing parameter
  obtain ⟨M, hM0, hM⟩ : ∃ M ≥ 0, ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i g x‖ ≤ M := by
    choose M hM using fun i : ℕ => (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn (cg.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
    refine ⟨∑ i ∈ Finset.range (k + 1), |M i|, by positivity, fun i hi x hx => (hM i x (mem_closedBall_zero_iff.2 hx)).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  set τ := min (1 / 2) (δ / (M + 1)) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτM : τ * M ≤ δ := by
    have : τ * (M + 1) ≤ δ := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  set μ := τ * min (lam - m) (L - lam) with hμ
  have hμ0 : 0 < μ := mul_pos hτ0 (lt_min (by linarith) (by linarith))
  have hμ1 : μ ≤ τ * (lam - m) := mul_le_mul_of_nonneg_left (min_le_left _ _) hτ0.le
  have hμ2 : μ ≤ τ * (L - lam) := mul_le_mul_of_nonneg_left (min_le_right _ _) hτ0.le
  -- the cutoff radius
  obtain ⟨ρ, hρe, hρR, hρC⟩ : ∃ ρ, Real.exp 1 ≤ ρ ∧ R < ρ ∧ C / Real.log ρ ≤ μ / 2 := by
    have t1 : Tendsto (fun ρ => C / Real.log ρ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    obtain ⟨ρ, a, b, c⟩ := ((eventually_ge_atTop (Real.exp 1)).and ((eventually_gt_atTop R).and (t1.eventually (ge_mem_nhds (by positivity : 0 < μ / 2))))).exists
    exact ⟨ρ, a, b, c⟩
  have hρ1 : 1 < ρ := (Real.one_lt_exp_iff.2 one_pos).trans_le hρe
  have cχ : ContDiff ℝ ∞ (logCutoff ρ : V → ℝ) := contDiff_logCutoff hρ1
  have cp : ContDiff ℝ ∞ fun x => logCutoff ρ x * g x := cχ.mul cg
  have cp2 : ContDiff ℝ 2 fun x => logCutoff ρ x * g x := cp.of_le (by simp)
  have cf : ContDiff ℝ ∞ fun x => (1 - τ) * (logCutoff ρ x * g x) := contDiff_const.mul cp
  have cf2 : ContDiff ℝ 2 fun x => (1 - τ) * (logCutoff ρ x * g x) := cf.of_le (by simp)
  have hH : ∀ x v, ∃ θ ∈ Icc (0 : ℝ) (1 - τ), |iteratedFDeriv ℝ 2 (fun x => lam * ‖x‖ ^ 2 / 2 - (1 - τ) * (logCutoff ρ x * g x)) x ![v, v] -
      ((1 - θ) * (lam * ‖v‖ ^ 2) + θ * iteratedFDeriv ℝ 2 U x ![v, v])| ≤ μ / 2 * ‖v‖ ^ 2 := fun x v => by
    have hχ := logCutoff_mem ρ x
    refine ⟨(1 - τ) * logCutoff ρ x, ⟨mul_nonneg (by linarith) hχ.1, by nlinarith [hχ.2]⟩, ?_⟩
    rw [hessian_sub cQ2 cf2, hessian_quadratic]
    have e : iteratedFDeriv ℝ 2 (fun x => (1 - τ) * (logCutoff ρ x * g x)) x = (1 - τ) • iteratedFDeriv ℝ 2 (fun x => logCutoff ρ x * g x) x :=
      iteratedFDeriv_const_smul_apply (a := 1 - τ) (f := fun x => logCutoff ρ x * g x) (i := 2) cp2.contDiffAt
    rw [e, smul_apply, smul_eq_mul]
    have h3 := hcut ρ hρe x v
    rw [hg2] at h3
    set P := iteratedFDeriv ℝ 2 (fun y => logCutoff ρ y * g y) x ![v, v]
    set H := iteratedFDeriv ℝ 2 U x ![v, v]
    rw [show lam * ‖v‖ ^ 2 - (1 - τ) * P - ((1 - (1 - τ) * logCutoff ρ x) * (lam * ‖v‖ ^ 2) + (1 - τ) * logCutoff ρ x * H) =
      -((1 - τ) * (P - logCutoff ρ x * (lam * ‖v‖ ^ 2 - H))) by ring, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 1 - τ)]
    calc _ ≤ 1 * (C / Real.log ρ * ‖v‖ ^ 2) := mul_le_mul (by linarith) h3 (abs_nonneg _) one_pos.le
      _ ≤ _ := by rw [one_mul]; gcongr
  refine ⟨fun x => (1 - τ) * (logCutoff ρ x * g x), μ / 2, cf, ((hasCompactSupport_logCutoff hρ1).mul_right).mul_left, by simp [hgd, h0], by positivity,
    ⟨cQ.sub cf, fun x v => ?_, fun x v => ?_⟩, fun i hi x hx => ?_⟩
  · obtain ⟨θ, ⟨t0, t1⟩, h3⟩ := hH x v
    have h4 := (abs_le.1 h3).1
    have h5 := hU.2.1 x v
    have h6 := mul_le_mul_of_nonneg_left h5 t0
    have h7 : 0 ≤ ((1 - θ) - τ) * ((lam - m) * ‖v‖ ^ 2) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    have h8 := mul_le_mul_of_nonneg_right hμ1 (sq_nonneg ‖v‖)
    nlinarith
  · obtain ⟨θ, ⟨t0, t1⟩, h3⟩ := hH x v
    have h4 := (abs_le.1 h3).2
    have h5 := hU.2.2 x v
    have h6 := mul_le_mul_of_nonneg_left h5 t0
    have h7 : 0 ≤ ((1 - θ) - τ) * ((L - lam) * ‖v‖ ^ 2) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    have h8 := mul_le_mul_of_nonneg_right hμ2 (sq_nonneg ‖v‖)
    nlinarith
  · have e : (fun x => lam * ‖x‖ ^ 2 / 2 - (1 - τ) * (logCutoff ρ x * g x)) =ᶠ[𝓝 x] U + fun y => τ • g y := by
      filter_upwards [logCutoff_eventuallyEq_one hρ1 (hx.trans_lt hρR)] with y hy
      rw [hy, Pi.add_apply, smul_eq_mul, hgd]; ring
    have c1 : ContDiffAt ℝ i U x := (cU.of_le (by exact_mod_cast le_top)).contDiffAt
    have c2 : ContDiffAt ℝ i g x := (cg.of_le (by exact_mod_cast le_top)).contDiffAt
    have e5 : iteratedFDeriv ℝ i (fun y => τ • g y) x = τ • iteratedFDeriv ℝ i g x := iteratedFDeriv_const_smul_apply (a := τ) (f := g) c2
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ e i).self_of_nhds, iteratedFDeriv_add_apply c1 (c2.const_smul τ), add_sub_cancel_left, e5, norm_smul,
      Real.norm_of_nonneg hτ0.le]
    exact (mul_le_mul_of_nonneg_left (hM i hi x hx) hτ0.le).trans hτM

end SGF.Dense
