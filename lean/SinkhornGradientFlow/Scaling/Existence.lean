module
public import SinkhornGradientFlow.Scaling.Uniform
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Topology.ContinuousMap.Ascoli

/-! # The scaling equation and the decay of its solution

(eq:relative-scaling), l. 7414–7459: for `f ∈ C_c^∞` there is a smooth `v` with `v + log P_α(e^v) = f`. The damped equation
`v + θ log P_α(e^v) = f`, `θ < 1`, is solved by contraction, and `θ → 1` with bounds uniform in `θ`.

Decay, l. 7461–7535: `∇v = O(|x|^{-1/2})`, `v(x) + v(αx) = O(|x|^{-1/2})`, `v` is bounded and its derivatives of positive order tend to zero. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {α s θ : ℝ} {f v : V → ℝ}

/-- the damped equation -/
theorem exists_damped_solution (hs : 0 < s) (hf : Continuous f) (hfc : HasCompactSupport f) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ∃ v, IsSolution α s θ f v := by
  obtain ⟨F₀, hF₀⟩ := hfc.exists_bound_of_continuous hf
  let T : (V →ᵇ ℝ) → (V →ᵇ ℝ) := fun v => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x - θ * Real.log (avg α s (fun y => Real.exp (v y)) x))
    (hf.sub (continuous_const.mul (contDiff_log_avg hs v.continuous v.norm_coe_le_norm).continuous)) (F₀ + θ * ‖v‖) fun x => by
      refine (norm_sub_le _ _).trans (add_le_add (hF₀ x) ?_)
      rw [norm_mul, Real.norm_of_nonneg hθ0]
      exact mul_le_mul_of_nonneg_left (abs_log_avg_le v.continuous v.norm_coe_le_norm x) hθ0
  have hT : ContractingWith θ.toNNReal T := ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hθ0]; exact hθ, LipschitzWith.of_dist_le_mul fun v w => by
    rw [Real.coe_toNNReal _ hθ0]
    rw [BoundedContinuousFunction.dist_le (mul_nonneg hθ0 dist_nonneg)]
    intro x
    have h1 := abs_log_avg_sub_le (α := α) (s := s) v.continuous w.continuous v.norm_coe_le_norm w.norm_coe_le_norm
      (D := dist v w) (fun x => by rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist x) x
    simp only [T, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.dist_eq]
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg hθ0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h1 hθ0⟩
  obtain ⟨w, hfix⟩ : ∃ w : V →ᵇ ℝ, T w = w := ⟨_, hT.fixedPoint_isFixedPt⟩
  refine ⟨w, w.continuous, ⟨_, w.norm_coe_le_norm⟩, fun x => ?_⟩
  have h1 := congrArg (fun g : V →ᵇ ℝ => g x) hfix
  simp only [T, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
  linarith

/-- dominated convergence for `log P e^v` -/
theorem tendsto_log_avg {vn : ℕ → V → ℝ} (hvn : ∀ n, Continuous (vn n)) (hv : Continuous v) {M : ℝ} (hM : ∀ n x, |vn n x| ≤ M) (hM' : ∀ x, |v x| ≤ M)
    (h : ∀ x, Tendsto (fun n => vn n x) atTop (𝓝 (v x))) (x : V) :
    Tendsto (fun n => Real.log (avg α s (fun y => Real.exp (vn n y)) x)) atTop (𝓝 (Real.log (avg α s (fun y => Real.exp (v y)) x))) := by
  refine Tendsto.log ?_ (avg_exp_pos hv hM' x).ne'
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp M) (fun n => ?_) (integrable_const _)
    (fun n => ae_of_all _ fun z => exp_bdd (hM n) _) (ae_of_all _ fun z => (Real.continuous_exp.tendsto _).comp (h _))
  have := hvn n
  exact Continuous.aestronglyMeasurable (by fun_prop)

/-- a bounded solution at `θ = 1`, as a limit of damped solutions -/
theorem exists_solution_one (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ v, IsSolution α s 1 f v := by
  obtain ⟨A, hA, C, hC, hb⟩ := exists_uniform_bounds (V := V) hα hα1 hs hf hfc
  let θ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hθ : ∀ n, 0 ≤ θ n ∧ θ n < 1 := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨by simp only [θ]; linarith, by simp only [θ]; linarith⟩
  choose v hv using fun n => exists_damped_solution (V := V) (α := α) hs hf.continuous hfc (hθ n).1 (hθ n).2
  have hB := fun n => hb (θ n) ⟨(hθ n).1, (hθ n).2.le⟩ (v n) (hv n)
  let w : ℕ → C(V, ℝ) := fun n => ⟨v n, (hv n).1⟩
  have hlip : ∀ n x y, |v n x - v n y| ≤ C * barrier A (0 : V) * ‖x - y‖ := fun n =>
    lipschitz_of_fderiv (((hv n).contDiff hs hf).of_le (by simp)) fun x => ((hB n).1 x).trans (mul_le_mul_of_nonneg_left (barrier_le_zero hA x) hC)
  have heq : Equicontinuous fun n => ⇑(w n) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => C * barrier A (0 : V) * r) ?_ _ fun x y n => ?_
    · have : Continuous fun r : ℝ => C * barrier A (0 : V) * r := by fun_prop
      simpa using this.tendsto 0
    · rw [Real.dist_eq, dist_eq_norm]; exact hlip n x y
  have hcpt := ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun x =>
    ⟨Icc (-C) C, isCompact_Icc, fun n => abs_le.1 ((hB n).2.2 x)⟩
  obtain ⟨g, -, φ, hφ, hg⟩ := hcpt.tendsto_subseq fun n => subset_closure (mem_range_self n)
  have hpt : ∀ x, Tendsto (fun n => v (φ n) x) atTop (𝓝 (g x)) := fun x => ((continuous_eval_const x).tendsto g).comp hg
  have hgC : ∀ x, |g x| ≤ C := fun x => le_of_tendsto' (hpt x).abs fun n => (hB (φ n)).2.2 x
  have hθ1 : Tendsto (fun n => θ (φ n)) atTop (𝓝 1) := by
    have h1 : Tendsto θ atTop (𝓝 (1 - 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1
    rw [sub_zero] at h1
    exact h1.comp hφ.tendsto_atTop
  refine ⟨g, g.continuous, ⟨C, hgC⟩, fun x => ?_⟩
  have h2 := (hpt x).add (hθ1.mul (tendsto_log_avg (α := α) (s := s) (fun n => (hv (φ n)).1) g.continuous (fun n => (hB (φ n)).2.2) hgC hpt x))
  exact tendsto_nhds_unique (h2.congr fun n => (hv (φ n)).2.2 x) tendsto_const_nhds

/-- **the scaling equation** (eq:relative-scaling), l. 7414–7459: for `f ∈ C_c^∞` there is a smooth `v`, with Lipschitz constant at most
`sup |∇f| / (1 - α)` and bounded, such that `v + log P_α(e^v) = f`, where `P_α h(x) = E h(αx + √s g)`. -/
theorem relative_scaling (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ v : V → ℝ, ContDiff ℝ ∞ v ∧ (∀ F, (∀ x, ‖fderiv ℝ f x‖ ≤ F) → ∀ x y, |v x - v y| ≤ F / (1 - α) * ‖x - y‖) ∧ (∃ M, ∀ x, |v x| ≤ M) ∧
      ∀ x, v x + Real.log (∫ z, Real.exp (v (α • x + √s • z)) ∂stdGaussian V) = f x := by
  obtain ⟨v, hv⟩ := exists_solution_one (V := V) hα hα1 hs hf hfc
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨v, hv.contDiff hs hf, fun F hF => lipschitz_of_fderiv ((hv.contDiff hs hf).of_le (by simp)) (hv.norm_fderiv_le_div h1 hα hα1 hs hf hfc hF), hv.2.1, fun x => ?_⟩
  have := hv.2.2 x
  rwa [one_mul] at this

/-! ### decay at infinity -/

/-- a function that tends to zero at infinity, with bounded derivatives, has derivatives that tend to zero -/
theorem tendsto_iteratedFDeriv_cobounded {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → W} (hG : ContDiff ℝ ∞ G)
    (hb : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ C) (h0 : Tendsto G (Bornology.cobounded V) (𝓝 0)) (j : ℕ) :
    Tendsto (iteratedFDeriv ℝ j G) (Bornology.cobounded V) (𝓝 0) := by
  choose B hB using hb
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro e he
  obtain ⟨d, hd, H⟩ := exists_small_iteratedFDeriv (V := V) (W := W) B j 1 one_pos (e / 2) (by positivity)
  have h1 := (NormedAddGroup.tendsto_nhds_zero.1 h0) d hd
  rw [← comap_norm_atTop, eventually_comap] at h1 ⊢
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop (R + 1)] with r hr x hx
  refine (H G hG (fun k _ => hB k) x fun y hy => (hR ‖y‖ ?_ y rfl).le).trans_lt (by linarith)
  have := norm_sub_norm_le x y
  rw [norm_sub_rev] at this
  linarith

theorem barrier_mul_sqrt_le {A : ℝ} (hA : 0 < A) (x : V) : barrier A x * √‖x‖ ≤ 1 := by
  rw [barrier, inv_mul_le_one₀ (Real.sqrt_pos.2 (by positivity))]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **decay of the scaling potential**, l. 7461–7535, for every bounded solution `v` of `v + log P_α(e^v) = f`: `|∇v(x)| ≤ C |x|^{-1/2}`,
`|v(x) + v(αx)| ≤ C |x|^{-1/2}`, `|v| ≤ C`, and all derivatives of positive order of `P_α e^v` and of `v` tend to zero at infinity. -/
theorem scaling_decay (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ v : V → ℝ, IsSolution α s 1 f v →
      (∀ x, ‖fderiv ℝ v x‖ * √‖x‖ ≤ C) ∧ (∀ x, |v x + v (α • x)| * √‖x‖ ≤ C) ∧ (∀ x, |v x| ≤ C) ∧
      (∀ j : ℕ, 1 ≤ j → Tendsto (iteratedFDeriv ℝ j (avg α s fun y => Real.exp (v y))) (Bornology.cobounded V) (𝓝 0)) ∧
      ∀ j : ℕ, 1 ≤ j → Tendsto (iteratedFDeriv ℝ j v) (Bornology.cobounded V) (𝓝 0) := by
  obtain ⟨A, hA, C, hC, hb⟩ := exists_uniform_bounds (V := V) hα hα1 hs hf hfc
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨C, fun v hv => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hb 1 h1 v hv
  have hsq : ∀ {a : ℝ} (x : V), a ≤ C * barrier A x → a * √‖x‖ ≤ C := fun x h => by
    refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
    rw [mul_assoc]; exact mul_le_of_le_one_right hC (barrier_mul_sqrt_le hA x)
  have hvs := hv.contDiff hs hf
  have cv := hvs.continuous
  -- all derivatives of positive order, from the first
  have pos : ∀ {g : V → ℝ}, ContDiff ℝ ∞ g → (∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C) → Tendsto (fderiv ℝ g) (Bornology.cobounded V) (𝓝 0) →
      ∀ j : ℕ, 1 ≤ j → Tendsto (iteratedFDeriv ℝ j g) (Bornology.cobounded V) (𝓝 0) := fun {g} hg hgb hg0 j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h2 := tendsto_iteratedFDeriv_cobounded (hg.fderiv_right (m := ∞) (by simp)) (fun j => by
      obtain ⟨C, hC⟩ := hgb (j + 1)
      exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩) hg0 k
    rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
    exact h2.congr fun x => norm_iteratedFDeriv_fderiv
  have hv0 : Tendsto (fderiv ℝ v) (Bornology.cobounded V) (𝓝 0) := by
    refine squeeze_zero_norm b1 ?_
    simpa using (tendsto_barrier (V := V) A).const_mul C
  have hvb : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j v x‖ ≤ C := fun j => by
    obtain ⟨K, -, h2⟩ := IsSolution.bddJets (ι := Unit) (L := ⊤) hs hf hfc (v := fun _ => v) (θ := fun _ => 1) (fun _ => h1) (fun _ => hv) (fun _ => b3) j
    exact ⟨K, fun x => (Filter.eventually_top.1 h2) () x j le_rfl⟩
  have hbd := exp_bdd b3
  have hPs : ContDiff ℝ ∞ (avg α s fun y => Real.exp (v y)) := ((exists_avg_bound α hs 0).choose_spec.2 _ _ (by fun_prop) hbd).1
  have hPb : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j (avg α s fun y => Real.exp (v y)) x‖ ≤ C := fun j => by
    obtain ⟨K, -, h2⟩ := exists_avg_bound (V := V) α hs j
    exact ⟨_, (h2 _ _ (by fun_prop) hbd).2⟩
  have hP0 : Tendsto (fderiv ℝ (avg α s fun y => Real.exp (v y))) (Bornology.cobounded V) (𝓝 0) := by
    have hf0 : Tendsto (fderiv ℝ f) (Bornology.cobounded V) (𝓝 0) := by
      rw [Metric.cobounded_eq_cocompact]; exact (hfc.fderiv ℝ).is_zero_at_infty
    have e : (avg α s fun y => Real.exp (v y)) = fun x => Real.exp (f x - v x) := funext fun x => by
      rw [← hv.2.2 x, one_mul, add_sub_cancel_left, Real.exp_log (avg_exp_pos cv b3 x)]
    have h2 : ∀ x, ‖fderiv ℝ (avg α s fun y => Real.exp (v y)) x‖ ≤ Real.exp C * ‖fderiv ℝ f x - fderiv ℝ v x‖ := fun x => by
      have h3 := (((hf.differentiable (by simp) x).hasFDerivAt.fun_sub (hvs.differentiable (by simp) x).hasFDerivAt).exp).fderiv
      have h4 := (avg_exp_mem (α := α) (s := s) cv b3 x).2
      rw [e] at h4 ⊢
      rw [h3, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    refine squeeze_zero_norm h2 ?_
    simpa using ((hf0.sub hv0).norm).const_mul (Real.exp C)
  exact ⟨fun x => hsq x (b1 x), fun x => hsq x (by simpa using b2 x), b3, pos hPs hPb hP0, pos hvs hvb hv0⟩

end SGF.Scaling
