module
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-! # The semigroup of a nonpositive, injective, symmetric operator (Theorem 2.5, l. 5262–5279)

The text uses an eigenbasis. Here the decay is derived from the energy identity, and the norm of the semigroup from the fact that a compact
operator on an infinite-dimensional space is not bounded below. -/

public section
open Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}

theorem hasDerivAt_exp_smul_apply (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x) (A (NormedSpace.exp (t • A) x)) t := by
  have h := hasDerivAt_exp_smul_const' A t
  exact (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t h

theorem apply_exp_smul_comm (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    A (NormedSpace.exp (t • A) x) = NormedSpace.exp (t • A) (A x) := by
  have h : Commute A (NormedSpace.exp (t • A)) := ((Commute.refl A).smul_right t).exp_right
  exact congrArg (fun T : E →L[ℝ] E => T x) h.eq

theorem hasDerivAt_norm_sq_exp_smul (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖NormedSpace.exp (s • A) x‖ ^ 2)
      (2 * ⟪A (NormedSpace.exp (t • A) x), NormedSpace.exp (t • A) x⟫) t := by
  have h := (hasDerivAt_exp_smul_apply A x t).norm_sq
  rwa [real_inner_comm] at h

/-- the orbits of a nonpositive operator have nonincreasing norm -/
theorem antitone_norm_exp_smul (hA : ∀ x, ⟪A x, x⟫ ≤ 0) (x : E) : Antitone fun t : ℝ => ‖NormedSpace.exp (t • A) x‖ := by
  have h1 : Antitone fun t : ℝ => ‖NormedSpace.exp (t • A) x‖ ^ 2 :=
    antitone_of_deriv_nonpos (fun t => (hasDerivAt_norm_sq_exp_smul A x t).differentiableAt) fun t => by
      rw [(hasDerivAt_norm_sq_exp_smul A x t).deriv]; linarith [hA (NormedSpace.exp (t • A) x)]
  exact fun s t hst => (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1 hst)

theorem norm_exp_smul_apply_le (hA : ∀ x, ⟪A x, x⟫ ≤ 0) {t : ℝ} (ht : 0 ≤ t) (x : E) : ‖NormedSpace.exp (t • A) x‖ ≤ ‖x‖ := by
  simpa using antitone_norm_exp_smul hA x ht

theorem norm_exp_smul_le_one (hA : ∀ x, ⟪A x, x⟫ ≤ 0) {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp (t • A)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_exp_smul_apply_le hA ht x

/-- symmetric nonpositive operators satisfy `‖A x‖² ≤ ‖A‖ ⟨-A x, x⟩` -/
theorem norm_apply_sq_le_of_nonpos (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hA : ∀ x, ⟪A x, x⟫ ≤ 0) (x : E) :
    ‖A x‖ ^ 2 ≤ ‖A‖ * -⟪A x, x⟫ := by
  -- the form at `‖A‖ x + A x`
  have h1 := hA (‖A‖ • x + A x)
  have h2 : ⟪A (‖A‖ • x + A x), ‖A‖ • x + A x⟫ = ‖A‖ ^ 2 * ⟪A x, x⟫ + 2 * ‖A‖ * ‖A x‖ ^ 2 + ⟪A (A x), A x⟫ := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, hs (A x) x, real_inner_self_eq_norm_sq]
    ring
  have h3 : -(‖A‖ * ‖A x‖ ^ 2) ≤ ⟪A (A x), A x⟫ := by
    have h4 := abs_le.1 (abs_real_inner_le_norm (A (A x)) (A x))
    have h5 := mul_le_mul_of_nonneg_right (A.le_opNorm (A x)) (norm_nonneg (A x))
    nlinarith [h4.1]
  rcases (norm_nonneg A).eq_or_lt with h0 | h0
  · have : A x = 0 := by rw [norm_eq_zero.1 h0.symm]; rfl
    rw [this]; simp
  · rw [h2] at h1
    have h6 : ‖A‖ * ‖A x‖ ^ 2 ≤ ‖A‖ * (‖A‖ * -⟪A x, x⟫) := by nlinarith
    exact le_of_mul_le_mul_left h6 h0

/-- **decay of every orbit** of a symmetric, nonpositive, injective operator -/
theorem tendsto_exp_smul_apply (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hA : ∀ x, ⟪A x, x⟫ ≤ 0) (hi : ∀ x, A x = 0 → x = 0) (x : E) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • A) x) atTop (𝓝 0) := by
  -- decay on the range of the operator
  have key : ∀ y : E, ∀ t > 0, ‖NormedSpace.exp (t • A) (A y)‖ ^ 2 ≤ ‖A‖ * ‖y‖ ^ 2 / t := fun y t ht => by
    set u : ℝ → E := fun s => NormedSpace.exp (s • A) y with hu
    have h1 : ∀ s ∈ Icc (0 : ℝ) t, ‖A (u t)‖ ^ 2 ≤ ‖A‖ * -⟪A (u s), u s⟫ := fun s hs' => by
      refine le_trans ?_ (norm_apply_sq_le_of_nonpos hs hA (u s))
      simp only [hu, apply_exp_smul_comm]
      exact pow_le_pow_left₀ (norm_nonneg _) (antitone_norm_exp_smul hA (A y) hs'.2) 2
    -- the energy identity
    set ψ : ℝ → ℝ := fun s => ‖A‖ * ‖u s‖ ^ 2 + 2 * s * ‖A (u t)‖ ^ 2 with hψ
    have hd : ∀ s, HasDerivAt ψ (‖A‖ * (2 * ⟪A (u s), u s⟫) + 2 * ‖A (u t)‖ ^ 2) s := fun s => by
      have h2 := ((hasDerivAt_norm_sq_exp_smul A y s).const_mul ‖A‖).add (((hasDerivAt_id' s).const_mul 2).mul_const (‖A (u t)‖ ^ 2))
      rw [mul_one] at h2
      exact h2
    have hanti : AntitoneOn ψ (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs' => by
        rw [interior_Icc] at hs'
        rw [(hd s).deriv]
        linarith [h1 s ⟨hs'.1.le, hs'.2.le⟩]
    have h3 := hanti (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
    simp only [hψ, hu, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, mul_zero, zero_mul, add_zero] at h3
    rw [← apply_exp_smul_comm, le_div_iff₀ ht]
    have h4 : 0 ≤ ‖A‖ * ‖NormedSpace.exp (t • A) y‖ ^ 2 := by positivity
    have h5 : 0 ≤ ‖A (NormedSpace.exp (t • A) y)‖ ^ 2 * t := by positivity
    nlinarith
  have hrange : ∀ y : E, Tendsto (fun t : ℝ => NormedSpace.exp (t • A) (A y)) atTop (𝓝 0) := fun y => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => √(‖A‖ * ‖y‖ ^ 2 / t)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds (x := ‖A‖ * ‖y‖ ^ 2).div_atTop tendsto_id)
      rwa [Real.sqrt_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact Real.le_sqrt_of_sq_le (key y t ht)
  -- the range is dense
  have hdense : Dense (range A) := by
    have h1 : (LinearMap.range (A : E →ₗ[ℝ] E))ᗮ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun y hy => hi y ?_
      have h2 := (Submodule.mem_orthogonal' _ _).1 hy (A (A y)) ⟨A y, rfl⟩
      rw [← hs] at h2
      exact inner_self_eq_zero.1 h2
    have h3 := Submodule.dense_iff_topologicalClosure_eq_top.2 ((Submodule.topologicalClosure_eq_top_iff).2 h1)
    exact h3
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hdense x) (η / 2) (half_pos hη)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 (hrange y) (η / 2) (half_pos hη)
  refine ⟨max T 0, fun t ht => ?_⟩
  have h1 := hT t (le_of_max_le_left ht)
  have h2 := norm_exp_smul_apply_le hA (le_of_max_le_right ht) (x - A y)
  rw [dist_zero_right] at h1 ⊢
  rw [dist_eq_norm] at hy
  rw [map_sub] at h2
  linarith [norm_le_norm_sub_add (NormedSpace.exp (t • A) x) (NormedSpace.exp (t • A) (A y))]

/-- **the norm of the semigroup is one at every time** -/
theorem norm_exp_smul_eq_one (hA : ∀ x, ⟪A x, x⟫ ≤ 0) (hc : IsCompactOperator A) (hE : ¬ FiniteDimensional ℝ E) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ = 1 := by
  refine le_antisymm (norm_exp_smul_le_one hA ht) (le_of_forall_pos_le_add fun η hη => ?_)
  -- an almost fixed vector
  obtain ⟨x, hx⟩ : ∃ x : E, ‖A x‖ * (t + 1) < η * ‖x‖ := by
    by_contra! h
    refine hE (hc.finiteDimensional_of_norm_le_mul_norm (C := (t + 1) / η) fun x => ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith [h x]
  have hx0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hx
      exact absurd hx (not_lt.2 (by positivity))
    · exact h0
  have h1 : ‖NormedSpace.exp (t • A) x - NormedSpace.exp ((0 : ℝ) • A) x‖ ≤ ‖A x‖ * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Icc 0 t) (fun s _ => (hasDerivAt_exp_smul_apply A x s).hasDerivWithinAt)
      (fun s hs => by rw [apply_exp_smul_comm]; exact norm_exp_smul_apply_le hA hs.1 (A x)) (convex_Icc 0 t) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, sub_zero, Real.norm_of_nonneg ht] at h1
  have h2 : ‖x‖ ≤ ‖NormedSpace.exp (t • A) x‖ + η * ‖x‖ := by
    have h3 := norm_le_norm_add_norm_sub (NormedSpace.exp (t • A) x) x
    nlinarith [norm_nonneg (A x)]
  have h4 := (NormedSpace.exp (t • A)).le_opNorm x
  exact le_of_mul_le_mul_right (by linarith) hx0

end SGF
