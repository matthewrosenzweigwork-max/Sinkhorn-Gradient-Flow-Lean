module
public import Mathlib

/-!
# One variable calculus for Lemma C.3
-/

public section
open Set Metric Filter Topology MeasureTheory Asymptotics
open scoped ContDiff Nat
noncomputable section
namespace SGF.Change

/-- Taylor's bound, for a function smooth at every point of `[0, a]` -/
lemma taylor_bound {f : ℝ → ℝ} {a B : ℝ} {n : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hf : ∀ x ∈ Icc 0 a, ContDiffAt ℝ ∞ f x)
    (hB : ∀ x ∈ Icc 0 a, |iteratedDeriv n f x| ≤ B) :
    |f a - ∑ k ∈ Finset.range n, iteratedDeriv k f 0 / k ! * a ^ k| ≤ B * a ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, ha.le⟩)
  have ca : ∀ x ∈ Icc (0 : ℝ) a, ∀ k : ℕ, ContDiffAt ℝ k f x := fun x hx k =>
    (hf x hx).of_le (WithTop.coe_le_coe.2 le_top)
  have d : ∀ k : ℕ, ∀ x ∈ Icc (0 : ℝ) a, iteratedDerivWithin k f (Icc 0 a) x = iteratedDeriv k f x :=
    fun k x hx => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) (ca x hx k) hx
  have cf : ContDiffOn ℝ (m + 1) f (Icc 0 a) := fun x hx => (ca x hx (m + 1)).contDiffWithinAt
  have t := taylor_mean_remainder_bound (f := f) (a := 0) (b := a) (n := m) (C := B) (x := a)
    cf (right_mem_Icc.2 ha.le) (fun y hy => by
      rw [d _ y hy, Real.norm_eq_abs]; exact hB y hy)
  have e : taylorWithinEval f m (Icc 0 a) 0 a
      = ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / k ! * a ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [d k 0 (left_mem_Icc.2 ha.le), sub_zero, smul_eq_mul]
    ring
  rw [e, sub_zero, Real.norm_eq_abs] at t
  refine t.trans (div_le_self (mul_nonneg B0 (pow_nonneg ha.le _)) ?_)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)

/-- a smooth function that is `O(a^n)` from the right vanishes to order `n` -/
lemma iteratedDeriv_eq_zero_of_isBigO {f : ℝ → ℝ} {β : ℝ} {n : ℕ} (hβ : 0 < β)
    (hf : ContDiffOn ℝ ∞ f (Ioo (-β) β)) (hO : f =O[𝓝[>] (0 : ℝ)] fun a => a ^ n) :
    ∀ j < n, iteratedDeriv j f 0 = 0 := by
  have z : (0 : ℝ) ∈ Ioo (-β) β := ⟨by linarith, hβ⟩
  have le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioo (-β) β] 0 := by
    rw [nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds z)]
    exact nhdsWithin_le_nhds
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have t := (taylor_isLittleO (f := f) (x₀ := 0) (n := j) (convex_Ioo (-β) β) z
      (hf.of_le (WithTop.coe_le_coe.2 le_top))).mono le
    have e : ∀ x : ℝ, taylorWithinEval f j (Ioo (-β) β) 0 x
        = iteratedDeriv j f 0 / j ! * x ^ j := by
      intro x
      rw [taylor_within_apply, Finset.sum_range_succ,
        Finset.sum_eq_zero fun k hk => ?_, zero_add]
      · rw [iteratedDerivWithin_of_isOpen isOpen_Ioo z, sub_zero, smul_eq_mul]
        ring
      · rw [iteratedDerivWithin_of_isOpen isOpen_Ioo z,
          ih k (Finset.mem_range.1 hk) ((Finset.mem_range.1 hk).trans hj), smul_zero]
    have h1 : f =o[𝓝[>] (0 : ℝ)] fun a => a ^ j :=
      hO.trans_isLittleO ((isLittleO_pow_pow (𝕜 := ℝ) hj).mono nhdsWithin_le_nhds)
    have h2 : (fun x : ℝ => iteratedDeriv j f 0 / j ! * x ^ j)
        =o[𝓝[>] (0 : ℝ)] fun x => x ^ j := by
      have t' : (fun x => f x - taylorWithinEval f j (Ioo (-β) β) 0 x) =o[𝓝[>] (0 : ℝ)]
          fun x => x ^ j := by simpa only [sub_zero] using t
      refine (h1.sub t').congr_left fun x => ?_
      rw [e]; ring
    have h3 : (fun _ : ℝ => iteratedDeriv j f 0 / j !) =o[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have h4 := h2.tendsto_div_nhds_zero
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_of_gt hx))]
    rw [isLittleO_one_iff] at h3
    have c : iteratedDeriv j f 0 / j ! = 0 := tendsto_nhds_unique tendsto_const_nhds h3
    have f0 : (j ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    exact (div_eq_zero_iff.1 c).resolve_right f0

/-- derivatives under the integral for `∫ c e^{a b}` -/
lemma iteratedDeriv_integral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c b : Ω → ℝ}
    (hc : Integrable c μ) (hb : AEStronglyMeasurable b μ) {B : ℝ} (hB : ∀ᵐ w ∂μ, |b w| ≤ B)
    (n : ℕ) : iteratedDeriv n (fun a => ∫ w, c w * Real.exp (a * b w) ∂μ)
      = fun a => ∫ w, c w * b w ^ n * Real.exp (a * b w) ∂μ := by
  have meas : ∀ n a, AEStronglyMeasurable (fun w => c w * b w ^ n * Real.exp (a * b w)) μ :=
    fun n a => (hc.1.mul (hb.pow n)).mul
      (Real.continuous_exp.comp_aestronglyMeasurable (hb.const_mul a))
  have bd : ∀ n : ℕ, ∀ R a : ℝ, |a| ≤ R → ∀ᵐ w ∂μ,
      ‖c w * b w ^ n * Real.exp (a * b w)‖ ≤ ‖c w‖ * |B| ^ n * Real.exp (R * |B|) := by
    intro n R a ha
    filter_upwards [hB] with w hw
    have h1 : |b w| ≤ |B| := hw.trans (le_abs_self _)
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_eq_abs (b w)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 _)
      (norm_nonneg _)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) _))
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ha h1 (abs_nonneg _) ((abs_nonneg _).trans ha)
  have int : ∀ n a, Integrable (fun w => c w * b w ^ n * Real.exp (a * b w)) μ := fun n a =>
    ((hc.norm.mul_const _).mul_const _).mono' (meas n a) (bd n _ a le_rfl)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext a
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := a)
      (s := ball a 1) (F := fun a w => c w * b w ^ n * Real.exp (a * b w))
      (F' := fun a w => c w * b w ^ (n + 1) * Real.exp (a * b w))
      (bound := fun w => ‖c w‖ * |B| ^ (n + 1) * Real.exp ((|a| + 1) * |B|))
      (ball_mem_nhds _ one_pos) (Eventually.of_forall fun x => meas n x) (int n a)
      (meas (n + 1) a) ?_ ((hc.norm.mul_const _).mul_const _) ?_
    · exact h.2.deriv
    · have all : ∀ᵐ w ∂μ, |b w| ≤ B := hB
      filter_upwards [all] with w hw x hx
      have hx' : |x| ≤ |a| + 1 := by
        have h1 : |x - a| < 1 := by rwa [mem_ball, Real.dist_eq] at hx
        have := abs_sub_abs_le_abs_sub x a
        linarith
      have h1 : |b w| ≤ |B| := hw.trans (le_abs_self _)
      rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs (b w)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 _)
        (norm_nonneg _)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) _))
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hx' h1 (abs_nonneg _) ((abs_nonneg _).trans hx')
    · refine Eventually.of_forall fun w x _ => ?_
      have h := (((hasDerivAt_id x).mul_const (b w)).exp).const_mul (c w * b w ^ n)
      refine h.congr_deriv ?_
      rw [id_eq, pow_succ]; ring

end SGF.Change
