module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Differential equations with a continuous, one-sided Lipschitz field in a Hilbert space

Existence and uniqueness on the half-line for `x' = F(t, x)` with `F` jointly continuous, of linear growth and with
`⟨x - y, F(t,x) - F(t,y)⟩ ≤ K |x - y|²`. This is the argument of the proof of Theorem 2.1 of the manuscript (lines
3028–3062). Instead of piecewise affine Euler interpolations we compare solutions of the equation with a small delay,
`x'(t) = F(t, x(t - a))`, which are differentiable at every time. -/

public section
open MeasureTheory Filter Topology Set
open scoped NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- a solution of the integral equation has the field as right derivative -/
theorem hasDerivWithinAt_of_eq_add_integral [CompleteSpace H] {G X : ℝ → H} {x₀ : H} {T : ℝ}
    (hG : ContinuousOn G (Ici 0)) (hX : ∀ t ∈ Icc 0 T, X t = x₀ + ∫ s in (0 : ℝ)..t, G s) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt X (G t) (Ici t) t := by
  have hint : IntervalIntegrable G volume 0 t :=
    (hG.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hsub : Ici t ⊆ Ici (0 : ℝ) := Ici_subset_Ici.2 ht.1
  have hd : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, G s) (G t) (Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      ⟨Ioi t, self_mem_nhdsWithin, ((hG.mono hsub).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
      ((hG t ht.1).mono (Ioi_subset_Ici_self.trans hsub))
  refine (hd.const_add x₀).congr_of_eventuallyEq ?_ (hX t ⟨ht.1, ht.2.le⟩)
  filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)] with u hu
  exact hX u ⟨ht.1.trans hu.1, (mem_Iio.1 hu.2).le⟩

/-- Gronwall's inequality for the squared distance of two curves -/
theorem norm_sub_sq_le_gronwallBound {X Z : ℝ → H} {X' Z' : ℝ → H} {T K η : ℝ} (hX : ContinuousOn X (Icc 0 T))
    (hZ : ContinuousOn Z (Icc 0 T)) (dX : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Ici t) t)
    (dZ : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (h : ∀ t ∈ Ico 0 T, 2 * ⟪X t - Z t, X' t - Z' t⟫ ≤ K * ‖X t - Z t‖ ^ 2 + η) :
    ∀ t ∈ Icc 0 T, ‖X t - Z t‖ ^ 2 ≤ gronwallBound (‖X 0 - Z 0‖ ^ 2) K η t := by
  intro t ht
  have := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => ‖X t - Z t‖ ^ 2)
    (f' := fun t => 2 * ⟪X t - Z t, X' t - Z' t⟫) (δ := ‖X 0 - Z 0‖ ^ 2) (K := K) (ε := η) (a := 0) (b := T)
    ((hX.sub hZ).norm.pow 2) (fun x hx r hr => ((dX x hx).sub (dZ x hx)).norm_sq.liminf_right_slope_le hr) le_rfl h t ht
  simpa using this

variable {F : ℝ → H → H} {K : ℝ}

/-- **exponential stability** of solutions of the integral equation, hence uniqueness -/
theorem norm_sub_le_exp_mul_of_oneSided [CompleteSpace H] (hF : Continuous (Function.uncurry F)) {T : ℝ}
    (hK : ∀ t ∈ Icc 0 T, ∀ x y, ⟪x - y, F t x - F t y⟫ ≤ K * ‖x - y‖ ^ 2) {X Z : ℝ → H}
    (hX : ContinuousOn X (Ici 0)) (hZ : ContinuousOn Z (Ici 0))
    (eX : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, F s (X s))
    (eZ : ∀ t ∈ Icc 0 T, Z t = Z 0 + ∫ s in (0 : ℝ)..t, F s (Z s)) :
    ∀ t ∈ Icc 0 T, ‖X t - Z t‖ ≤ Real.exp (K * t) * ‖X 0 - Z 0‖ := by
  intro t ht
  have cX : ContinuousOn (fun s => F s (X s)) (Ici 0) := hF.comp_continuousOn (continuousOn_id.prodMk hX)
  have cZ : ContinuousOn (fun s => F s (Z s)) (Ici 0) := hF.comp_continuousOn (continuousOn_id.prodMk hZ)
  have h1 := norm_sub_sq_le_gronwallBound (K := 2 * K) (η := 0) (hX.mono Icc_subset_Ici_self)
    (hZ.mono Icc_subset_Ici_self) (fun s hs => hasDerivWithinAt_of_eq_add_integral cX eX hs)
    (fun s hs => hasDerivWithinAt_of_eq_add_integral cZ eZ hs)
    (fun s hs => by have := hK s ⟨hs.1, hs.2.le⟩ (X s) (Z s); linarith) t ht
  rw [gronwallBound_ε0] at h1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans_eq ?_)
  rw [mul_pow, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- iteration for the equation with delay `a` -/
def delayIter (F : ℝ → H → H) (x₀ : H) (a : ℝ) : ℕ → ℝ → H
  | 0 => fun _ => x₀
  | n + 1 => fun t => x₀ + ∫ s in (0 : ℝ)..max t 0, F s (delayIter F x₀ a n (s - a))

theorem continuous_delayIter (hF : Continuous (Function.uncurry F)) (x₀ : H) (a : ℝ) (n : ℕ) :
    Continuous (delayIter F x₀ a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h1 : Continuous fun s => F s (delayIter F x₀ a n (s - a)) :=
      hF.comp (continuous_id.prodMk (ih.comp (continuous_id.sub continuous_const)))
    have h2 := intervalIntegral.continuous_primitive (μ := volume) (fun b c => h1.intervalIntegrable b c) 0
    exact continuous_const.add (h2.comp (continuous_id.max continuous_const))

theorem delayIter_of_nonpos (x₀ : H) (a : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) : delayIter F x₀ a n t = x₀ := by
  cases n with
  | zero => rfl
  | succ n => simp [delayIter, max_eq_right ht]

theorem delayIter_succ_eq (x₀ : H) {a : ℝ} (n : ℕ) :
    ∀ t ≤ n * a, delayIter F x₀ a (n + 1) t = delayIter F x₀ a n t := by
  induction n with
  | zero => intro t ht; rw [delayIter_of_nonpos x₀ a _ (by simpa using ht)]; rfl
  | succ n ih =>
    intro t ht
    rcases le_total t 0 with h0 | h0
    · rw [delayIter_of_nonpos x₀ a _ h0, delayIter_of_nonpos x₀ a _ h0]
    · refine congrArg (x₀ + ·) ?_
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [max_eq_left h0, uIcc_of_le h0] at hs
      rw [ih (s - a) (by push_cast at ht; linarith [hs.2])]

theorem norm_delayIter_add_le {C : ℝ} (hC : 0 ≤ C) (hg : ∀ t x, 0 ≤ t → ‖F t x‖ ≤ ‖x‖ + C)
    (x₀ : H) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∀ t, ‖delayIter F x₀ a n t‖ + C ≤ (‖x₀‖ + C) * Real.exp (max t 0) := by
  have h0 : 0 ≤ ‖x₀‖ + C := by positivity
  induction n with
  | zero =>
    intro t
    have := Real.one_le_exp (le_max_right t 0)
    simp only [delayIter]
    nlinarith
  | succ n ih =>
    intro t
    set τ := max t 0
    have hτ : 0 ≤ τ := le_max_right _ _
    have hb : ‖∫ s in (0 : ℝ)..τ, F s (delayIter F x₀ a n (s - a))‖ ≤ ∫ s in (0 : ℝ)..τ, (‖x₀‖ + C) * Real.exp s := by
      refine intervalIntegral.norm_integral_le_of_norm_le hτ (ae_of_all _ fun s hs => ?_)
        ((Real.continuous_exp.const_mul _).intervalIntegrable _ _)
      refine (hg s _ hs.1.le).trans ((ih (s - a)).trans ?_)
      gcongr
      exact max_le (by linarith) hs.1.le
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero] at hb
    have := norm_add_le x₀ (∫ s in (0 : ℝ)..τ, F s (delayIter F x₀ a n (s - a)))
    simp only [delayIter]
    linarith

/-- **the equation with delay** has a solution on every bounded interval, with a bound that does not depend on the
delay -/
theorem exists_delay_solution {C : ℝ} (hC : 0 ≤ C) (hg : ∀ t x, 0 ≤ t → ‖F t x‖ ≤ ‖x‖ + C)
    (hF : Continuous (Function.uncurry F)) (x₀ : H) {a : ℝ} (ha : 0 < a) (T : ℝ) :
    ∃ Y : ℝ → H, Continuous Y ∧ (∀ t ≤ 0, Y t = x₀) ∧
      (∀ t, ‖Y t‖ + C ≤ (‖x₀‖ + C) * Real.exp (max t 0)) ∧
      ∀ t ∈ Icc 0 T, Y t = x₀ + ∫ s in (0 : ℝ)..t, F s (Y (s - a)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (T / a)
  refine ⟨delayIter F x₀ a (n + 1), continuous_delayIter hF x₀ a _, fun t ht => delayIter_of_nonpos x₀ a _ ht,
    norm_delayIter_add_le hC hg x₀ ha.le _, fun t ht => ?_⟩
  have e : delayIter F x₀ a (n + 1) t = x₀ + ∫ s in (0 : ℝ)..max t 0, F s (delayIter F x₀ a n (s - a)) := rfl
  rw [e, max_eq_left ht.1]
  refine congrArg (x₀ + ·) ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  rw [delayIter_succ_eq x₀ n (s - a)]
  have := (div_le_iff₀ ha).1 hn
  linarith [hs.2, ht.2]

end SGF
