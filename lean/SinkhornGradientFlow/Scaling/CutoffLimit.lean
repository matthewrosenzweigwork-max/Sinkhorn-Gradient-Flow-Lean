module
public import SinkhornGradientFlow.Scaling.Existence
public import SinkhornGradientFlow.Scaling.LogCutoff

/-! # The cutoff in space

(eq:approx-f), l. 7536–7566: with `v_R = χ_R v`, `f_R = v_R + log P_α(e^{v_R}) → f` in every `C_b^j` as `R → ∞`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Scaling
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {α s : ℝ} {f v : V → ℝ}

theorem abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) : |Real.log a - Real.log b| ≤ |a - b| / c := by
  have key : ∀ {a b : ℝ}, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ |a - b| / c := fun {a b} ha hb => by
    have pa := hc.trans_le ha
    have pb := hc.trans_le hb
    rw [← Real.log_div pa.ne' pb.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos pa pb)).trans ?_
    rw [div_sub_one pb.ne']
    refine (div_le_div_of_nonneg_right (le_abs_self _) pb.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hc hb)
  refine abs_le.2 ⟨?_, key ha hb⟩
  have := key hb ha
  rw [abs_sub_comm] at this; linarith

/-- the cutoffs have uniformly bounded derivatives -/
theorem bddJets_logCutoff : BddJets atTop fun (R : ℝ) (x : V) => logCutoff R x := .of_forall fun k => by
  rcases k with _ | k
  · exact ⟨1, .of_forall fun R x => by rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (logCutoff_mem R x).1]; exact (logCutoff_mem R x).2⟩
  · obtain ⟨C, hC, h⟩ := exists_logCutoff_bound (V := V) (Nat.le_add_left 1 k)
    refine ⟨C, (eventually_ge_atTop (Real.exp 1)).mono fun R hR x => (h R hR x).2.trans (div_le_self hC ?_)⟩
    exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hR)).2 hR

theorem bddJets_cutoff_mul (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v) :
    BddJets atTop fun (R : ℝ) (x : V) => logCutoff R x * v x := by
  obtain ⟨M, hM⟩ := hv.2.1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact (bddJets_logCutoff (V := V)).smul (IsSolution.bddJets hs hf hfc (θ := fun _ => 1) (fun _ => h1) (fun _ => hv) fun _ => hM)
    ((eventually_gt_atTop 1).mono fun R hR => contDiff_logCutoff hR) (.of_forall fun _ => hv.contDiff hs hf)

/-- the uniform estimate behind (eq:approx-f) -/
theorem exists_cutoff_error (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v) :
    ∃ A > 0, ∃ C ≥ 0, ∀ᶠ R in atTop, ∀ x, |logCutoff R x * v x + Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - f x| ≤
      C * ((√(A + R / 2))⁻¹ + (Real.log R)⁻¹ + R⁻¹) := by
  obtain ⟨A, hA, C, hC, hb⟩ := exists_uniform_bounds (V := V) hα hα1 hs hf hfc
  obtain ⟨b1, b2, b3⟩ := hb 1 ⟨zero_le_one, le_rfl⟩ v hv
  simp only [one_mul] at b2
  obtain ⟨C₁, hC₁, h1⟩ := exists_logCutoff_bound (V := V) (le_refl 1)
  obtain ⟨C₂, hC₂, h2⟩ := exists_logCutoff_sub_le (V := V) hα
  obtain ⟨Rf, hRf⟩ := hfc.isBounded.exists_norm_le
  have hvs := hv.contDiff hs hf
  have cv := hvs.continuous
  set b₀ := barrier A (0 : V)
  have hb₀ : 0 < b₀ := barrier_pos hA _
  have ha := Real.sqrt_pos.2 hα
  have hs' := Real.sqrt_nonneg s
  set S := √s * (1 + √s / A) * ∫ z : V, (1 + ‖z‖) ^ 2 * Real.exp ((C * b₀ + C * C₁) * √s * ‖z‖) ∂stdGaussian V
  have hS : 0 ≤ S := mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)
  set m₁ := ∫ z : V, ‖z‖ ∂stdGaussian V
  have hm₁ : 0 ≤ m₁ := integral_nonneg fun z => norm_nonneg _
  have im₁ : Integrable (fun z : V => ‖z‖) (stdGaussian V) :=
    (integrable_poly_exp (V := V) 1 0).mono' (by fun_prop) (ae_of_all _ fun z => by simp)
  set E := C + C * (√α)⁻¹ * S + (C₂ * C + C * C₁ * S) + Real.exp C * Real.exp C * (2 * √s * C) * m₁ with hE
  refine ⟨A, hA, E, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_gt_atTop (2 * Rf)] with R hR hRf' x
  have hR1 : 1 < R := (Real.one_lt_exp_iff.2 one_pos).trans_le hR
  have hR0 : 0 < R := by linarith
  have hL : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (by linarith)).2 hR
  have hL0 : 0 < Real.log R := by linarith
  have hLi : (Real.log R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  set w : V → ℝ := fun y => logCutoff R y * v y with hw
  have hχ := contDiff_logCutoff (V := V) hR1
  have hws : ContDiff ℝ ∞ w := hχ.mul hvs
  have hwC : ∀ y, |w y| ≤ C := fun y => by
    rw [hw, abs_mul, abs_of_nonneg (logCutoff_mem R y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (logCutoff_mem R y).2).trans (b3 y)
  have q1 : 0 ≤ (√(A + R / 2))⁻¹ := by positivity
  have q2 : 0 ≤ (Real.log R)⁻¹ := by positivity
  have q3 : 0 ≤ R⁻¹ := by positivity
  have t1 : 0 ≤ C + C * (√α)⁻¹ * S := by positivity
  have t2 : 0 ≤ C₂ * C + C * C₁ * S := by positivity
  have t3 : 0 ≤ Real.exp C * Real.exp C * (2 * √s * C) * m₁ := by positivity
  by_cases hx : ‖x‖ < R / 2
  · -- inside, only the tails of the Gaussian matter
    have e1 : w x = v x := by rw [hw]; simp only; rw [logCutoff_eq_one hR1 (by linarith), one_mul]
    have e2 : logCutoff R x * v x + Real.log (avg α s (fun y => Real.exp (w y)) x) - f x =
        Real.log (avg α s (fun y => Real.exp (w y)) x) - Real.log (avg α s (fun y => Real.exp (v y)) x) := by
      have := hv.2.2 x
      change w x + _ - _ = _
      rw [e1]; linarith
    have iw := integrable_comp_of_bdd (Real.continuous_exp.comp hws.continuous) (exp_bdd hwC) (α • x) √s
    have iv := integrable_comp_of_bdd (Real.continuous_exp.comp cv) (exp_bdd b3) (α • x) √s
    have hd : ∀ z : V, |Real.exp (w (α • x + √s • z)) - Real.exp (v (α • x + √s • z))| ≤ Real.exp C * (2 * √s * C) * R⁻¹ * ‖z‖ := fun z => by
      by_cases hz : ‖α • x + √s • z‖ ≤ R
      · rw [hw]; simp only; rw [logCutoff_eq_one hR1 hz, one_mul, sub_self, abs_zero]; positivity
      · have h3 : R / 2 ≤ √s * ‖z‖ := by
          have h4 := norm_add_le (α • x) (√s • z)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hs'] at h4
          have : α * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hα1.le
          linarith [not_le.1 hz]
        have h5 : 1 ≤ 2 * √s * R⁻¹ * ‖z‖ := by
          have : 2 * √s * R⁻¹ * ‖z‖ = (√s * ‖z‖) / (R / 2) := by field_simp
          rw [this, one_le_div (by positivity)]; exact h3
        have h6 : |w (α • x + √s • z) - v (α • x + √s • z)| ≤ C := by
          have e : w (α • x + √s • z) - v (α • x + √s • z) = -((1 - logCutoff R (α • x + √s • z)) * v (α • x + √s • z)) := by rw [hw]; ring
          have h7 := logCutoff_mem R (α • x + √s • z)
          rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith [h7.2])]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [h7.1])).trans (b3 _)
        have h8 := (convex_Iic C).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.exp) (C := Real.exp C) (fun t _ => Real.differentiableAt_exp)
          (fun t ht => by rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 ht)
          (x := v (α • x + √s • z)) (y := w (α • x + √s • z)) ((le_abs_self _).trans (b3 _)) ((le_abs_self _).trans (hwC _))
        refine h8.trans ?_
        calc _ ≤ Real.exp C * (C * 1) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
          _ ≤ Real.exp C * (C * (2 * √s * R⁻¹ * ‖z‖)) := by gcongr
          _ = _ := by ring
    have h9 : |avg α s (fun y => Real.exp (w y)) x - avg α s (fun y => Real.exp (v y)) x| ≤ Real.exp C * (2 * √s * C) * R⁻¹ * m₁ := by
      have h10 := norm_integral_le_of_norm_le (f := fun z => Real.exp (w (α • x + √s • z)) - Real.exp (v (α • x + √s • z)))
        (im₁.const_mul _) (ae_of_all (stdGaussian V) hd)
      rw [integral_const_mul] at h10
      refine le_of_eq_of_le ?_ h10
      rw [avg_eq, avg_eq, Real.norm_eq_abs]
      exact congrArg _ (integral_sub iw iv).symm
    rw [e2]
    refine (abs_log_sub_log_le (Real.exp_pos (-C)) (avg_exp_mem hws.continuous hwC x).1 (avg_exp_mem cv b3 x).1).trans ?_
    rw [Real.exp_neg, div_inv_eq_mul]
    have h11 := mul_le_mul_of_nonneg_right h9 (Real.exp_pos C).le
    refine h11.trans ?_
    have h12 : Real.exp C * (2 * √s * C) * R⁻¹ * m₁ * Real.exp C = Real.exp C * Real.exp C * (2 * √s * C) * m₁ * R⁻¹ := by ring
    rw [h12, hE]
    have := mul_nonneg t1 (add_nonneg (add_nonneg q1 q2) q3)
    have := mul_nonneg t2 (add_nonneg (add_nonneg q1 q2) q3)
    have := mul_nonneg t3 (add_nonneg q1 q2)
    nlinarith
  · -- outside, the potential is slowly varying
    rw [not_lt] at hx
    have hB : barrier A x ≤ (√(A + R / 2))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by linarith))
    have hB0 := barrier_pos hA x
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith [hRf x h]
    have hdw : ∀ y, ‖fderiv ℝ w y‖ ≤ C * barrier A y + C * C₁ * (Real.log R)⁻¹ := fun y => by
      have e : fderiv ℝ w y = logCutoff R y • fderiv ℝ v y + v y • fderiv ℝ (logCutoff R) y :=
        fderiv_fun_mul (hχ.differentiable (by simp) y) (hvs.differentiable (by simp) y)
      have h3 := (h1 R hR y).2
      rw [norm_iteratedFDeriv_one] at h3
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (logCutoff_mem R y).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (logCutoff_mem R y).2).trans (b1 y)
      · rw [norm_smul, mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul (b3 y) h3 (norm_nonneg _) hC
    have hdK : ∀ y, ‖fderiv ℝ w y‖ ≤ C * b₀ + C * C₁ := fun y =>
      (hdw y).trans (add_le_add (mul_le_mul_of_nonneg_left (barrier_le_zero hA y) hC) (mul_le_of_le_one_right (by positivity) hLi))
    have h4 := abs_log_avg_sub_le_barrier (s := s) hα hα1.le (hws.of_le (by simp)) hdK hwC hA hC (by positivity) hdw x
    have h5 : |w x + w (α • x)| ≤ C * barrier A x + C₂ * C * (Real.log R)⁻¹ := by
      have e : w x + w (α • x) = logCutoff R x * (v x + v (α • x)) + (logCutoff R (α • x) - logCutoff R x) * v (α • x) := by rw [hw]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (logCutoff_mem R x).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (logCutoff_mem R x).2).trans (b2 x)
      · rw [abs_mul]
        refine (mul_le_mul (h2 R hR1 x) (b3 _) (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [div_eq_mul_inv]; ring
    rw [hfx, sub_zero]
    have e : w x + Real.log (avg α s (fun y => Real.exp (w y)) x) = (w x + w (α • x)) + (Real.log (avg α s (fun y => Real.exp (w y)) x) - w (α • x)) := by ring
    change |w x + _| ≤ _
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h5 h4).trans ?_)
    have h6 : C * barrier A x + C₂ * C * (Real.log R)⁻¹ + (C * ((√α)⁻¹ * barrier A x) + C * C₁ * (Real.log R)⁻¹) * S =
        (C + C * (√α)⁻¹ * S) * barrier A x + (C₂ * C + C * C₁ * S) * (Real.log R)⁻¹ := by ring
    refine h6.trans_le ((add_le_add_left (mul_le_mul_of_nonneg_left hB t1) _).trans ?_)
    rw [hE]
    have := mul_nonneg t1 (add_nonneg q2 q3)
    have := mul_nonneg t2 (add_nonneg q1 q3)
    have := mul_nonneg t3 (add_nonneg (add_nonneg q1 q2) q3)
    nlinarith

/-- **(eq:approx-f)**, l. 7536–7566: for a bounded solution `v` of `v + log P_α(e^v) = f` and `v_R = χ_R v`,
`f_R = v_R + log P_α(e^{v_R})` tends to `f` with all derivatives, uniformly in space -/
theorem approx_f (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hv : IsSolution α s 1 f v) :
    ∀ k : ℕ, ∀ δ > 0, ∀ᶠ R in atTop, ∀ x,
      ‖iteratedFDeriv ℝ k (fun x => logCutoff R x * v x + Real.log (avg α s (fun y => Real.exp (logCutoff R y * v y)) x) - f x) x‖ ≤ δ := by
  obtain ⟨M, hM⟩ := hv.2.1
  have hvs := hv.contDiff hs hf
  have hR1 : ∀ᶠ R : ℝ in atTop, 1 < R := eventually_gt_atTop 1
  have hwM : ∀ R x, |logCutoff R x * v x| ≤ M := fun R x => by
    rw [abs_mul, abs_of_nonneg (logCutoff_mem R x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (logCutoff_mem R x).2).trans (hM x)
  have hsm : ∀ᶠ R in atTop, ContDiff ℝ ∞ fun x => logCutoff R x * v x := hR1.mono fun R h => (contDiff_logCutoff h).mul hvs
  -- a family that is continuous for every `R`
  let w : ℝ → V → ℝ := fun R x => if 1 < R then logCutoff R x * v x else 0
  have hw : ∀ᶠ R in atTop, w R = fun x => logCutoff R x * v x := hR1.mono fun R h => by funext x; simp [w, h]
  have cw : ∀ R, Continuous (w R) := fun R => by
    by_cases h : 1 < R
    · simp only [w, h, if_true]; exact (contDiff_logCutoff h).continuous.mul hv.1
    · simp only [w, h, if_false]; exact continuous_const
  have hwM' : ∀ᶠ R in atTop, ∀ x, |w R x| ≤ M := hw.mono fun R h x => by rw [h]; exact hwM R x
  have j1 := bddJets_cutoff_mul hs hf hfc hv
  have j2 := bddJets_log_avg (α := α) hs cw hwM'
  have d2 : ∀ᶠ R in atTop, ContDiff ℝ ∞ fun x => Real.log (avg α s (fun y => Real.exp (w R y)) x) := hwM'.mono fun R h => contDiff_log_avg hs (cw R) h
  have j3 := (j1.add j2 hsm d2).sub (bddJets_of_hasCompactSupport hf hfc) (by filter_upwards [hsm, d2] with R h1 h2 using h1.add h2) (.of_forall fun _ => hf)
  obtain ⟨A, hA, C, hC, herr⟩ := exists_cutoff_error hα hα1 hs hf hfc hv
  have hlim : Tendsto (fun R : ℝ => C * ((√(A + R / 2))⁻¹ + (Real.log R)⁻¹ + R⁻¹)) atTop (𝓝 (C * (0 + 0 + 0))) := by
    refine (((tendsto_inv_atTop_zero.comp ?_).add (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)).add tendsto_inv_atTop_zero).const_mul C
    exact Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const two_pos))
  have hsmall := SmallJets.of_bdd j3 (by filter_upwards [hsm, d2] with R h1 h2 using (h1.add h2).sub hf) fun δ hδ => by
    rw [add_zero, add_zero, mul_zero] at hlim
    filter_upwards [herr, hlim.eventually (Iic_mem_nhds hδ), hw] with R h1 h2 h3 x
    simp only [h3]
    exact (h1 x).trans h2
  intro k δ hδ
  filter_upwards [hsmall k δ hδ, hw] with R h1 h2 x
  have h3 := h1 x k le_rfl
  simp only [h2] at h3
  exact h3

end SGF.Scaling
