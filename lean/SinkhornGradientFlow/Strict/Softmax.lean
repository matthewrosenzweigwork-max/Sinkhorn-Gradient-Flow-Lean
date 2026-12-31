module
public import SinkhornGradientFlow.Defs.Basic

/-! # Conditional probabilities of the labels

The functions `w_i = e^{b_i + u_i·y/ε} / ∑_j e^{b_j + u_j·y/ε}` and integrals of them against a law of finite second moment
are `C¹` in `(u,b)`; for the implicit function argument in Section 5.2 (l. 5548–5580). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {n : ℕ}

/-- `e^{x_i} / ∑_j e^{x_j}` -/
def softmax (x : Fin n → ℝ) (i : Fin n) : ℝ := Real.exp (x i) / ∑ j, Real.exp (x j)

theorem sum_exp_pos (i : Fin n) (x : Fin n → ℝ) : 0 < ∑ j, Real.exp (x j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩

theorem softmax_pos (x : Fin n → ℝ) (i : Fin n) : 0 < softmax x i := div_pos (Real.exp_pos _) (sum_exp_pos i x)

theorem sum_softmax [NeZero n] (x : Fin n → ℝ) : ∑ i, softmax x i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (sum_exp_pos 0 x).ne'

theorem softmax_le_one (x : Fin n → ℝ) (i : Fin n) : softmax x i ≤ 1 := by
  rw [softmax, div_le_one (sum_exp_pos i x)]
  exact Finset.single_le_sum (f := fun j => Real.exp (x j)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)

/-- the derivative of `softmax` -/
def softmaxDeriv (x : Fin n → ℝ) (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  softmax x i • (.proj i - ∑ j, softmax x j • .proj j)

theorem softmaxDeriv_apply (x h : Fin n → ℝ) (i : Fin n) :
    softmaxDeriv x i h = softmax x i * (h i - ∑ j, softmax x j * h j) := by
  simp [softmaxDeriv, sum_apply]

theorem hasFDerivAt_softmax (x : Fin n → ℝ) (i : Fin n) : HasFDerivAt (fun x => softmax x i) (softmaxDeriv x i) x := by
  have hS := sum_exp_pos i x
  have h1 : ∀ j, HasFDerivAt (fun x : Fin n → ℝ => Real.exp (x j)) (Real.exp (x j) • .proj j) x := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt.exp
  have h2 : HasFDerivAt (fun x : Fin n → ℝ => ∑ j, Real.exp (x j)) (∑ j, Real.exp (x j) • .proj j) x :=
    HasFDerivAt.fun_sum fun j _ => h1 j
  have h3 := (h1 i).fun_mul ((hasDerivAt_inv hS.ne').comp_hasFDerivAt x h2)
  refine HasFDerivAt.congr_fderiv (f := fun x => softmax x i) h3 ?_
  ext h
  rw [softmaxDeriv_apply]
  simp only [softmax, Function.comp_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  ring

theorem abs_softmaxDeriv_le (x : Fin n → ℝ) (i : Fin n) : ‖softmaxDeriv x i‖ ≤ 2 := by
  have : NeZero n := ⟨fun h => (h ▸ i).elim0⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_
  rw [softmaxDeriv_apply, norm_mul, Real.norm_of_nonneg (softmax_pos x i).le]
  have h1 : ‖∑ j, softmax x j * h j‖ ≤ ‖h‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j, softmax x j * ‖h‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Real.norm_of_nonneg (softmax_pos x j).le]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (softmax_pos x j).le
      _ = ‖h‖ := by rw [← Finset.sum_mul, sum_softmax, one_mul]
  have h2 := (norm_sub_le (h i) (∑ j, softmax x j * h j)).trans (add_le_add (norm_le_pi_norm h i) h1)
  calc _ ≤ 1 * (‖h‖ + ‖h‖) := mul_le_mul (softmax_le_one x i) h2 (norm_nonneg _) zero_le_one
    _ = 2 * ‖h‖ := by ring

theorem continuous_softmax (i : Fin n) : Continuous fun x : Fin n → ℝ => softmax x i :=
  (continuous_iff_continuousAt.2 fun x => (hasFDerivAt_softmax x i).continuousAt)

theorem continuous_softmaxDeriv (i : Fin n) : Continuous fun x : Fin n → ℝ => softmaxDeriv x i := by
  unfold softmaxDeriv
  exact (continuous_softmax i).smul (continuous_const.sub (continuous_finsetSum _ fun j _ => (continuous_softmax j).smul continuous_const))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

attribute [local irreducible] softmaxDeriv softmax in
/-- differentiation of `∫ w_i(y) k(y) dν(y)` when the exponents are linear in the parameter with coefficients of linear
growth in `y` -/
theorem contDiff_integral_softmax {Z G : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ν : PTwo V) {l : V → Z →L[ℝ] (Fin n → ℝ)} (hl : Continuous l) {L : ℝ} (hL : ∀ y, ‖l y‖ ≤ L * (1 + ‖y‖))
    {k : V → G} (hk : Continuous k) (hkM : ∀ y, ‖k y‖ ≤ 1 + ‖y‖) (i : Fin n) :
    ContDiff ℝ 1 (fun θ : Z => ∫ y, softmax (l y θ) i • k y ∂ν.meas) ∧
      ∀ θ d, fderiv ℝ (fun θ : Z => ∫ y, softmax (l y θ) i • k y ∂ν.meas) θ d =
        ∫ y, softmaxDeriv (l y θ) i (l y d) • k y ∂ν.meas := by
  have hsq : Integrable (fun y : V => (1 + ‖y‖) ^ 2) ν.meas := by
    have h1 := hasFiniteMoment_iff_memLp_id.1 ν.hasFiniteMoment
    have h2 : MemLp (fun y : V => 1 + ‖y‖) 2 ν.meas := (memLp_const 1).add h1.norm
    exact h2.integrable_sq
  have hi1 : Integrable (fun y : V => 1 + ‖y‖) ν.meas := hsq.mono' (by fun_prop) (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg y])
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 0)
  have hla : Continuous fun z : Z × V => l z.2 z.1 := (hl.comp continuous_snd).clm_apply continuous_fst
  -- the derivative of the integrand
  set F' : Z → V → Z →L[ℝ] G := fun θ y => ((softmaxDeriv (l y θ) i).comp (l y)).smulRight (k y) with hF'
  have c1 : Continuous fun z : Z × V => F' z.1 z.2 :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Z G).continuous₂.comp
      ((((continuous_softmaxDeriv i).comp hla).clm_comp (hl.comp continuous_snd)).prodMk (hk.comp continuous_snd))
  have m1 : ∀ θ, AEStronglyMeasurable (F' θ) ν.meas := fun θ =>
    (c1.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  have m0 : ∀ θ, AEStronglyMeasurable (fun y => softmax (l y θ) i • k y) ν.meas := fun θ =>
    (((continuous_softmax i).comp (hla.comp (Continuous.prodMk continuous_const continuous_id))).smul hk).aestronglyMeasurable
  have b1 : ∀ θ y, ‖F' θ y‖ ≤ 2 * L * (1 + ‖y‖) ^ 2 := fun θ y => by
    rw [hF', ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ (2 * (L * (1 + ‖y‖))) * (1 + ‖y‖) := by
          refine mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (hkM y) (norm_nonneg _) (by positivity)
          exact mul_le_mul (abs_softmaxDeriv_le _ i) (hL y) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have i1 : Integrable (fun y : V => 2 * L * (1 + ‖y‖) ^ 2) ν.meas := hsq.const_mul _
  have hd : ∀ θ, HasFDerivAt (fun θ : Z => ∫ y, softmax (l y θ) i • k y ∂ν.meas) (∫ y, F' θ y ∂ν.meas) θ := fun θ => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ) (F' := F')
      (bound := fun y => 2 * L * (1 + ‖y‖) ^ 2) univ_mem (Eventually.of_forall m0) ?_ (m1 θ)
      (ae_of_all _ fun y θ _ => b1 θ y) i1 (ae_of_all _ fun y θ _ => ?_)
    · refine hi1.mono' (m0 θ) (ae_of_all _ fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (softmax_pos _ i).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (softmax_le_one _ i)).trans (hkM y)
    · have h1 : HasFDerivAt (fun θ : Z => softmax (l y θ) i) ((softmaxDeriv (l y θ) i).comp (l y)) θ :=
        HasFDerivAt.comp (g := fun x : Fin n → ℝ => softmax x i) θ (hasFDerivAt_softmax (l y θ) i) (l y).hasFDerivAt
      exact h1.smul_const (k y)
  refine ⟨contDiff_one_iff_hasFDerivAt.2 ⟨fun θ => ∫ y, F' θ y ∂ν.meas, ?_, hd⟩, fun θ d => ?_⟩
  · exact continuous_of_dominated m1 (fun θ => ae_of_all _ (b1 θ)) i1
      (ae_of_all _ fun y => c1.comp (Continuous.prodMk continuous_id continuous_const))
  · rw [(hd θ).fderiv, ContinuousLinearMap.integral_apply (i1.mono' (m1 θ) (ae_of_all _ (b1 θ)))]
    rfl

end SGF
