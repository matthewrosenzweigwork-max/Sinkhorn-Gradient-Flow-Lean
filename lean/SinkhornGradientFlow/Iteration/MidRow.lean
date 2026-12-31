module
public import SinkhornGradientFlow.GaussianTarget.Midpoint
public import SinkhornGradientFlow.Linear.SelfKernel
import SinkhornGradientFlow.GaussianTarget.SelfSquare
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Empirical.ConditionalCovariance

/-! # The midpoint variable given `X = x`

Manuscript, Section 7.2, lines 9286–9345: the joint law of `(X', Z)` given `X = x`, for every `x`, obtained by fixing `x` in
(midjoint) and normalizing in `(z, x')`. Its `X'` marginal is the self conditional law, and given `Z = z` the mean of `X'`
is `w(z)` independently of `x`. This gives (ng:selfmean) and its derivative as identities between functions of `x`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V}

/-- the law of `(X', G)` given `X = x` -/
@[expose] def rowMid (ε : Coeff) (q : PTwo V) (x : V) : Measure (V × V) :=
  (rowLaw ε q (Lin.selfPot ε q) x).prod (stdGaussian V)

/-- `Z` given `X = x`, as a function of `(X', G)` -/
@[expose] def midAt (ε : Coeff) (x : V) (w : V × V) : V := smoothMidpoint ε ((x, w.1), w.2)

instance isProbabilityMeasure_rowMid (x : V) : IsProbabilityMeasure (rowMid ε q x) := by
  have := Lin.isProbabilityMeasure_rowLaw_selfPot ε q x
  unfold rowMid; infer_instance

@[fun_prop] theorem measurable_midAt (x : V) : Measurable (midAt ε x) := by unfold midAt; fun_prop

/-- the common conditional law of `X` and `X'` given `Z = z` -/
@[expose] def midCond (ε : Coeff) (q : PTwo V) : Kernel V V := midRow ε q (Lin.selfPot ε q)

instance : IsFiniteKernel (midCond ε q) := by unfold midCond; infer_instance

/-- integrals against the conditional law of `X'` given `X = x` in terms of the self factor -/
theorem lintegral_rowLaw_selfPot (x : V) {H : V → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂rowLaw ε q (Lin.selfPot ε q) x = ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - Lin.selfPot ε q x) / ε.1)) *
      ∫⁻ y, gaussK ε x y * H y ∂selfFactor ε q (Lin.selfPot ε q) := by
  have hε := ε.2
  rw [Lin.rowLaw_selfPot, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hH, selfFactor,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by unfold gaussK; fun_prop),
    ← lintegral_const_mul _ (by unfold gaussK; fun_prop)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [gaussK, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add, ← Real.exp_add, Lin.kern]
  congr 3
  rw [norm_sub_sq_real]
  field_simp
  ring

theorem midAt_eq (ε : Coeff) (x x' g : V) : midAt ε x (x', g) = (2⁻¹ : ℝ) • (x + x') + (√ε.1 / 2) • g := by
  have e : √ε.1 / 2 = 2⁻¹ * √ε.1 := by ring
  rw [midAt, smoothMidpoint, smul_add, smul_smul, e]

theorem lintegral_midAt (ε : Coeff) (x x' : V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    gaussK ε x x' * ∫⁻ g, F (midAt ε x (x', g)) ∂stdGaussian V =
      ∫⁻ z, midConst V ε * midWeight ε z x * (midWeight ε z x' * F z) := by
  simp only [midAt_eq]
  rw [lintegral_add_smul_stdGaussian ε _ hF, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun z => ?_
  have := gaussK_mul_midWeight ε x x' z
  calc _ = midConst V ε * (gaussK ε x x' * ENNReal.ofReal
        (Real.exp (-(2 * ‖z - (2⁻¹ : ℝ) • (x + x')‖ ^ 2) / ε.1))) * F z := by ring
    _ = _ := by rw [this]; ring

/-- the joint law of `(Z, X')` given `X = x` -/
theorem lintegral_rowMid (x : V) {F : V × V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (midAt ε x w, w.1) ∂rowMid ε q x = ENNReal.ofReal (Real.exp ((‖x‖ ^ 2 / 2 - Lin.selfPot ε q x) / ε.1)) *
      ∫⁻ z, midConst V ε * midWeight ε z x * ∫⁻ x', midWeight ε z x' * F (z, x') ∂selfFactor ε q (Lin.selfPot ε q) := by
  have hw' (z : V) : Measurable fun x' => midWeight ε z x' := by unfold midWeight; fun_prop
  have m1 : Measurable fun w : V × V => F (midAt ε x w, w.1) := hF.comp (by fun_prop)
  have m2 : Measurable fun x' => ∫⁻ g, F (midAt ε x (x', g), x') ∂stdGaussian V := m1.lintegral_prod_right'
  rw [rowMid, lintegral_prod _ m1.aemeasurable, lintegral_rowLaw_selfPot x m2]
  congr 1
  have h2 (x' : V) := lintegral_midAt ε x x' (F := fun z => F (z, x')) (hF.comp (by fun_prop))
  simp only [h2]
  have m3 : Measurable fun p : V × V => midConst V ε * midWeight ε p.2 x * (midWeight ε p.2 p.1 * F (p.2, p.1)) := by
    unfold midWeight; fun_prop
  rw [lintegral_lintegral_swap m3.aemeasurable]
  refine lintegral_congr fun z => ?_
  have m4 : Measurable fun x' => midWeight ε z x' * F (z, x') := (hw' z).mul (hF.comp (by fun_prop))
  exact lintegral_const_mul _ m4

/-- **given `Z = z`, the variable `X'` has the law `midCond z`, independently of `x`**, l. 9317–9321 -/
theorem map_rowMid (x : V) : (rowMid ε q x).map (fun w => (midAt ε x w, w.1)) =
    ((rowMid ε q x).map (midAt ε x)) ⊗ₘ midCond ε q := by
  have h := Lin.isDualPair_selfPot ε q
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), Measure.lintegral_compProd hF,
    lintegral_map hF.lintegral_kernel_prod_right' (measurable_midAt x), lintegral_rowMid x hF,
    lintegral_rowMid x (F := fun p => ∫⁻ y, F (p.1, y) ∂midCond ε q p.1)
      (hF.lintegral_kernel_prod_right'.comp measurable_fst)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_midMass_ne_top] with z hz
  have hz0 := h.midMass_ne_zero z
  have hw : Measurable fun x => midWeight ε z x := by unfold midWeight; fun_prop
  rw [lintegral_mul_const _ hw, midCond, lintegral_midRow z (F := fun y => F (z, y)) (by fun_prop), ← midMass, ← mul_assoc (midMass ε q (Lin.selfPot ε q) z),
    ENNReal.mul_inv_cancel hz0 hz, one_mul]

/-- `w(z)·u`, the mean of `X·u` given `Z = z` -/
@[expose] def midCondMean (ε : Coeff) (q : PTwo V) (u : V) (z : V) : ℝ := ∫ y, ⟪y, u⟫ ∂midCond ε q z

theorem measurable_midCondMean (u : V) : Measurable (midCondMean ε q u) :=
  (StronglyMeasurable.integral_kernel_prod_right' (f := fun p : V × V => ⟪p.2, u⟫)
    (Measurable.stronglyMeasurable (by fun_prop))).measurable

theorem memLp_rowMid_fst (x u : V) : MemLp (fun w : V × V => ⟪w.1, u⟫) 2 (rowMid ε q x) := by
  have := Lin.isProbabilityMeasure_rowLaw_selfPot ε q x
  have h1 := (Lin.isDualPair_selfPot ε q).memLp_inner_rowLaw (Or.inr rfl) x u
  have h2 : MemLp (fun y => ⟪y, u⟫) 2 (rowLaw ε q (Lin.selfPot ε q) x) := by simpa only [real_inner_comm] using h1
  exact h2.comp_fst (stdGaussian V)

theorem midCondMean_ae_eq (x u : V) : (fun w => midCondMean ε q u (midAt ε x w)) =ᵐ[rowMid ε q x]
    (rowMid ε q x)[fun w => ⟪w.1, u⟫ | MeasurableSpace.comap (midAt ε x) inferInstance] := by
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (measurable_midAt x) measurable_fst
    (map_rowMid (ε := ε) (q := q) x)
  have h2 := condExp_ae_eq_integral_condDistrib (μ := rowMid ε q x) (f := fun y : V => ⟪y, u⟫) (measurable_midAt (ε := ε) x)
    measurable_fst.aemeasurable (Measurable.stronglyMeasurable (by fun_prop)) ((memLp_rowMid_fst x u).integrable one_le_two)
  filter_upwards [h2, ae_of_ae_map (measurable_midAt x).aemeasurable h1] with w h3 h4
  rw [h3, h4]
  rfl

/-- `E[|w(Z)|² | X = x]` is finite for every `x` -/
theorem memLp_midCondMean (x u : V) : MemLp (fun w => midCondMean ε q u (midAt ε x w)) 2 (rowMid ε q x) :=
  (memLp_congr_ae (midCondMean_ae_eq x u)).2 ((memLp_rowMid_fst x u).condExp (by norm_num))

/-- `E[X'·u φ(Z) | X = x] = E[w(Z)·u φ(Z) | X = x]` -/
theorem integral_mul_midAt (x u : V) {φ : V → ℝ} (hφ : Measurable φ)
    (hi : MemLp (fun w => φ (midAt ε x w)) 2 (rowMid ε q x)) :
    ∫ w, ⟪w.1, u⟫ * φ (midAt ε x w) ∂rowMid ε q x = ∫ w, midCondMean ε q u (midAt ε x w) * φ (midAt ε x w) ∂rowMid ε q x := by
  have h1 : Integrable (fun p : V × V => ⟪p.2, u⟫ * φ p.1) ((rowMid ε q x).map fun w => (midAt ε x w, w.1)) :=
    (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) (by fun_prop)).2
      ((memLp_rowMid_fst x u).integrable_mul hi)
  have h2 := integral_map (μ := rowMid ε q x) (φ := fun w => (midAt ε x w, w.1)) (by fun_prop) h1.aestronglyMeasurable
  rw [← h2]
  rw [map_rowMid] at h1 ⊢
  rw [Measure.integral_compProd h1]
  have e (z : V) : ∫ y, ⟪y, u⟫ * φ z ∂midCond ε q z = midCondMean ε q u z * φ z := integral_mul_const _ _
  simp only [e]
  exact integral_map (measurable_midAt x).aemeasurable ((measurable_midCondMean u).mul hφ).aestronglyMeasurable

end SGF
