module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Iteration.MidRow
import SinkhornGradientFlow.GaussianTarget.SelfSquare
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Empirical.ConditionalCovariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-! # The first square and the self mean

Manuscript, Section 7.2, lines 9280–9345: (ng:selfmean) and `DB_{q,q}(x) - Γ = (2/ε) Cov(W(Z), Z | X = x)`, for every `x` and
in every direction, and the first square as an average over `x`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q : PTwo V}

/-- `W(z)·u = (1+ρ) w(z)·u - 2ρ z·u` -/
@[expose] def midW (ε : Coeff) (q : PTwo V) (u : V) (ρ : ℝ) (z : V) : ℝ := (1 + ρ) * midCondMean ε q u z - 2 * ρ * ⟪z, u⟫

theorem measurable_midW (u : V) (ρ : ℝ) : Measurable (midW ε q u ρ) :=
  ((measurable_midCondMean u).const_mul _).sub (by fun_prop)

theorem inner_midAt (x v : V) (w : V × V) : ⟪midAt ε x w, v⟫ = 2⁻¹ * (⟪x, v⟫ + ⟪w.1, v⟫ + √ε.1 * ⟪w.2, v⟫) := by
  rw [midAt, inner_smoothMidpoint]

theorem memLp_rowMid_snd (x u : V) : MemLp (fun w : V × V => ⟪w.2, u⟫) 2 (rowMid ε q x) := by
  have := Lin.isProbabilityMeasure_rowLaw_selfPot ε q x
  exact (memLp_inner_stdGaussian u).comp_snd (rowLaw ε q (Lin.selfPot ε q) x)

theorem memLp_midAt (x v : V) : MemLp (fun w => ⟪midAt ε x w, v⟫) 2 (rowMid ε q x) := by
  simp only [inner_midAt]
  exact (((memLp_const _).add (memLp_rowMid_fst x v)).add ((memLp_rowMid_snd x v).const_mul _)).const_mul _

theorem memLp_midW (x u : V) (ρ : ℝ) : MemLp (fun w => midW ε q u ρ (midAt ε x w)) 2 (rowMid ε q x) :=
  ((memLp_midCondMean x u).const_mul _).sub ((memLp_midAt x u).const_mul _)

/-- the first and second moments of `(X', G)` given `X = x` -/
theorem rowMid_moments (x u v : V) :
    ∫ w, ⟪w.1, u⟫ ∂rowMid ε q x = ⟪condMean ε q q x, u⟫ ∧ ∫ w, ⟪w.2, u⟫ ∂rowMid ε q x = 0 ∧
    ∫ w, ⟪w.1, u⟫ * ⟪w.2, v⟫ ∂rowMid ε q x = 0 ∧ ∫ w, ⟪w.2, u⟫ * ⟪w.2, v⟫ ∂rowMid ε q x = ⟪u, v⟫ ∧
    ∫ w, ⟪w.1, u⟫ * ⟪w.1, v⟫ ∂rowMid ε q x - ⟪condMean ε q q x, u⟫ * ⟪condMean ε q q x, v⟫ =
      ε.1 * ⟪fderiv ℝ (condMean ε q q) x v, u⟫ := by
  have := Lin.isProbabilityMeasure_rowLaw_selfPot ε q x
  have hd := Lin.isDualPair_selfPot ε q
  have i1 : Integrable (fun y : V => y) (rowLaw ε q (Lin.selfPot ε q) x) :=
    (hd.memLp_id_rowLaw (Or.inr rfl) x).integrable one_le_two
  have e1 (F : V → ℝ) : ∫ w, F w.1 ∂rowMid ε q x = ∫ y, F y ∂rowLaw ε q (Lin.selfPot ε q) x := by
    have := integral_prod_mul (μ := rowLaw ε q (Lin.selfPot ε q) x) (ν := stdGaussian V) F (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    exact this
  have e2 (F : V → ℝ) : ∫ w, F w.2 ∂rowMid ε q x = ∫ y, F y ∂stdGaussian V := by
    have := integral_prod_mul (μ := rowLaw ε q (Lin.selfPot ε q) x) (ν := stdGaussian V) (fun _ => (1 : ℝ)) F
    simp only [one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1 fun y => ⟪y, u⟫, hd.condMean_eq, real_inner_comm, ← integral_inner i1]
    simp only [real_inner_comm]
  · rw [e2 fun y => ⟪y, u⟫, integral_inner_stdGaussian]
  · refine (integral_prod_mul (μ := rowLaw ε q (Lin.selfPot ε q) x) (ν := stdGaussian V) (fun y => ⟪y, u⟫)
      fun y => ⟪y, v⟫).trans ?_
    rw [integral_inner_stdGaussian, mul_zero]
  · rw [e2 fun y => ⟪y, u⟫ * ⟪y, v⟫]
    have h1 := Probability.covariance_inner_stdGaussian (E := V) u v
    have e (u : V) : (fun x : V => ⟪u, x⟫) = fun x => ⟪x, u⟫ := funext fun x => real_inner_comm _ _
    rw [e u, e v, covariance_eq_sub (memLp_inner_stdGaussian u) (memLp_inner_stdGaussian v), integral_inner_stdGaussian, zero_mul,
      sub_zero] at h1
    exact h1
  · rw [e1 fun y => ⟪y, u⟫ * ⟪y, v⟫, (hd.inner_fderiv_condMean_eq_covariance (Or.inr rfl) x v u).1]
    simp only [mul_comm]

/-- **(ng:selfmean)**, l. 9298, for every `x` -/
theorem integral_midW (x u : V) (ρ : ℝ) :
    ∫ w, midW ε q u ρ (midAt ε x w) ∂rowMid ε q x = ⟪condMean ε q q x, u⟫ - ρ * ⟪x, u⟫ := by
  obtain ⟨m1, m2, -⟩ := rowMid_moments (ε := ε) (q := q) x u u
  have h1 := integral_mul_midAt (ε := ε) (q := q) x u (φ := fun _ => 1) measurable_const (memLp_const _)
  simp only [mul_one] at h1
  have i1 := (memLp_rowMid_fst (ε := ε) (q := q) x u).integrable one_le_two
  have i2 := (memLp_rowMid_snd (ε := ε) (q := q) x u).integrable one_le_two
  have h2 : ∫ w, ⟪midAt ε x w, u⟫ ∂rowMid ε q x = 2⁻¹ * (⟪x, u⟫ + ⟪condMean ε q q x, u⟫) := by
    simp only [inner_midAt]
    have i3 : Integrable (fun w : V × V => ⟪x, u⟫ + ⟪w.1, u⟫) (rowMid ε q x) := (integrable_const _).add i1
    rw [integral_const_mul, integral_add i3 (i2.const_mul _), integral_add (integrable_const _) i1, integral_const_mul, m1, m2]
    simp
  simp only [midW]
  rw [integral_sub (((memLp_midCondMean x u).integrable one_le_two).const_mul _)
    (((memLp_midAt x u).integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, ← h1, m1, h2]
  ring

/-- **the derivative of the self mean**, l. 9322: `DB_{q,q}(x) - Γ = (2/ε) Cov(W(Z), Z | X = x)` -/
theorem covariance_midW (x u v : V) (ρ : ℝ) :
    2 * cov[fun w => midW ε q u ρ (midAt ε x w), fun w => ⟪midAt ε x w, v⟫; rowMid ε q x] =
      ε.1 * (⟪fderiv ℝ (condMean ε q q) x v, u⟫ - ρ * ⟪v, u⟫) := by
  have hε := ε.2
  obtain ⟨m1, m2, m3, m4, m5⟩ := rowMid_moments (ε := ε) (q := q) x u v
  obtain ⟨n1, n2, n3, -, -⟩ := rowMid_moments (ε := ε) (q := q) x v u
  have hW := memLp_midW (ε := ε) (q := q) x u ρ
  have Lu := memLp_rowMid_fst (ε := ε) (q := q) x u
  have Lv := memLp_rowMid_fst (ε := ε) (q := q) x v
  have Gu := memLp_rowMid_snd (ε := ε) (q := q) x u
  have Gv := memLp_rowMid_snd (ε := ε) (q := q) x v
  have Zu := memLp_midAt (ε := ε) (q := q) x u
  have Zv := memLp_midAt (ε := ε) (q := q) x v
  have iau := Lu.integrable one_le_two
  have iav := Lv.integrable one_le_two
  have igu := Gu.integrable one_le_two
  have igv := Gv.integrable one_le_two
  have i1 : Integrable (fun w : V × V => ⟪w.1, u⟫ * ⟪w.1, v⟫) (rowMid ε q x) := Lu.integrable_mul Lv
  have i2 : Integrable (fun w : V × V => ⟪w.1, u⟫ * ⟪w.2, v⟫) (rowMid ε q x) := Lu.integrable_mul Gv
  have i3 : Integrable (fun w : V × V => ⟪w.1, v⟫ * ⟪w.2, u⟫) (rowMid ε q x) := Lv.integrable_mul Gu
  have i4 : Integrable (fun w : V × V => ⟪w.2, u⟫ * ⟪w.2, v⟫) (rowMid ε q x) := Gu.integrable_mul Gv
  -- `E[w(Z)·u Z·v] = E[X'·u Z·v]`
  have h1 := integral_mul_midAt (ε := ε) (q := q) x u (φ := fun z => ⟪z, v⟫) (by fun_prop) Zv
  have h2 : ∫ w, ⟪w.1, u⟫ * ⟪midAt ε x w, v⟫ ∂rowMid ε q x =
      2⁻¹ * (⟪x, v⟫ * ⟪condMean ε q q x, u⟫ + ∫ w, ⟪w.1, u⟫ * ⟪w.1, v⟫ ∂rowMid ε q x) := by
    have e (w : V × V) : ⟪w.1, u⟫ * ⟪midAt ε x w, v⟫ =
        2⁻¹ * ⟪x, v⟫ * ⟪w.1, u⟫ + 2⁻¹ * (⟪w.1, u⟫ * ⟪w.1, v⟫) + 2⁻¹ * √ε.1 * (⟪w.1, u⟫ * ⟪w.2, v⟫) := by
      rw [inner_midAt]; ring
    simp only [e]
    rw [(integral_comb iau i1 i2 _ _ _).2, m1, m3]
    ring
  have h3 : ∫ w, ⟪midAt ε x w, u⟫ * ⟪midAt ε x w, v⟫ ∂rowMid ε q x = 4⁻¹ * (⟪x, u⟫ * ⟪x, v⟫ +
      ⟪x, u⟫ * ⟪condMean ε q q x, v⟫ + ⟪x, v⟫ * ⟪condMean ε q q x, u⟫ + ∫ w, ⟪w.1, u⟫ * ⟪w.1, v⟫ ∂rowMid ε q x +
        ε.1 * ⟪u, v⟫) := by
    have e (w : V × V) : ⟪midAt ε x w, u⟫ * ⟪midAt ε x w, v⟫ =
        4⁻¹ * (⟪x, u⟫ * ⟪x, v⟫ + ⟪x, u⟫ * ⟪w.1, v⟫ + ⟪x, v⟫ * ⟪w.1, u⟫) +
        4⁻¹ * (⟪w.1, u⟫ * ⟪w.1, v⟫ + √ε.1 * (⟪w.1, u⟫ * ⟪w.2, v⟫) + √ε.1 * (⟪w.1, v⟫ * ⟪w.2, u⟫)) +
        4⁻¹ * (√ε.1 * ⟪x, u⟫ * ⟪w.2, v⟫ + √ε.1 * ⟪x, v⟫ * ⟪w.2, u⟫ + ε.1 * (⟪w.2, u⟫ * ⟪w.2, v⟫)) := by
      rw [inner_midAt, inner_midAt]
      have := Real.sq_sqrt hε.le
      linear_combination (4⁻¹ * ⟪w.2, u⟫ * ⟪w.2, v⟫) * this
    simp only [e]
    have j1 := integral_comb (integrable_const (μ := rowMid ε q x) (⟪x, u⟫ * ⟪x, v⟫)) iav iau 1 ⟪x, u⟫ ⟪x, v⟫
    have j2 := integral_comb i1 i2 i3 1 √ε.1 √ε.1
    have j3 := integral_comb igv igu i4 (√ε.1 * ⟪x, u⟫) (√ε.1 * ⟪x, v⟫) ε.1
    simp only [one_mul] at j1 j2 j3
    rw [(integral_comb j1.1 j2.1 j3.1 _ _ _).2, j1.2, j2.2, j3.2, n1, m1, m3, n3, n2, m2, m4]
    simp
    ring
  have h4 : ∫ w, midW ε q u ρ (midAt ε x w) * ⟪midAt ε x w, v⟫ ∂rowMid ε q x =
      (1 + ρ) * ∫ w, ⟪w.1, u⟫ * ⟪midAt ε x w, v⟫ ∂rowMid ε q x -
        2 * ρ * ∫ w, ⟪midAt ε x w, u⟫ * ⟪midAt ε x w, v⟫ ∂rowMid ε q x := by
    have e (w : V × V) : midW ε q u ρ (midAt ε x w) * ⟪midAt ε x w, v⟫ =
        (1 + ρ) * (midCondMean ε q u (midAt ε x w) * ⟪midAt ε x w, v⟫) -
          2 * ρ * (⟪midAt ε x w, u⟫ * ⟪midAt ε x w, v⟫) := by rw [midW]; ring
    simp only [e]
    have k1 : Integrable (fun w => midCondMean ε q u (midAt ε x w) * ⟪midAt ε x w, v⟫) (rowMid ε q x) :=
      (memLp_midCondMean x u).integrable_mul Zv
    have k2 : Integrable (fun w => ⟪midAt ε x w, u⟫ * ⟪midAt ε x w, v⟫) (rowMid ε q x) := Zu.integrable_mul Zv
    rw [integral_sub (k1.const_mul _) (k2.const_mul _), integral_const_mul, integral_const_mul, h1]
  have h5 : ∫ w, ⟪midAt ε x w, v⟫ ∂rowMid ε q x = 2⁻¹ * (⟪x, v⟫ + ⟪condMean ε q q x, v⟫) := by
    have e (w : V × V) : ⟪midAt ε x w, v⟫ = 2⁻¹ * ⟪x, v⟫ + 2⁻¹ * ⟪w.1, v⟫ + 2⁻¹ * √ε.1 * ⟪w.2, v⟫ := by
      rw [inner_midAt]; ring
    simp only [e]
    rw [(integral_comb (integrable_const _) iav igv _ _ _).2, n1, n2]
    simp
    ring
  rw [covariance_eq_sub hW Zv]
  simp only [Pi.mul_apply]
  rw [h4, h2, h3, h5, integral_midW, real_inner_comm u v]
  linear_combination m5

/-- `E[(Z·v)² | X = x] ≤ C (1 + |x|²)`, in terms of the row -/
theorem integral_midAt_sq_le (x v : V) : ∫ w, ⟪midAt ε x w, v⟫ ^ 2 ∂rowMid ε q x ≤
    ‖v‖ ^ 2 * (‖x‖ ^ 2 + ∫ y, ‖y‖ ^ 2 ∂rowLaw ε q (Lin.selfPot ε q) x + ε.1) := by
  have hε := ε.2
  have := Lin.isProbabilityMeasure_rowLaw_selfPot ε q x
  have hd := Lin.isDualPair_selfPot ε q
  obtain ⟨-, -, -, m4, -⟩ := rowMid_moments (ε := ε) (q := q) x v v
  have Lv := memLp_rowMid_fst (ε := ε) (q := q) x v
  have Gv := memLp_rowMid_snd (ε := ε) (q := q) x v
  have i0 : Integrable (fun y : V => ‖y‖ ^ 2) (rowLaw ε q (Lin.selfPot ε q) x) :=
    (hd.memLp_id_rowLaw (Or.inr rfl) x).integrable_norm_pow two_ne_zero
  have e1 : ∫ w, ‖w.1‖ ^ 2 ∂rowMid ε q x = ∫ y, ‖y‖ ^ 2 ∂rowLaw ε q (Lin.selfPot ε q) x := by
    have := integral_prod_mul (μ := rowLaw ε q (Lin.selfPot ε q) x) (ν := stdGaussian V) (fun y => ‖y‖ ^ 2) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    exact this
  have i1 : Integrable (fun w : V × V => ‖w.1‖ ^ 2) (rowMid ε q x) := i0.comp_fst (stdGaussian V)
  have key (w : V × V) : ⟪midAt ε x w, v⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 + ‖v‖ ^ 2 * ‖w.1‖ ^ 2 + ε.1 * (⟪w.2, v⟫ * ⟪w.2, v⟫) := by
    rw [inner_midAt]
    have a1 : ⟪x, v⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]; gcongr; rw [mul_comm]; exact abs_real_inner_le_norm _ _
    have a2 : ⟪w.1, v⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖w.1‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]; gcongr; rw [mul_comm]; exact abs_real_inner_le_norm _ _
    have a3 : (√ε.1 * ⟪w.2, v⟫) ^ 2 = ε.1 * (⟪w.2, v⟫ * ⟪w.2, v⟫) := by rw [mul_pow, Real.sq_sqrt hε.le]; ring
    nlinarith [sq_nonneg (⟪x, v⟫ - ⟪w.1, v⟫), sq_nonneg (⟪x, v⟫ - √ε.1 * ⟪w.2, v⟫), sq_nonneg (⟪w.1, v⟫ - √ε.1 * ⟪w.2, v⟫)]
  have i4 : Integrable (fun w : V × V => ⟪w.2, v⟫ * ⟪w.2, v⟫) (rowMid ε q x) := Gv.integrable_mul Gv
  have j := integral_comb (integrable_const (μ := rowMid ε q x) (‖v‖ ^ 2 * ‖x‖ ^ 2)) i1 i4 1 (‖v‖ ^ 2) ε.1
  simp only [one_mul] at j
  refine (integral_mono (memLp_midAt x v).integrable_sq j.1 key).trans (le_of_eq ?_)
  rw [j.2, e1, m4, real_inner_self_eq_norm_sq]
  simp
  ring

/-- the first square as an average over `x`: `D_s = ρ⁻¹ ∫ E[(W(Z)·u)² | X = x] dq(x)` -/
theorem selfDefect_eq_rowMid (ε : Coeff) (q : PTwo V) (u : V) (ρ : ℝ) :
    Integrable (fun x => ∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x) q.meas ∧
      selfDefect ε q u ρ = ρ⁻¹ * ∫ x, ∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x ∂q.meas := by
  have hd := Lin.isDualPair_selfPot ε q
  -- the conditional expectation is a function of `Z`
  have h1 : (fun w => midCondMean ε q u (smoothMidpoint ε w)) =ᵐ[midSpace ε q]
      (midSpace ε q)[fun w => ⟪w.1.1, u⟫ | MeasurableSpace.comap (smoothMidpoint ε) inferInstance] := by
    have h2 := condExp_ae_eq_integral_condDistrib (μ := midSpace ε q) (Y := fun w : (V × V) × V => w.1.1)
      (f := fun y : V => ⟪y, u⟫) (measurable_smoothMidpoint ε)
      (Measurable.aemeasurable (by fun_prop)) (Measurable.stronglyMeasurable (by fun_prop)) ((memLp_midX q ε u).integrable one_le_two)
    filter_upwards [h2, ae_of_ae_map (measurable_smoothMidpoint ε).aemeasurable hd.condDistrib_midpoint.1] with w h3 h4
    rw [h3, h4]
    rfl
  have L1 : MemLp (fun w => midCondMean ε q u (smoothMidpoint ε w)) 2 (midSpace ε q) :=
    (memLp_congr_ae h1).2 ((memLp_midX q ε u).condExp (by norm_num))
  have L2 : MemLp (fun w => midW ε q u ρ (smoothMidpoint ε w)) 2 (midSpace ε q) :=
    (L1.const_mul _).sub ((memLp_midZ q ε u).const_mul _)
  have h2 : selfDefect ε q u ρ = ρ⁻¹ * ∫ w, midW ε q u ρ (smoothMidpoint ε w) ^ 2 ∂midSpace ε q := by
    unfold selfDefect
    simp only
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h1] with w hw
    rw [midW, hw]
    rfl
  have i1 : Integrable (fun w => midW ε q u ρ (smoothMidpoint ε w) ^ 2)
      ((q.meas ⊗ₘ rowKernel ε q hd.measurable_right).prod (stdGaussian V)) := by
    rw [← hd.optimalPlan_eq_compProd]; exact L2.integrable_sq
  have i2 := i1.integral_prod_left
  have i3 := i2.integral_compProd
  have e (x : V) : ∫ w, midW ε q u ρ (midAt ε x w) ^ 2 ∂rowMid ε q x =
      ∫ y, ∫ g, midW ε q u ρ (smoothMidpoint ε ((x, y), g)) ^ 2 ∂stdGaussian V ∂rowKernel ε q hd.measurable_right x := by
    have := Lin.isProbabilityMeasure_rowLaw_selfPot ε q x
    exact integral_prod (μ := rowLaw ε q (Lin.selfPot ε q) x) (ν := stdGaussian V) _ (memLp_midW x u ρ).integrable_sq
  simp only [e]
  refine ⟨i3, ?_⟩
  rw [h2, midSpace, hd.optimalPlan_eq_compProd, integral_prod _ i1, Measure.integral_compProd i2]

end SGF
