module
public import SinkhornGradientFlow.Interval.KernelSmooth
import SinkhornGradientFlow.Interval.ExpBounds
import Mathlib.Tactic

/-! # Locally uniform convergence in the column formula

Manuscript lines 11101-11113: the second line of (sc:column) converges locally uniformly in `x`, also after one derivative in `x`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

theorem tendsto_tail {μ : Measure ℝ} {G : ℝ → ℝ} (hG : Integrable G μ) :
    Tendsto (fun N : ℝ => ∫ y in (Icc (-N) N)ᶜ, G y ∂μ) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := μ) (f := G) (s := fun N : ℝ => (Icc (-N) N)ᶜ) (fun N => measurableSet_Icc.compl)
    (fun N N' h => compl_subset_compl.2 (Icc_subset_Icc (neg_le_neg h) h)) ⟨0, hG.integrableOn⟩
  have e : ⋂ N : ℝ, (Icc (-N) N)ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    exact (mem_iInter.1 hy |y|) (abs_le.1 le_rfl)
  rwa [e, setIntegral_empty] at h

/-- integrals over `[-N,N]` converge uniformly in a parameter if the integrands are dominated -/
theorem tendstoLocallyUniformly_of_dominated {μ : Measure ℝ} {φ : ℝ → ℝ → ℝ} (hi : ∀ x, Integrable (φ x) μ)
    (hdom : ∀ R : ℝ, 0 ≤ R → ∃ G : ℝ → ℝ, Integrable G μ ∧ ∀ x, |x| ≤ R → ∀ y, |φ x y| ≤ G y) :
    TendstoLocallyUniformly (fun (N : ℝ) x => ∫ y in Icc (-N) N, φ x y ∂μ) (fun x => ∫ y, φ x y ∂μ) atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun S hS => ?_
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  obtain ⟨G, hG, hle⟩ := hdom (max R 0) (le_max_right _ _)
  refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
  filter_upwards [(tendsto_tail hG).eventually (eventually_lt_nhds he)] with N hN x hx
  have hx' : |x| ≤ max R 0 := by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have h1 := integral_add_compl (measurableSet_Icc (a := -N) (b := N)) (hi x)
  rw [Real.dist_eq, ← h1, add_sub_cancel_left]
  refine lt_of_le_of_lt ?_ hN
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hG.integrableOn (.of_forall fun y => hle x hx' y)

section
variable {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ} (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g)
  (hs : IsDualPair unitCoeff s s fs fs)

include h hd in
theorem hasDerivAt_condMean {m C : ℝ} (w : IsHeatWeight (lineW U s f) m C) (x : ℝ) :
    HasDerivAt (condMean unitCoeff s p) (slopeB (lineW U s f) x) x := by
  rw [show condMean unitCoeff s p = _ from funext (condMean_cross_eq h hd), (heatU_eq hd h.potential w zero_le_one).2.1]
  exact w.hasDerivAt_meanB x

include h hd in
theorem hasDerivAt_column_integrand (x y : ℝ) :
    HasDerivAt (fun x => (y - condMean unitCoeff s p x) * heatKernel 1 (x - y))
      (-((deriv (condMean unitCoeff s p) x + (y - x) * (condMean unitCoeff s p x - y)) * heatKernel 1 (x - y))) x := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have h1 := hasDerivAt_condMean h hd (hW f g hd) x
  refine ((h1.const_sub y).fun_mul (hasDerivAt_heatKernel_sub_left x y)).congr_deriv ?_
  rw [h1.deriv]; ring

include hs in
theorem dominated_selfA {q : ℝ → ℝ → ℝ} (hq : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |x| ≤ R → ∀ y, |q x y| ≤ M * (1 + |y|) ^ 2) {R : ℝ}
    (hR : 0 ≤ R) : ∃ G : ℝ → ℝ, Integrable G (selfA s fs) ∧ ∀ x, |x| ≤ R → ∀ y, |q x y * heatKernel 1 (x - y)| ≤ G y := by
  obtain ⟨M, hM, H⟩ := hq R hR
  refine ⟨fun y => M * ((1 + |y|) ^ 2 * Real.exp (R * |y|) * heatKernel 1 (0 - y)), Integrable.const_mul ?_ M, fun x hx y => ?_⟩
  · rw [integrable_heatKernel_selfA hs]
    refine ((allExp_selfSigma hs).integrable_size (R + 1)).mono' (by fun_prop) (.of_forall fun y => ?_)
    rw [zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), show (R + 1) * |y| = R * |y| + |y| by ring, Real.exp_add, sq]
    have := Real.add_one_le_exp |y|
    calc _ = (1 + |y|) * (Real.exp (R * |y|) * (|y| + 1)) := by ring
      _ ≤ _ := by gcongr
  · have h1 : heatKernel 1 (x - y) ≤ Real.exp (R * |y|) * heatKernel 1 (0 - y) := by
      have e : heatKernel 1 (x - y) = Real.exp (x * y - x ^ 2 / 2) * heatKernel 1 (0 - y) := by
        have : Real.exp (-(x - y) ^ 2 / (2 * 1)) = Real.exp (x * y - x ^ 2 / 2) * Real.exp (-(0 - y) ^ 2 / (2 * 1)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [heatKernel, heatKernel, this]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by unfold heatKernel; positivity)
      have : x * y ≤ R * |y| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      nlinarith [sq_nonneg x]
    have h0 : 0 ≤ heatKernel 1 (x - y) := by unfold heatKernel; positivity
    rw [abs_mul, abs_of_nonneg h0]
    calc _ ≤ (M * (1 + |y|) ^ 2) * (Real.exp (R * |y|) * heatKernel 1 (0 - y)) := by gcongr; exact H x hx y
      _ = _ := by ring

include hs in
theorem hasDerivAt_heatZ_aux (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (x : ℝ) :
    Integrable (fun y => -((deriv (condMean unitCoeff s p) x + (y - x) * (condMean unitCoeff s p x - y)) * heatKernel 1 (x - y))) (selfA s fs) ∧
      HasDerivAt (heatZ U s f fs) (∫ y, -((deriv (condMean unitCoeff s p) x + (y - x) * (condMean unitCoeff s p x - y)) * heatKernel 1 (x - y)) ∂selfA s fs) x := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have h1 := hasDerivAt_condMean h hd (hW f g hd) x
  set B := condMean unitCoeff s p with hB
  have hE (n : ℕ) := (allExp_selfSigma hs).integrable (φ := fun _ => 1) aestronglyMeasurable_const (M := 1) (by simp) n x
  have key (u v w : ℝ) : Integrable (fun y => (u * y ^ 2 + v * y + w) * Real.exp (x * y)) (selfSigma s fs) ∧
      ∫ y, (u * y ^ 2 + v * y + w) * Real.exp (x * y) ∂selfSigma s fs = u * expInt (selfSigma s fs) (fun _ => 1) 2 x +
        v * expInt (selfSigma s fs) (fun _ => 1) 1 x + w * expInt (selfSigma s fs) (fun _ => 1) 0 x := by
    have e : (fun y => (u * y ^ 2 + v * y + w) * Real.exp (x * y)) = fun y => u * (y ^ 2 * 1 * Real.exp (x * y)) +
        v * (y ^ 1 * 1 * Real.exp (x * y)) + w * (y ^ 0 * 1 * Real.exp (x * y)) := by funext y; ring
    have i1 := ((hE 2).const_mul u).fun_add ((hE 1).const_mul v)
    have i2 := (hE 0).const_mul w
    rw [e]
    refine ⟨i1.fun_add i2, ?_⟩
    rw [integral_add i1 i2, integral_add ((hE 2).const_mul u) ((hE 1).const_mul v), integral_const_mul, integral_const_mul,
      integral_const_mul]
    rfl
  obtain ⟨k1, k2⟩ := key 1 (-(B x + x)) (x * B x - deriv B x)
  have e : (fun y => -((deriv B x + (y - x) * (B x - y)) * heatKernel 1 (x - y))) =
      fun y => (1 * y ^ 2 + -(B x + x) * y + (x * B x - deriv B x)) * heatKernel 1 (x - y) := by funext y; ring
  rw [e]
  refine ⟨(integrable_heatKernel_selfA hs _ x).2 k1, ?_⟩
  rw [integral_heatKernel_selfA hs, k2]
  have e2 : heatZ U s f fs = fun x => heatKernel 1 x * (expInt (selfSigma s fs) (fun _ => 1) 1 x - B x * expInt (selfSigma s fs) (fun _ => 1) 0 x) := by
    funext x
    rw [heatZ_eq h hd hs, heatOne_eq hs, velocity, ← condMean_self_mul hs]; ring
  rw [e2]
  refine ((IsHeatWeight.hasDerivAt_heatKernel_one x).fun_mul ((hasDerivAt_expInt_selfSigma hs 1 x).fun_sub
    (h1.fun_mul (hasDerivAt_expInt_selfSigma hs 0 x)))).congr_deriv ?_
  rw [h1.deriv]; ring

include h hd hs in
/-- **(sc:column) and the sentence after it**: the integral converges locally uniformly in `x`, also after one derivative in `x` -/
theorem heatZ_column_uniform :
    TendstoLocallyUniformly (fun (N : ℝ) x => ∫ y in Icc (-N) N, (y - condMean unitCoeff s p x) * heatKernel 1 (x - y) ∂selfA s fs)
        (heatZ U s f fs) atTop ∧
      TendstoLocallyUniformly
        (fun (N : ℝ) x => ∫ y in Icc (-N) N, deriv (fun x' => (y - condMean unitCoeff s p x') * heatKernel 1 (x' - y)) x ∂selfA s fs)
        (deriv (heatZ U s f fs)) atTop ∧
      ∀ x, HasDerivAt (heatZ U s f fs) (∫ y, deriv (fun x' => (y - condMean unitCoeff s p x') * heatKernel 1 (x' - y)) x ∂selfA s fs) x := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  have h1 := hasDerivAt_condMean h hd w
  have hBc : Continuous (condMean unitCoeff s p) := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hB'c : Continuous (deriv (condMean unitCoeff s p)) := by
    rw [show deriv (condMean unitCoeff s p) = _ from funext fun x => (h1 x).deriv]; exact w.continuous_slopeB
  have hbd (R : ℝ) (hR : 0 ≤ R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |x| ≤ R → |condMean unitCoeff s p x| ≤ M ∧ |deriv (condMean unitCoeff s p) x| ≤ M := by
    obtain ⟨M₁, h₁⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hBc.continuousOn
    obtain ⟨M₂, h₂⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hB'c.continuousOn
    exact ⟨max (max M₁ M₂) 0, le_max_right _ _, fun x hx => ⟨((h₁ x (abs_le.1 hx)).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((h₂ x (abs_le.1 hx)).trans (le_max_right _ _)).trans (le_max_left _ _)⟩⟩
  have hder (x y : ℝ) := (hasDerivAt_column_integrand h hd x y).deriv
  have haux := hasDerivAt_heatZ_aux hs h hd
  simp only [hder]
  refine ⟨?_, ?_, fun x => (haux x).2⟩
  · rw [show heatZ U s f fs = _ from funext (heatZ_eq_integral h hd hs)]
    refine tendstoLocallyUniformly_of_dominated (integrable_column h hd hs) fun R hR => ?_
    refine dominated_selfA (q := fun x y => y - condMean unitCoeff s p x) hs (fun R hR => ?_) hR
    obtain ⟨M, hM, H⟩ := hbd R hR
    refine ⟨1 + M, by positivity, fun x hx y => ?_⟩
    calc |y - condMean unitCoeff s p x| ≤ |y| + M := (abs_sub _ _).trans (by gcongr; exact (H x hx).1)
      _ ≤ _ := by nlinarith [abs_nonneg y, mul_nonneg hM (abs_nonneg y), sq_nonneg |y|, mul_nonneg hM (sq_nonneg |y|)]
  · rw [show deriv (heatZ U s f fs) = _ from funext fun x => (haux x).2.deriv]
    refine tendstoLocallyUniformly_of_dominated (fun x => (haux x).1) fun R hR => ?_
    have := dominated_selfA (q := fun x y => -(deriv (condMean unitCoeff s p) x + (y - x) * (condMean unitCoeff s p x - y))) hs (fun R hR => ?_) hR
    · simpa only [neg_mul] using this
    obtain ⟨M, hM, H⟩ := hbd R hR
    refine ⟨M + (1 + R) * (1 + M), by positivity, fun x hx y => ?_⟩
    have hy := abs_nonneg y
    have h2 : |(y - x) * (condMean unitCoeff s p x - y)| ≤ ((1 + R) * (1 + |y|)) * ((1 + M) * (1 + |y|)) := by
      rw [abs_mul]
      gcongr
      · calc |y - x| ≤ |y| + R := (abs_sub _ _).trans (by gcongr)
          _ ≤ _ := by nlinarith [mul_nonneg hR hy]
      · calc |condMean unitCoeff s p x - y| ≤ M + |y| := (abs_sub _ _).trans (by gcongr; exact (H x hx).1)
          _ ≤ _ := by nlinarith [mul_nonneg hM hy]
    rw [abs_neg]
    calc _ ≤ M * 1 + ((1 + R) * (1 + |y|)) * ((1 + M) * (1 + |y|)) := (abs_add_le _ _).trans (add_le_add (by rw [mul_one]; exact (H x hx).2) h2)
      _ ≤ M * (1 + |y|) ^ 2 + ((1 + R) * (1 + |y|)) * ((1 + M) * (1 + |y|)) := by gcongr; nlinarith
      _ = _ := by ring

end

end SGF
