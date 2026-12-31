module
public import SinkhornGradientFlow.Stationary.HeatWeight
public import SinkhornGradientFlow.GaussianTarget.CrossMean
public import SinkhornGradientFlow.Flow.Duhamel
public import SinkhornGradientFlow.Empirical.ConditionalCovariance

/-! # The weight `B` of a stationary law on the line

Lemma A.1 (`sc:pot`) of the manuscript (lines 10890–10945): `B = e^{y²/2 - W}` with
`W = U + log ∫ e^{-U} + log A`, where `W' = U' + E[X | Y = y]` and `W'' = U'' + Var(X | Y = y)`; the stationary law has a
Gaussian moment, so that the conditional second moment is at most `C (1 + y²)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- a tilt of a law with a Gaussian moment has second moment at most `C (1 + y²)` -/
theorem exists_second_moment_tilted {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 < b)
    (hμ : Integrable (fun x : ℝ => Real.exp (b * ‖x‖ ^ 2)) μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ∫ x, x ^ 2 ∂μ.tilted (fun x => ⟪y, x⟫) ≤ C * (1 + y ^ 2) := by
  have hexp (y : ℝ) : Integrable (fun x : ℝ => Real.exp ⟪y, x⟫) μ := integrable_exp_inner_of_gaussian hb hμ y
  have hi : Integrable (fun x : ℝ => x) μ := by
    have := integrable_norm_mul_exp_inner hb hμ 0
    simp only [inner_zero_left, Real.exp_zero, mul_one] at this
    exact (integrable_norm_iff (by fun_prop)).1 this
  set a := ∫ x, x ∂μ
  set G := ∫ x : ℝ, Real.exp (b * ‖x‖ ^ 2) ∂μ
  have hG : 0 ≤ G := integral_nonneg fun x => (Real.exp_pos _).le
  set c := b / 2 with hc
  have hc0 : 0 < c := half_pos hb
  refine ⟨(1 / (4 * c) + 1 + a ^ 2 + G) / c, by positivity, fun y => ?_⟩
  set M := ∫ x : ℝ, Real.exp ⟪y, x⟫ ∂μ with hM
  have hM0 : 0 < M := integral_exp_pos (hexp y)
  have h1 : Real.exp (y * a) ≤ M := by
    have h0 : Integrable (fun x : ℝ => y * (x - a)) μ := (hi.sub (integrable_const a)).const_mul y
    have h2 : Integrable (fun x : ℝ => Real.exp (y * a) * (1 + y * (x - a))) μ :=
      ((integrable_const 1).add h0).const_mul _
    have h3 : ∫ x : ℝ, Real.exp (y * a) * (1 + y * (x - a)) ∂μ = Real.exp (y * a) := by
      rw [integral_const_mul, integral_add (integrable_const 1) h0,
        integral_const_mul, integral_sub hi (integrable_const a)]
      simp [a]
    rw [← h3]
    refine integral_mono h2 (hexp y) fun x => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have h4 : Real.exp (x * y) = Real.exp (y * a) * Real.exp (y * (x - a)) := by rw [← Real.exp_add]; congr 1; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y * (x - a))]) (Real.exp_pos _).le
  set K := y ^ 2 / (4 * c) + |y| * |a| with hK
  have h5 (x : ℝ) : c * x ^ 2 * Real.exp ⟪y, x⟫ ≤ K * Real.exp ⟪y, x⟫ + Real.exp (y * a) * Real.exp (b * ‖x‖ ^ 2) := by
    have h6 : c * x ^ 2 ≤ K + Real.exp (c * x ^ 2 - K) := by linarith [Real.add_one_le_exp (c * x ^ 2 - K)]
    have h7 : Real.exp (c * x ^ 2 - K) * Real.exp ⟪y, x⟫ ≤ Real.exp (y * a) * Real.exp (b * ‖x‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      have h8 : x * y ≤ c * x ^ 2 + y ^ 2 / (4 * c) := by
        have e : c * x ^ 2 + y ^ 2 / (4 * c) - x * y = (2 * c * x - y) ^ 2 / (4 * c) := by field_simp; ring
        have : 0 ≤ (2 * c * x - y) ^ 2 / (4 * c) := by positivity
        linarith
      have h9 : -(y * a) ≤ |y| * |a| := by rw [← abs_mul]; exact neg_le_abs _
      have h10 : b * x ^ 2 = c * x ^ 2 + c * x ^ 2 := by rw [hc]; ring
      linarith
    calc c * x ^ 2 * Real.exp ⟪y, x⟫ ≤ (K + Real.exp (c * x ^ 2 - K)) * Real.exp ⟪y, x⟫ :=
          mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ = K * Real.exp ⟪y, x⟫ + Real.exp (c * x ^ 2 - K) * Real.exp ⟪y, x⟫ := by ring
      _ ≤ _ := by gcongr
  have hr : Integrable (fun x : ℝ => K * Real.exp ⟪y, x⟫ + Real.exp (y * a) * Real.exp (b * ‖x‖ ^ 2)) μ :=
    ((hexp y).const_mul K).add (hμ.const_mul _)
  have hl : Integrable (fun x : ℝ => c * x ^ 2 * Real.exp ⟪y, x⟫) μ :=
    hr.mono' (by fun_prop) (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact h5 x)
  have h11 := integral_mono hl hr h5
  rw [integral_add ((hexp y).const_mul K) (hμ.const_mul _), integral_const_mul, integral_const_mul] at h11
  have h12 : ∫ x, x ^ 2 ∂μ.tilted (fun x => ⟪y, x⟫) = (∫ x, c * x ^ 2 * Real.exp ⟪y, x⟫ ∂μ) / (c * M) := by
    rw [integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ← hM]
    field_simp
  rw [h12, div_le_iff₀ (mul_pos hc0 hM0)]
  have h13 : (1 / (4 * c) + 1 + a ^ 2 + G) / c * (1 + y ^ 2) * (c * M) = (1 / (4 * c) + 1 + a ^ 2 + G) * (1 + y ^ 2) * M := by
    field_simp
  rw [h13]
  have h14 : K + G ≤ (1 / (4 * c) + 1 + a ^ 2 + G) * (1 + y ^ 2) := by
    have h15 : |y| * |a| ≤ y ^ 2 + a ^ 2 := by
      rw [← sq_abs y, ← sq_abs a]; nlinarith [sq_nonneg (|y| - |a|), sq_nonneg (|y|), sq_nonneg (|a|)]
    have h16 : y ^ 2 / (4 * c) = 1 / (4 * c) * y ^ 2 := by ring
    have h17 : 0 ≤ 1 / (4 * c) := by positivity
    have h18 : 0 ≤ (a ^ 2 + G) * y ^ 2 := by positivity
    rw [hK, h16]
    nlinarith [sq_nonneg y]
  calc _ ≤ K * M + Real.exp (y * a) * G := h11
    _ ≤ K * M + M * G := by gcongr
    _ = (K + G) * M := by ring
    _ ≤ _ := by gcongr

section line
variable {U : ℝ → ℝ} {s p : PTwo ℝ} {f g : ℝ → ℝ}

/-- `W = U + log ∫ e^{-U} + log A` -/
def lineW (U : ℝ → ℝ) (s : PTwo ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  U y + Real.log (∫ x, Real.exp (-U x)) + rightPot unitCoeff s f y

theorem HasPotential.integrable_exp_neg_line (hp : HasPotential p U) : Integrable fun x => Real.exp (-U x) := by
  by_contra hn
  refine IsProbabilityMeasure.ne_zero p.meas ?_
  rw [show p.meas = _ from hp]
  exact tilted_of_not_integrable hn

theorem HasPotential.volume_absolutelyContinuous_line (hp : HasPotential p U) : (volume : Measure ℝ) ≪ p.meas := by
  rw [show p.meas = _ from hp]
  exact absolutelyContinuous_tilted hp.integrable_exp_neg_line

theorem crossB_eq_heatWeight (h : IsDualPair unitCoeff s p f g) (hp : HasPotential p U) : crossB U s f = heatWeight (lineW U s f) := by
  funext y
  have h1 := integral_exp_pos hp.integrable_exp_neg_line
  have : NeZero s.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  have h2 := integral_exp_pos (h.integrable_right hp.volume_absolutelyContinuous_line y)
  have h3 : ∫ x, Real.exp (x * y - f x) ∂s.meas = ∫ x, Real.exp ((⟪y, x⟫ - f x) / unitCoeff.1) ∂s.meas := by
    simp [unitCoeff]
  have h4 : unitCoeff.1 = 1 := rfl
  rw [crossB, h3, heatWeight, lineW, rightPot]
  rw [show y ^ 2 / 2 - (U y + Real.log (∫ x, Real.exp (-U x)) + unitCoeff.1 *
      Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / unitCoeff.1) ∂s.meas)) = y ^ 2 / 2 + -U y - Real.log (∫ x, Real.exp (-U x)) -
      Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / unitCoeff.1) ∂s.meas) by rw [h4]; ring,
    Real.exp_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log h2, Real.exp_add]
  ring

theorem iteratedFDeriv_two_line {U : ℝ → ℝ} (x v : ℝ) : iteratedFDeriv ℝ 2 U x ![v, v] = v ^ 2 * deriv (deriv U) x := by
  have h1 : (![v, v] : Fin 2 → ℝ) = fun i => v • (1 : ℝ) := by funext i; fin_cases i <;> simp
  rw [h1, ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  simp

theorem hasDerivAt_rightPot_line (h : IsDualPair unitCoeff s p f g) (hp : HasPotential p U) (y : ℝ) :
    HasDerivAt (rightPot unitCoeff s f) (condMean unitCoeff p s y) y := by
  have := (h.hasFDerivAt_rightPot hp.volume_absolutelyContinuous_line y).hasDerivAt
  simpa using this

/-- the second derivative of `log A` is the conditional variance -/
theorem deriv_condMean_line (h : IsDualPair unitCoeff s p f g) (hp : HasPotential p U) (y : ℝ) :
    deriv (condMean unitCoeff p s) y = Var[fun x => x; rowLaw unitCoeff s f y] := by
  have h1 := h.fderiv_condMean_right hp.volume_absolutelyContinuous_line y 1 1
  have h4 : unitCoeff.1 = 1 := rfl
  rw [h4, one_mul, fderiv_apply_one_eq_deriv] at h1
  simp only [RCLike.inner_apply, conj_trivial, one_mul, mul_one] at h1
  rw [h1, covariance_self (by fun_prop)]

theorem deriv_lineW (h : IsDualPair unitCoeff s p f g) (hU : ContDiff ℝ 2 U) (hp : HasPotential p U) :
    deriv (lineW U s f) = fun y => deriv U y + condMean unitCoeff p s y := funext fun y =>
  (((hU.differentiable (by norm_num) y).hasDerivAt.add_const _).fun_add (hasDerivAt_rightPot_line h hp y)).deriv

/-- **the weight of a stationary law satisfies the hypotheses**, with constants that do not depend on the
normalization of the potentials -/
theorem IsLineStationary.exists_isHeatWeight (hs : IsLineStationary U s p) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ f g : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsHeatWeight (lineW U s f) m C := by
  obtain ⟨hU, ⟨m, L, hm, hge, hle⟩, hp, hst, -⟩ := hs
  have hslc : IsStronglyLogConcave m p := ⟨U, hU, hge, hp⟩
  have hvol := hp.volume_absolutelyContinuous_line
  obtain ⟨f₀, g₀, h₀⟩ := exists_isDualPair unitCoeff s p
  have hsG := hst.hasGaussianMoment hm hslc
  have hrow (y : ℝ) : IsProbabilityMeasure (rowLaw unitCoeff s f₀ y) := h₀.isProbabilityMeasure_right hvol y
  obtain ⟨b, hb, hG⟩ := h₀.swap.exists_gaussian_rowLaw (Or.inl hsG) 0
  obtain ⟨D, hD0, hD⟩ := exists_second_moment_tilted hb hG
  have hlaw (y : ℝ) : rowLaw unitCoeff s f₀ y = (rowLaw unitCoeff s f₀ 0).tilted fun x => ⟪y, x⟫ := by
    rw [rowLaw_eq_tilted (h₀.integrable_right hvol 0) y]
    congr 1; funext x; simp [unitCoeff]
  have hsecond (y : ℝ) : ∫ x, x ^ 2 ∂rowLaw unitCoeff s f₀ y ≤ D * (1 + y ^ 2) := by rw [hlaw]; exact hD y
  have hmem (y : ℝ) : MemLp (fun x : ℝ => x) 2 (rowLaw unitCoeff s f₀ y) := h₀.memLp_right hvol y
  have hvar (y : ℝ) : 0 ≤ deriv (condMean unitCoeff p s) y ∧ deriv (condMean unitCoeff p s) y ≤ D * (1 + y ^ 2) := by
    rw [deriv_condMean_line h₀ hp y]
    refine ⟨variance_nonneg _ _, (variance_le_expectation_sq (by fun_prop)).trans ?_⟩
    simpa using hsecond y
  have hmean (y : ℝ) : |condMean unitCoeff p s y| ≤ √D * (1 + |y|) := by
    have h1 := variance_eq_sub (hmem y)
    have h2 := variance_nonneg (fun x : ℝ => x) (rowLaw unitCoeff s f₀ y)
    have h3 : condMean unitCoeff p s y = ∫ x, x ∂rowLaw unitCoeff s f₀ y := h₀.swap.condMean_eq y
    have h4 := hsecond y
    simp only [Pi.pow_apply] at h1
    rw [← h3] at h1
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hD0]
    have h5 : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    have h6 : D * (1 + y ^ 2) ≤ D * (1 + |y|) ^ 2 := by gcongr
    linarith
  -- `m ≤ U'' ≤ L`
  have hU2 (y : ℝ) : m ≤ deriv (deriv U) y ∧ deriv (deriv U) y ≤ L := by
    have h1 := hge y 1
    have h2 := hle y 1
    rw [iteratedFDeriv_two_line] at h1 h2
    simp only [norm_one, one_pow, mul_one, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  have hL : 0 ≤ L := hm.le.trans ((hU2 0).1.trans (hU2 0).2)
  have hU1 : ContDiff ℝ 1 (deriv U) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) U from hU)).2.2
  have hUg (y : ℝ) : |deriv U y| ≤ |deriv U 0| + L * |y| := by
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv U) (s := univ) (C := L) (x := 0) (y := y)
      (fun z _ => hU1.differentiable (by norm_num) z) (fun z _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hm.le.trans (hU2 z).1)]; exact (hU2 z).2) convex_univ trivial trivial
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := abs_add_le (deriv U y - deriv U 0) (deriv U 0)
    rw [sub_add_cancel] at h2
    linarith
  refine ⟨min m 1, |deriv U 0| + L + √D + D, lt_min hm one_pos, by positivity, fun f g h => ?_⟩
  have hd := deriv_lineW h hU hp
  have hB1 := h.contDiff_condMean_right hvol
  have hd2 (y : ℝ) : deriv (deriv (lineW U s f)) y = deriv (deriv U) y + deriv (condMean unitCoeff p s) y := by
    rw [hd]
    exact ((hU1.differentiable (by norm_num) y).hasDerivAt.fun_add (hB1.differentiable (by norm_num) y).hasDerivAt).deriv
  refine ⟨⟨?_, lt_min hm one_pos, fun y => ?_, fun y => ?_⟩, min_le_right _ _, fun y => ?_⟩
  · exact (hU.add contDiff_const).add ((h.contDiff_rightPot hvol).of_le (by exact le_top))
  · rw [hd2]
    linarith [min_le_left m 1, (hU2 y).1, (hvar y).1]
  · rw [hd]
    have h1 := abs_add_le (deriv U y) (condMean unitCoeff p s y)
    have h2 := hUg y
    have h3 := hmean y
    nlinarith [abs_nonneg y, mul_nonneg (abs_nonneg (deriv U 0)) (abs_nonneg y), mul_nonneg hD0 (abs_nonneg y),
      Real.sqrt_nonneg D]
  · rw [hd2]
    have h1 := (hU2 y).2
    have h2 := (hvar y).2
    nlinarith [sq_nonneg y, mul_nonneg hL (sq_nonneg y), mul_nonneg (add_nonneg (abs_nonneg (deriv U 0)) (Real.sqrt_nonneg D))
      (sq_nonneg y), abs_nonneg (deriv U 0), Real.sqrt_nonneg D]

/-- `u_τ`, `b_τ` and `𝒱_τ` of the definitions are those of the weight -/
theorem heatU_eq (h : IsDualPair unitCoeff s p f g) (hp : HasPotential p U) {m C : ℝ}
    (hW : IsHeatWeight (lineW U s f) m C) {τ : ℝ} (hτ : 0 ≤ τ) :
    heatU U s f τ = gaussAvg (heatWeight (lineW U s f)) τ ∧ heatB U s f τ = weightB (lineW U s f) τ ∧
      heatV U s f τ = weightV (lineW U s f) τ := by
  have h1 : heatU U s f τ = gaussAvg (heatWeight (lineW U s f)) τ := by
    funext x
    rcases hτ.eq_or_lt with h0 | h0
    · rw [← h0, gaussAvg_zero, heatU, ite_eq_left rfl, crossB_eq_heatWeight h hp]
    · rw [heatU, ite_eq_right h0.ne', crossB_eq_heatWeight h hp, gaussAvg_eq_integral _ hW.continuous_weight h0]
  have h2 : heatB U s f τ = weightB (lineW U s f) τ := by rw [heatB, weightB, h1]
  exact ⟨h1, h2, by rw [heatV, weightV, h2]⟩

end line
end SGF
