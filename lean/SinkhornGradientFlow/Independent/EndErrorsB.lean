module

public import SinkhornGradientFlow.Independent.EndErrors
public import SinkhornGradientFlow.Independent.Dilation
public import SinkhornGradientFlow.Empirical.SelfSystem

/-! # Integration in the rank variable: admissible laws, scaling, and large `τ`

Manuscript, Appendix B, lines 15258 to 15278. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.RankData SGF.StepText

/-- **l. 15258–15262, in rescaled units**: `‖𝖢(X) - Y‖₂ ≤ C K` for the admissible laws of the population and of the samples. The constant is absolute; `ρ`, `κ₀`, `H₁`,
`P₁`, `a₀`, `C₀` enter only the threshold -/
theorem admissible_error : ∃ C : ℝ, 0 < C ∧ ∀ (ρ κ₀ : ℝ) (H₁ P₁ : ℕ), 0 < ρ → 5 ≤ P₁ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ h : ℝ,
    (∀ q : PTwo ℝ, S.AdmissiblePop ρ κ₀ H₁ P₁ h q.meas → rankError unitCoeff S.P q S.P ≤ ENNReal.ofReal (C * S.K)) ∧
    ∀ q ν : PTwo ℝ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h q.meas → CloseCross S a₀ C₀ q ν → GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas →
      GaussianMomentLE (a₀ * S.τ ^ 2) C₀ ν.meas → rankError unitCoeff S.P q ν ≤ ENNReal.ofReal (C * S.K) := by
  obtain ⟨CT, CT0, te⟩ := target_error
  refine ⟨CT + 1, by linarith, fun ρ κ₀ H₁ P₁ hρ hP a₀ C₀ ha => ?_⟩
  obtain ⟨c, C', c0, C'0, sc⟩ := sample_cross (C₀ := C₀) ha
  have lim : Tendsto (fun u : ℝ => Real.exp (-u) + C' * (u * Real.exp (-c * u))) atTop (𝓝 0) := by
    have a := Real.tendsto_exp_neg_atTop_nhds_zero
    have b := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c c0).const_mul C'
    simp only [Real.rpow_one] at b
    simpa using a.add b
  filter_upwards [te ρ (P₁ + 1) hρ (by omega), te (ρ / 2) P₁ (half_pos hρ) hP, big_valid, tendsto_K.eventually_ge_atTop 1,
    tendsto_inv_tau.eventually_ge_atTop 1, tendsto_inv_tau.eventually (lim.eventually (gt_mem_nhds one_pos))]
    with S t1 t2 hS hK hu hl h
  have t0 := hS.tau_pos
  have K0 : 0 ≤ S.K := zero_le_one.trans hK
  have up : ENNReal.ofReal (CT * S.K) ≤ ENNReal.ofReal ((CT + 1) * S.K) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) K0)
  refine ⟨fun q adm => ?_, fun q ν adm close hq hν => ?_⟩
  · refine le_trans ?_ up
    rcases le_total h (1 / 2) with k | k
    · exact t1 q 1 (by norm_num) (Or.inl ((shortIntervals_low_iff (S := S)).1 (adm.1 k)))
    · exact t1 q 1 (by norm_num) (Or.inr ((shortIntervals_high_iff hS).1 (adm.2 k).1))
  have pop : rankError unitCoeff S.P q S.P ≤ ENNReal.ofReal (CT * S.K) := by
    rcases le_or_gt h (1 / 2) with k | k
    · exact t2 q (1 / 2) le_rfl (Or.inl ((shortIntervals_low_iff (S := S)).1 (adm.1 k)))
    · exact t2 q (1 / 2) le_rfl (Or.inr ((shortIntervals_high_iff hS).1 (adm.2 k).1))
  obtain ⟨-, -, -, diff⟩ := sc S hS q ν hq hν
  have d := diff close
  have small : Real.exp (-(1 / S.τ ^ 40)) + C' / S.τ * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ≤ 1 := by
    set u := S.τ⁻¹ with hu'
    have u0 : 0 < u := inv_pos.2 t0
    have e1 : 1 / S.τ ^ 40 = u ^ 40 := by rw [hu', inv_pow, one_div]
    have e2 : -c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2 = -c * u ^ 18 := by
      rw [hu', inv_pow]
      field_simp
    have e3 : C' / S.τ = C' * u := div_eq_mul_inv _ _
    rw [e1, e2, e3, mul_assoc]
    refine le_trans (add_le_add ?_ ?_) hl.le
    · exact Real.exp_le_exp.2 (neg_le_neg (le_self_pow₀ hu (by norm_num)))
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) u0.le) C'0.le
      exact mul_le_mul_of_nonpos_left (le_self_pow₀ hu (by norm_num)) (neg_nonpos.2 c0.le)
  have tri : rankError unitCoeff S.P q ν ≤ rankError unitCoeff S.P q S.P +
      eLpNorm (fun s => condMean unitCoeff q ν (q.meas.quantile s) - condMean unitCoeff q S.P (q.meas.quantile s)) 2 ranks := by
    have m : ∀ ρ : PTwo ℝ, AEStronglyMeasurable (fun s => condMean unitCoeff q ρ (q.meas.quantile s)) ranks := fun ρ =>
      ((measurable_condMean unitCoeff q ρ).comp_aemeasurable (measurePreserving_ranks q).measurable.aemeasurable).aestronglyMeasurable
    have mP : AEStronglyMeasurable S.P.meas.quantile ranks := (measurePreserving_ranks S.P).measurable.aemeasurable.aestronglyMeasurable
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le one_le_two)
    rw [rankError]
    congr 1
    funext s
    simp only [Pi.add_apply]
    ring
  refine tri.trans ((add_le_add pop (d.trans (ENNReal.ofReal_le_ofReal (small.trans hK)))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg CT0.le K0) K0, add_mul, one_mul]

/-- **l. 15258–15261**: the change of units, `‖B_{q,ν}(X_q) - X_p‖₂ = τ ‖𝖢(X) - Y‖₂` -/
theorem error_scale (ε : Coeff) {τ : ℝ} (hτ : 0 < τ) (hε : ε.1 = τ ^ 2) {p q ν P q' ν' : PTwo ℝ} (hν : HasGaussianMoment ν.meas)
    (hP : P.meas = p.meas.map fun x => x / τ) (hq : q'.meas = q.meas.map fun x => x / τ) (hν' : ν'.meas = ν.meas.map fun x => x / τ) :
    rankError ε p q ν = ENNReal.ofReal τ * rankError unitCoeff P q' ν' := by
  set l := τ⁻¹ with hl
  have l0 : l ≠ 0 := inv_ne_zero hτ.ne'
  have e : (fun x : ℝ => x / τ) = fun x => l • x := by
    funext x
    rw [smul_eq_mul, hl, div_eq_inv_mul]
  have hε' : unitCoeff.1 = l ^ 2 * ε.1 := by
    rw [hε, ← mul_pow, hl, inv_mul_cancel₀ hτ.ne', one_pow]
    rfl
  have scale : ∀ (r r' : PTwo ℝ), r'.meas = r.meas.map (fun x => x / τ) → ∀ u ∈ Ioo (0 : ℝ) 1,
      r'.meas.quantile u = r.meas.quantile u / τ := by
    intro r r' hr u hu
    rw [hr]
    exact Measure.quantile_map_of_monotone (g := fun x => x / τ) (fun x y h => by simp only; gcongr) (by fun_prop) hu.1 hu.2
  have same : (fun u => condMean ε q ν (q.meas.quantile u) - p.meas.quantile u) =ᵐ[ranks]
      τ • fun u => condMean unitCoeff q' ν' (q'.meas.quantile u) - P.meas.quantile u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [e] at hq hν'
    have c := SGF.Dil.condMean_scaled (ε := ε) (ε' := unitCoeff) (q := q) (q' := q') (ν := ν) (ν' := ν') l0 hε' hq hν' (q.meas.quantile u)
    rw [← e] at hq
    have x : l • q.meas.quantile u = q'.meas.quantile u := by
      rw [scale q q' hq u hu, smul_eq_mul, hl, div_eq_inv_mul]
    rw [x] at c
    rw [Pi.smul_apply, c, scale p P hP u hu, smul_eq_mul, smul_eq_mul, hl]
    field_simp
  rw [rankError, rankError, eLpNorm_congr_ae same, eLpNorm_const_smul, Real.eNorm_eq_ofReal hτ.le]

/-- **l. 15263–15269**: the only condition on the samples when `τ` is not small. The constant is common to all targets -/
theorem second_moment_event : ∃ C C₄ : ℝ, 0 < C ∧ 0 < C₄ ∧ ∀ p ∈ targetClass (V := ℝ) 2 (1 / 2) 2, ∫ x, x ∂p.meas = 0 →
    ∫ y, y ^ 2 ∂p.meas ≤ C ∧ ∫ y, y ^ 4 ∂p.meas ≤ C₄ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ζ : ℕ → Ω → ℝ), (∀ j, HasLaw (ζ j) p.meas Pr) → iIndepFun ζ Pr →
      ∀ (M : ℕ) [NeZero M], Pr.real {w | 2 * C < ∫ y, y ^ 2 ∂(empirical fun j : Fin M => ζ j w).meas} ≤ (∫ y, y ^ 4 ∂p.meas) / (M * C ^ 2) := by
  refine ⟨48, 25352, by norm_num, by norm_num, fun p hp hc => ?_⟩
  obtain ⟨U, h1, h2, h3, h4⟩ := hp
  have T : IsRankTarget U p := ⟨h1, h2, h3, h4, hc⟩
  obtain ⟨i4, b4⟩ := target_fourth T
  have b2 := target_second T
  refine ⟨b2, b4, fun Ω _ Pr _ ζ law ind M _ => ?_⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  set m2 := ∫ y, y ^ 2 ∂p.meas with hm2
  set m4 := ∫ y, y ^ 4 ∂p.meas with hm4
  have m40 : 0 ≤ m4 := integral_nonneg fun y => by positivity
  set X : ℕ → Ω → ℝ := fun j w => ζ j w ^ 2 with hX
  have am : ∀ j, AEMeasurable (ζ j) Pr := fun j => (law j).aemeasurable
  have int2 : ∀ j, ∫ w, X j w ∂Pr = m2 := fun j =>
    (law j).integral_comp (f := fun y : ℝ => y ^ 2) (by fun_prop)
  have int4 : ∀ j, ∫ w, X j w ^ 2 ∂Pr = m4 := fun j => by
    have e : (fun w => X j w ^ 2) = fun w => ζ j w ^ 4 := by
      funext w
      rw [hX]
      ring
    rw [e]
    exact (law j).integral_comp (f := fun y : ℝ => y ^ 4) (by fun_prop)
  have mem : ∀ j, MemLp (X j) 2 Pr := by
    intro j
    rw [memLp_two_iff_integrable_sq (by rw [hX]; exact ((am j).pow_const 2).aestronglyMeasurable)]
    have e : (fun w => X j w ^ 2) = (fun y : ℝ => y ^ 4) ∘ ζ j := by
      funext w
      rw [hX, Function.comp_apply]
      ring
    rw [e]
    refine Integrable.comp_aemeasurable ?_ (am j)
    rw [(law j).map_eq]
    exact i4
  have var : ∀ j, variance (X j) Pr ≤ m4 := fun j => by
    rw [variance_eq_sub (mem j)]
    have := int4 j
    simp only [Pi.pow_apply]
    rw [this]
    linarith [sq_nonneg (∫ w, X j w ∂Pr)]
  set Z : Fin M → Ω → ℝ := fun j => X j with hZ
  have memZ : ∀ j, MemLp (Z j) 2 Pr := fun j => mem j
  set T : Ω → ℝ := ∑ j, Z j with hT
  have memT : MemLp T 2 Pr := memLp_finsetSum' _ fun j _ => memZ j
  have varT : variance T Pr ≤ M * m4 := by
    rw [hT, IndepFun.variance_sum (fun j _ => memZ j)]
    · refine (Finset.sum_le_sum fun (j : Fin M) _ => var j).trans_eq ?_
      simp
    · intro i _ j _ hij
      have k := ind.indepFun (show (i : ℕ) ≠ j from fun e => hij (Fin.ext e))
      exact k.comp (φ := fun y : ℝ => y ^ 2) (ψ := fun y : ℝ => y ^ 2) (by fun_prop) (by fun_prop)
  have meanT : ∫ w, T w ∂Pr = M * m2 := by
    have e : T = fun w => ∑ j, Z j w := by
      funext w
      rw [hT, Finset.sum_apply]
    have i2 : ∀ j, ∫ w, Z j w ∂Pr = m2 := fun j => int2 j
    rw [e, integral_finsetSum _ fun j _ => (memZ j).integrable one_le_two]
    simp [i2]
  have cheb := meas_ge_le_variance_div_sq memT (show (0 : ℝ) < M * 48 by positivity)
  have sub : {w | 2 * (48 : ℝ) < ∫ y, y ^ 2 ∂(empirical fun j : Fin M => ζ j w).meas} ⊆
      {w | (M : ℝ) * 48 ≤ |T w - ∫ x, T x ∂Pr|} := by
    intro w hw
    have e : ∫ y, y ^ 2 ∂(empirical fun j : Fin M => ζ j w).meas = (M : ℝ)⁻¹ * T w := by
      rw [integral_empirical, hT, Finset.sum_apply]
    change 2 * (48 : ℝ) < _ at hw
    rw [e, inv_mul_eq_div, lt_div_iff₀ M0] at hw
    change (M : ℝ) * 48 ≤ |T w - ∫ x, T x ∂Pr|
    rw [meanT]
    have := mul_le_mul_of_nonneg_left b2 M0.le
    exact le_trans (by linarith) (le_abs_self _)
  have k := (measure_mono sub).trans cheb
  have nn : 0 ≤ variance T Pr / (M * 48) ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have r := ENNReal.toReal_le_of_le_ofReal nn k
  refine r.trans ((div_le_div_of_nonneg_right varT (sq_nonneg _)).trans_eq ?_)
  field_simp

/-- **l. 15270–15278**: Jensen's inequality, for every regularization, every law `q` and every `ν` -/
theorem error_large (ε : Coeff) (p q ν : PTwo ℝ) :
    rankError ε p q ν ≤ ENNReal.ofReal (√(∫ y, y ^ 2 ∂ν.meas) + √(∫ y, y ^ 2 ∂p.meas)) ∧
    ∀ C K₀ : ℝ, 0 < C → 2 ≤ K₀ → ∫ y, y ^ 2 ∂p.meas ≤ C → ∫ y, y ^ 2 ∂ν.meas ≤ 2 * C → (2 * K₀ ^ 2)⁻¹ < √ε.1 →
      rankError ε p q ν ≤ ENNReal.ofReal ((1 + √2) * √C) ∧ (1 + √2) * √C ≤ 2 * (1 + √2) * √C * K₀ ^ 2 * √ε.1 := by
  have conv : ∀ (F : ℝ → ℝ) (r : PTwo ℝ), AEStronglyMeasurable F ranks →
      ∫⁻ u, ‖F u‖ₑ ^ 2 ∂ranks ≤ ∫⁻ y, ‖y‖ₑ ^ 2 ∂r.meas → eLpNorm F 2 ranks ≤ ENNReal.ofReal (√(∫ y, y ^ 2 ∂r.meas)) := by
    intro F r m h
    have i : Integrable (fun y : ℝ => y ^ 2) r.meas := by simpa using integrable_sq_PTwo r 0
    have e : ∫⁻ y, ‖y‖ₑ ^ 2 ∂r.meas = ENNReal.ofReal (∫ y, y ^ 2 ∂r.meas) := by
      rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun y => sq_nonneg y)]
      refine lintegral_congr fun y => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have n0 : 0 ≤ ∫ y, y ^ 2 ∂r.meas := integral_nonneg fun y => sq_nonneg y
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [TauCeti.eLpNorm_two_sq_eq_lintegral m, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt n0, ← e]
    exact h
  have mC : AEStronglyMeasurable (fun u => condMean ε q ν (q.meas.quantile u)) ranks :=
    ((measurable_condMean ε q ν).comp_aemeasurable (measurePreserving_ranks q).measurable.aemeasurable).aestronglyMeasurable
  have mP : AEStronglyMeasurable p.meas.quantile ranks := (measurePreserving_ranks p).measurable.aemeasurable.aestronglyMeasurable
  have first : rankError ε p q ν ≤ ENNReal.ofReal (√(∫ y, y ^ 2 ∂ν.meas) + √(∫ y, y ^ 2 ∂p.meas)) := by
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    refine add_le_add (conv _ ν mC ?_) (conv _ p mP (le_of_eq ?_))
    · have e := (measurePreserving_ranks q).lintegral_comp (f := fun x => ‖condMean ε q ν x‖ₑ ^ 2)
        ((measurable_condMean ε q ν).eNorm.pow_const 2)
      rw [e]
      exact lintegral_enorm_condMean_sq_le ε q ν
    · exact (measurePreserving_ranks p).lintegral_comp (f := fun y => ‖y‖ₑ ^ 2) (by fun_prop)
  refine ⟨first, fun C K₀ hC hK hp hν hε => ?_⟩
  have s2 : 0 ≤ √2 := Real.sqrt_nonneg _
  have sC : 0 ≤ √C := Real.sqrt_nonneg _
  have sum : √(∫ y, y ^ 2 ∂ν.meas) + √(∫ y, y ^ 2 ∂p.meas) ≤ (1 + √2) * √C := by
    have a := Real.sqrt_le_sqrt hν
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at a
    have b := Real.sqrt_le_sqrt hp
    linarith
  refine ⟨first.trans (ENNReal.ofReal_le_ofReal sum), ?_⟩
  have K0 : 0 < K₀ := by linarith
  have k : 1 ≤ 2 * K₀ ^ 2 * √ε.1 := by
    have := (inv_lt_iff_one_lt_mul₀' (by positivity)).1 hε
    linarith
  have n : 0 ≤ (1 + √2) * √C := mul_nonneg (by linarith) sC
  have m := mul_le_mul_of_nonneg_left k n
  rw [mul_one] at m
  refine m.trans_eq ?_
  ring

end SGF.EndText
