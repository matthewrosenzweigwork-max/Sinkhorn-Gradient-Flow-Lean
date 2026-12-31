module
public import SinkhornGradientFlow.Independent.BridgeFreeTail
public import SinkhornGradientFlow.Independent.CountDifference
public import SinkhornGradientFlow.Independent.CountIntegral
public import SinkhornGradientFlow.Independent.DerivLog

/-! # The tails of the tilted ensemble and the bound of the derivative of the logarithm

N247, `tilted_tail` (manuscript l. 11539–11596) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Real Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ} {X Y : Fin l → ℝ} {L C : ℝ} {D : ℝ → ℝ → ℝ} {n : ℕ} {θ : ℝ}

theorem sum_four_le (h : l ≤ n) : ∑ j ∈ Finset.range l, (4 : ℝ) ^ j ≤ exp (2 * n) := by
  have sum : ∑ j ∈ Finset.range l, (4 : ℝ) ^ j ≤ 4 ^ n := by
    have g := geom_sum_mul (4 : ℝ) l
    have s0 : 0 ≤ ∑ j ∈ Finset.range l, (4 : ℝ) ^ j := Finset.sum_nonneg fun _ _ => by positivity
    have p : (4 : ℝ) ^ l ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) h
    linarith
  have e : (4 : ℝ) ≤ exp 2 := by
    have h := add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith
  refine sum.trans ?_
  rw [mul_comm, exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) e n

/-- `(M_τ - L - 1)_+` -/
@[expose] def excess (X Y : Fin l → ℝ) (L : ℝ) (τ : I) (w : Fin l → C(I, ℝ)) : ℝ := max ((⨆ i, |pathAt X Y w τ i|) - L - 1) 0

theorem measurable_top (X Y : Fin l → ℝ) (τ : I) :
    Measurable fun w : Fin l → C(I, ℝ) => ⨆ i, |pathAt X Y w τ i| :=
  .iSup fun i => (continuous_pathAt_paths X Y τ i).abs.measurable

theorem measurable_excess (X Y : Fin l → ℝ) (L : ℝ) (τ : I) : Measurable (excess X Y L τ) :=
  (((measurable_top X Y τ).sub_const L).sub_const 1).max measurable_const

theorem top_nonneg (w : Fin l → C(I, ℝ)) (τ : I) : 0 ≤ ⨆ i, |pathAt X Y w τ i| :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem abs_le_top (w : Fin l → C(I, ℝ)) (τ : I) (i : Fin l) : |pathAt X Y w τ i| ≤ ⨆ i, |pathAt X Y w τ i| :=
  le_ciSup (f := fun i => |pathAt X Y w τ i|) (Finite.bddAbove_range _) i

/-- the tail of the largest point under the free law -/
theorem tail_excess (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X) (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L)
    (bY : ∀ i, |Y i| ≤ L) (τ : I) {t : ℝ} (ht : 0 < t) :
    orderedLaw X Y {w | t < excess X Y L τ w} ≤ ENNReal.ofReal (2 * exp (2 * n - t ^ 2 / 4)) := by
  have sub : {w | t < excess X Y L τ w} ⊆ {w | ∃ i, L + 1 + t < |pathAt X Y w τ i|} := by
    intro w (hw : t < excess X Y L τ w)
    by_contra c
    have a : ∀ i, |pathAt X Y w τ i| ≤ L + 1 + t := fun i => not_lt.1 fun h => c ⟨i, h⟩
    have b := Real.iSup_le a (by linarith)
    exact not_lt.2 (max_le (by linarith) ht.le : excess X Y L τ w ≤ t) hw
  by_cases hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1
  · refine (measure_mono sub).trans ((free_tail_le l X Y L hL hX hY bX bY τ hτ t ht.le).trans
      ((sum_limitLaw_le l t ht.le).trans (ENNReal.ofReal_le_ofReal ?_)))
    have s2 : √2 ≤ 2 := by
      rw [sqrt_le_left zero_le_two]
      norm_num
    have e : exp (2 * n - t ^ 2 / 4) = exp (-t ^ 2 / 4) * exp (2 * n) := by
      rw [← exp_add]
      congr 1
      ring
    rw [e, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right s2 (exp_pos _).le) (sum_four_le hln)
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  · have end' : τ = 0 ∨ τ = 1 := by
      rcases eq_or_lt_of_le τ.2.1 with h | h
      · exact Or.inl (Subtype.ext h.symm)
      · rcases eq_or_lt_of_le τ.2.2 with h' | h'
        · exact Or.inr (Subtype.ext h')
        · exact (hτ ⟨h, h'⟩).elim
    have ae0 : ∀ᵐ w ∂freeLaw l, ∀ i, |pathAt X Y w τ i| ≤ L := by
      rcases end' with rfl | rfl
      · exact (ae_pathAt_zero X Y).mono fun w hw i => (hw i).symm ▸ bY i
      · exact (ae_pathAt_one X Y).mono fun w hw i => (hw i).symm ▸ bX i
    have z : freeLaw l {w | ∃ i, L + 1 + t < |pathAt X Y w τ i|} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (ae0.mono fun w hw ⟨i, hi⟩ => ?_)
      have := hw i
      linarith
    have z' : orderedLaw X Y {w | ∃ i, L + 1 + t < |pathAt X Y w τ i|} = 0 :=
      cond_absolutelyContinuous z
    rw [measure_mono_null sub z']
    exact zero_le

/-- `E_0 exp((M_τ - L - 1)_+^2 / 8) ≤ 3 e^{2n}` -/
theorem lintegral_exp_excess (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X) (hY : StrictMono Y)
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (τ : I) :
    ∫⁻ w, ENNReal.ofReal (exp (excess X Y L τ w ^ 2 / 8)) ∂orderedLaw X Y ≤ ENNReal.ofReal (3 * exp (2 * n)) := by
  obtain ⟨-, pos, -⟩ := karlin_mcgregor isBridgePotential_zero hX hY
  have : IsProbabilityMeasure (orderedLaw X Y) := cond_isProbabilityMeasure pos.ne'
  set Z := excess X Y L τ with hZ
  have Z0 (w) : 0 ≤ Z w := le_max_right _ _
  have mZ : Measurable Z := measurable_excess X Y L τ
  set g : ℝ → ℝ := fun t => t / 4 * exp (t ^ 2 / 8) with hg
  have cg : Continuous g := by rw [hg]; fun_prop
  have prim (x : ℝ) : ∫ t in (0 : ℝ)..x, g t = exp (x ^ 2 / 8) - 1 := by
    have d (t : ℝ) : HasDerivAt (fun t => exp (t ^ 2 / 8)) (g t) t := by
      have h := ((hasDerivAt_pow 2 t).div_const 8).exp
      refine h.congr_deriv ?_
      rw [hg]
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (cg.intervalIntegrable _ _)]
    simp
  have layer := lintegral_comp_eq_lintegral_meas_lt_mul (orderedLaw X Y) (f := Z) (g := g) (.of_forall Z0)
    mZ.aemeasurable (fun t _ => cg.intervalIntegrable _ _) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have : (0 : ℝ) < t := ht
      rw [hg]
      positivity)
  set G : ℝ → ℝ := fun t => -(2 * exp (2 * n) * exp (-(t ^ 2 / 8))) with hG
  set G' : ℝ → ℝ := fun t => exp (2 * n) * t / 2 * exp (-(t ^ 2 / 8)) with hG'
  have dG (t : ℝ) : HasDerivAt G (G' t) t := by
    have h := (((hasDerivAt_pow 2 t).div_const 8).neg.exp.const_mul (2 * exp (2 * n))).neg
    refine h.congr_deriv ?_
    simp only [hG', Pi.neg_apply]
    push_cast
    ring
  have G'0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ G' t := fun t ht => by
    have : (0 : ℝ) < t := ht
    rw [hG']
    positivity
  have lim : Tendsto G atTop (𝓝 0) := by
    have a : Tendsto (fun t : ℝ => t ^ 2 / 8) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
    have b := (tendsto_exp_neg_atTop_nhds_zero.comp a).const_mul (2 * exp (2 * n))
    rw [mul_zero] at b
    have c := b.neg
    rwa [neg_zero] at c
  have cG : ContinuousWithinAt G (Ici 0) 0 := (dG 0).continuousAt.continuousWithinAt
  have iG : IntegrableOn G' (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg cG (fun t _ => dG t) G'0 lim
  have vG : ∫ t in Ioi (0 : ℝ), G' t = 2 * exp (2 * n) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg cG (fun t _ => dG t) G'0 lim, hG]
    simp
  have bound : ∫⁻ w, ENNReal.ofReal (exp (Z w ^ 2 / 8) - 1) ∂orderedLaw X Y ≤ ENNReal.ofReal (2 * exp (2 * n)) := by
    simp only [← prim]
    rw [layer, ← vG, ofReal_integral_eq_lintegral_ofReal iG ((ae_restrict_mem measurableSet_Ioi).mono G'0)]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
    refine (mul_le_mul_left (tail_excess hln hL hX hY bX bY τ ht) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : exp (2 * n - t ^ 2 / 4) * exp (t ^ 2 / 8) = exp (2 * n) * exp (-(t ^ 2 / 8)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    simp only [hg, hG']
    linear_combination (t / 2) * e
  have split (w) : ENNReal.ofReal (exp (Z w ^ 2 / 8)) = 1 + ENNReal.ofReal (exp (Z w ^ 2 / 8) - 1) := by
    have : 1 ≤ exp (Z w ^ 2 / 8) := one_le_exp (by positivity)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 this)]
    congr 1
    ring
  simp only [split]
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
  refine (add_le_add le_rfl bound).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 1 ≤ exp (2 * (n : ℝ)) := one_le_exp (by positivity)
  linarith

/-- **l. 11542-11546**: the second moment -/
theorem second_moment (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X) (hY : StrictMono Y)
    (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) (τ : I) :
    Integrable (fun w => (⨆ i, |pathAt X Y w τ i|) ^ 2) (orderedLaw X Y) ∧
      ∫ w, (⨆ i, |pathAt X Y w τ i|) ^ 2 ∂orderedLaw X Y ≤ 36 * (1 + L ^ 2 + n) := by
  obtain ⟨-, pos, -⟩ := karlin_mcgregor isBridgePotential_zero hX hY
  have : IsProbabilityMeasure (orderedLaw X Y) := cond_isProbabilityMeasure pos.ne'
  set Z := excess X Y L τ with hZ
  have Z0 (w) : 0 ≤ Z w := le_max_right _ _
  have mZ : Measurable Z := measurable_excess X Y L τ
  have h := lintegral_exp_excess hln hL hX hY bX bY τ
  have me : Measurable fun w => exp (Z w ^ 2 / 8) := by fun_prop
  have iE : Integrable (fun w => exp (Z w ^ 2 / 8)) (orderedLaw X Y) := by
    refine (lintegral_ofReal_ne_top_iff_integrable me.aestronglyMeasurable (.of_forall fun _ => (exp_pos _).le)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have vE : ∫ w, exp (Z w ^ 2 / 8) ∂orderedLaw X Y ≤ 3 * exp (2 * n) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal iE (.of_forall fun _ => (exp_pos _).le)]
    exact h
  have iZ : Integrable (fun w => Z w ^ 2) (orderedLaw X Y) := by
    refine (iE.const_mul 8).mono' (mZ.pow_const 2).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := add_one_le_exp (Z w ^ 2 / 8)
    linarith
  -- Jensen
  set c : ℝ := log 3 + 2 * n with hc
  have ec : exp c = 3 * exp (2 * n) := by rw [hc, exp_add, exp_log three_pos]
  have vZ : ∫ w, Z w ^ 2 ∂orderedLaw X Y ≤ 8 * c := by
    have pt (w) : Z w ^ 2 / 8 ≤ c - 1 + exp (Z w ^ 2 / 8) * (exp c)⁻¹ := by
      have a := add_one_le_exp (Z w ^ 2 / 8 - c)
      rw [exp_sub, div_eq_mul_inv (exp _)] at a
      linarith
    have m := integral_mono (μ := orderedLaw X Y) (iZ.div_const 8)
      ((integrable_const (c - 1)).add (iE.mul_const (exp c)⁻¹)) pt
    rw [integral_div, integral_add' (integrable_const _) (iE.mul_const _), integral_mul_const, integral_const,
      probReal_univ, one_smul] at m
    have q : (∫ w, exp (Z w ^ 2 / 8) ∂orderedLaw X Y) * (exp c)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (exp_pos _), ec]
      exact vE
    linarith
  have c2 : c ≤ 2 + 2 * n := by
    have : log 3 ≤ 2 := by
      have h := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    rw [hc]
    linarith
  have pt (w) : (⨆ i, |pathAt X Y w τ i|) ^ 2 ≤ 2 * (L + 1) ^ 2 + 2 * Z w ^ 2 := by
    have a : (⨆ i, |pathAt X Y w τ i|) ≤ (L + 1) + Z w := by
      have := le_max_left ((⨆ i, |pathAt X Y w τ i|) - L - 1) 0
      rw [hZ, excess]
      linarith
    have b := pow_le_pow_left₀ (top_nonneg w τ) a 2
    nlinarith [sq_nonneg (L + 1 - Z w)]
  have ib : Integrable (fun w => 2 * (L + 1) ^ 2 + 2 * Z w ^ 2) (orderedLaw X Y) :=
    (integrable_const _).add (iZ.const_mul 2)
  have iM : Integrable (fun w => (⨆ i, |pathAt X Y w τ i|) ^ 2) (orderedLaw X Y) := by
    refine ib.mono' ((measurable_top X Y τ).pow_const 2).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pt w
  refine ⟨iM, (integral_mono iM ib pt).trans ?_⟩
  rw [integral_add (integrable_const _) (iZ.const_mul 2), integral_const, probReal_univ, one_smul, integral_const_mul]
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [sq_nonneg (L - 1)]

/-- `∫_0^1 min(A, 1/τ) dτ ≤ 1 + log A` -/
theorem integral_min_inv {A : ℝ} (hA : 1 ≤ A) :
    Integrable (fun τ : I => min A (τ : ℝ)⁻¹) ∧ ∫ τ : I, min A (τ : ℝ)⁻¹ ≤ 1 + log A := by
  have A0 : 0 < A := zero_lt_one.trans_le hA
  have m : Measurable fun τ : ℝ => min A τ⁻¹ := measurable_const.min measurable_inv
  have b (τ : ℝ) (h : 0 ≤ τ) : ‖min A τ⁻¹‖ ≤ A := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min A0.le (inv_nonneg.2 h))]
    exact min_le_left _ _
  have ii (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable (fun τ : ℝ => min A τ⁻¹) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable A
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ h => b τ (hu.trans h.1.le))
  refine ⟨Integrable.of_bound (m.comp measurable_subtypeVal).aestronglyMeasurable A
    (.of_forall fun τ => b τ τ.2.1), ?_⟩
  have e : ∫ τ : I, min A (τ : ℝ)⁻¹ = ∫ τ in (0 : ℝ)..1, min A τ⁻¹ := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact integral_subtype_comap (μ := volume) measurableSet_Icc fun τ : ℝ => min A τ⁻¹
  have a0 : (0 : ℝ) ≤ A⁻¹ := (inv_pos.2 A0).le
  have a1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  rw [e, ← intervalIntegral.integral_add_adjacent_intervals (ii 0 A⁻¹ le_rfl a0) (ii A⁻¹ 1 a0 a1)]
  refine add_le_add ?_ ?_
  · refine (intervalIntegral.integral_mono_on a0 (ii 0 A⁻¹ le_rfl a0) intervalIntegrable_const
      fun τ _ => min_le_left _ _).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel₀ A0.ne']
  · have z : (0 : ℝ) ∉ uIcc A⁻¹ 1 := by
      rw [uIcc_of_le a1]
      exact fun h => (inv_pos.2 A0).not_ge h.1
    refine (intervalIntegral.integral_mono_on a1 (ii A⁻¹ 1 a0 a1)
      (intervalIntegral.intervalIntegrable_inv (fun τ h c => z (c ▸ h)) continuousOn_id)
      fun τ _ => min_le_right _ _).trans_eq ?_
    rw [integral_inv z, one_div, inv_inv]

/-- **l. 11548-11555**: `E_0 H ≥ -C n (1 + log A)` -/
theorem integral_pathH_ge (C0 : 0 < C) (hD : IsBridgePotential C D) (hln : l ≤ n) (hL : 2 ≤ L) (hX : StrictMono X)
    (hY : StrictMono Y) (bX : ∀ i, |X i| ≤ L) (bY : ∀ i, |Y i| ≤ L) :
    -(C * n * (1 + log (1 + 36 * (1 + L ^ 2 + n)))) ≤ ∫ w, pathH D X Y w ∂orderedLaw X Y := by
  have := isProbabilityMeasure_orderedLaw hD hX hY
  set A : ℝ := 1 + 36 * (1 + L ^ 2 + n) with hA
  have A1 : 1 ≤ A := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    have : (0 : ℝ) ≤ 36 * (1 + L ^ 2 + n) := by positivity
    linarith
  have i : Integrable (Function.uncurry fun (τ : I) (w : Fin l → C(I, ℝ)) => ∑ i, D τ (pathAt X Y w τ i))
      (volume.prod (orderedLaw X Y)) :=
    integrable_finsetSum _ fun i _ => integrable_orderedLaw_prod hD hX hY i
  have e : ∫ w, pathH D X Y w ∂orderedLaw X Y = ∫ τ : I, ∫ w, ∑ i, D τ (pathAt X Y w τ i) ∂orderedLaw X Y :=
    (integral_integral_swap i).symm
  obtain ⟨im, vm⟩ := integral_min_inv A1
  have pt : ∀ᵐ τ : I, -(C * l) * min A (τ : ℝ)⁻¹ ≤ ∫ w, ∑ i, D τ (pathAt X Y w τ i) ∂orderedLaw X Y := by
    filter_upwards [volume.ae_ne (0 : I)] with τ hτ
    have τ0 : (0 : ℝ) < τ := lt_of_le_of_ne τ.2.1 fun h => hτ (Subtype.ext h.symm)
    have j : Integrable (fun w => ∑ i, D τ (pathAt X Y w τ i)) (orderedLaw X Y) :=
      integrable_finsetSum _ fun i _ => integrable_orderedLaw_eval hD hX hY i τ
    obtain ⟨iM, vM⟩ := second_moment hln hL hX hY bX bY τ
    have low1 : -(C * l) * (τ : ℝ)⁻¹ ≤ ∫ w, ∑ i, D τ (pathAt X Y w τ i) ∂orderedLaw X Y := by
      have h (w : Fin l → C(I, ℝ)) : -(C * l) * (τ : ℝ)⁻¹ ≤ ∑ i, D τ (pathAt X Y w τ i) := by
        have s := Finset.card_nsmul_le_sum Finset.univ (fun i => D τ (pathAt X Y w τ i)) (-(C / τ))
          fun i _ => hD.ge_inv τ ⟨τ0, τ.2.2⟩ _
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
        refine le_trans (le_of_eq ?_) s
        ring
      have m := integral_mono (integrable_const _) j h
      rwa [integral_const, probReal_univ, one_smul] at m
    have low2 : -(C * l) * A ≤ ∫ w, ∑ i, D τ (pathAt X Y w τ i) ∂orderedLaw X Y := by
      have h (w : Fin l → C(I, ℝ)) : -(C * l) * (1 + (⨆ i, |pathAt X Y w τ i|) ^ 2) ≤
          ∑ i, D τ (pathAt X Y w τ i) := by
        have s := Finset.card_nsmul_le_sum Finset.univ (fun i => D τ (pathAt X Y w τ i))
          (-(C * (1 + (⨆ i, |pathAt X Y w τ i|) ^ 2))) fun i _ => by
            refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) C0.le))
              (hD.ge_sq τ τ.2 _)
            rw [← sq_abs (pathAt X Y w τ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_top w τ i) 2
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
        refine le_trans (le_of_eq ?_) s
        ring
      have i2 : Integrable (fun w => -(C * l) * (1 + (⨆ i, |pathAt X Y w τ i|) ^ 2)) (orderedLaw X Y) :=
        ((integrable_const 1).add iM).const_mul _
      have m := integral_mono i2 j h
      rw [integral_const_mul, integral_add (integrable_const _) iM, integral_const, probReal_univ, one_smul] at m
      refine le_trans ?_ m
      have cl : 0 ≤ C * l := mul_nonneg C0.le l.cast_nonneg
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add le_rfl vM) cl)
    rcases min_cases A (τ : ℝ)⁻¹ with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [h]
    · rwa [h]
  have m := integral_mono_ae (im.const_mul _) i.integral_prod_left pt
  rw [integral_const_mul] at m
  rw [e]
  refine le_trans ?_ m
  have lg : 0 ≤ 1 + log A := by
    have := log_nonneg A1
    linarith
  have cl : C * l ≤ C * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hln) C0.le
  rw [neg_mul]
  refine neg_le_neg (mul_le_mul cl vm (integral_nonneg fun τ => le_min (zero_le_one.trans A1) (inv_nonneg.2 τ.2.1))
    (mul_nonneg C0.le n.cast_nonneg))

/-- `1 + log A` is at most a multiple of `log(2 + n + L)` -/
theorem log_A_le (n : ℕ) (hL : 2 ≤ L) : 1 ≤ log (2 + n + L) ∧
    1 + log (1 + 36 * (1 + L ^ 2 + n)) ≤ 7 * log (2 + n + L) := by
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  set s : ℝ := 2 + n + L with hs
  have s4 : 4 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  have e1 := exp_one_lt_d9
  have e1' := exp_one_gt_d9
  have ls : 1 ≤ log s := by
    rw [le_log_iff_exp_le s0]
    linarith
  refine ⟨ls, ?_⟩
  have B : 1 ≤ 1 + L ^ 2 + (n : ℝ) := by nlinarith
  have A37 : 1 + 36 * (1 + L ^ 2 + n) ≤ 37 * s ^ 2 := by
    have : 1 + L ^ 2 + (n : ℝ) ≤ s ^ 2 := by
      rw [hs]
      nlinarith [mul_nonneg n0 (show (0 : ℝ) ≤ L by linarith), sq_nonneg (n : ℝ)]
    linarith
  have l37 : log 37 ≤ 4 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
    exact le_trans (by norm_num) h
  have h := log_le_log (by linarith) A37
  rw [log_mul (by norm_num) (pow_ne_zero 2 s0.ne'), log_pow, Nat.cast_ofNat] at h
  linarith

end SGF.BridgeText
