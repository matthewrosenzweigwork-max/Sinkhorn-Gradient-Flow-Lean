module

public import SinkhornGradientFlow.Independent.EndMoments
public import SinkhornGradientFlow.Independent.EndRanks
public import SinkhornGradientFlow.Admissible.Wide
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Flow.StepDefs

/-! # Integration in the rank variable: the error in `L²(0,1)`

Manuscript, Appendix B, lines 15237 to 15256. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.RankData SGF.StepText

/-- **l. 15237–15238**: `‖𝖢°(X) - Y‖₂ ≤ C K` for a law that satisfies one of the two tests -/
theorem target_error : ∃ C : ℝ, 0 < C ∧ ∀ (R₀ : ℝ) (P₂ : ℕ), 0 < R₀ → 5 ≤ P₂ → ∀ᶠ S in big, ∀ (q : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → rankError unitCoeff S.P q S.P ≤ ENNReal.ofReal (C * S.K) := by
  obtain ⟨C₁, C10, mid⟩ := middle_ranks
  obtain ⟨C₂, C20, last⟩ := last_ranks
  obtain ⟨C₃, C30, len⟩ := length_square
  set M := C₁ ^ 2 + C₂ with hM
  have M0 : 0 < M := by positivity
  refine ⟨√(M * C₃), Real.sqrt_pos.2 (mul_pos M0 C30), fun R₀ P₂ hR hP => ?_⟩
  filter_upwards [mid R₀ P₂ hR hP, big_reflect_pair (last R₀ P₂ hR hP), last R₀ P₂ hR hP, len] with S mS rS lS nS q b₀ hb test
  obtain ⟨hS, S', hS', hr, lS'⟩ := rS
  obtain ⟨-, -, -, len, k3⟩ := nS
  have h3 := hS.three_le
  set c1 := S.cut 1 with hc1
  set c2 := S.cut (S.n - 1) with hc2
  have p1 : 0 < c1 := hS.cut_pos one_pos (by omega)
  have p12 : c1 ≤ c2 := hS.cut_mono (by omega) (by omega)
  have p2 : c2 < 1 := hS.cut_lt_one (by omega)
  set f : ℝ → ℝ := fun u => condMean unitCoeff q S.P (q.meas.quantile u) - S.P.meas.quantile u with hf
  set g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (|f u| ^ 2) with hg
  have cL := continuous_L hS
  have iL : IntervalIntegrable (fun s => S.L s ^ 2) volume 0 1 := (cL.pow 2).intervalIntegrable _ _
  have iv : ∀ a b : ℝ, IntervalIntegrable (fun s => S.L s ^ 2) volume a b := fun a b => (cL.pow 2).intervalIntegrable _ _
  have L00 : ∀ s, 0 ≤ S.L s ^ 2 := fun s => sq_nonneg _
  -- the middle
  have midb : ∫⁻ u in Icc c1 c2, g u ≤ ENNReal.ofReal (M * ∫ s in c1..c2, S.L s ^ 2) := by
    have le : ∀ u ∈ Icc c1 c2, g u ≤ ENNReal.ofReal (C₁ ^ 2 * S.L u ^ 2) := by
      intro u hu
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (mS q b₀ hb test u hu) 2
    refine (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ le)).trans ?_
    have ii : IntegrableOn (fun u => C₁ ^ 2 * S.L u ^ 2) (Icc c1 c2) := ((cL.pow 2).const_mul _).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun s => mul_nonneg (sq_nonneg _) (L00 s))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le p12]
    refine mul_le_mul_of_nonneg_right ?_ (intervalIntegral.integral_nonneg p12 fun s _ => L00 s)
    linarith
  -- the last cell
  have upb : ∫⁻ u in Ioo c2 1, g u ≤ ENNReal.ofReal (M * ∫ s in c2..1, S.L s ^ 2) := by
    obtain ⟨-, k, e⟩ := lS q b₀ hb test
    refine k.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (intervalIntegral.integral_nonneg p2.le fun s _ => L00 s)
    linarith [sq_nonneg C₁]
  -- the first cell, by reflection
  have lob : ∫⁻ u in Ioo 0 c1, g u ≤ ENNReal.ofReal (M * ∫ s in (0 : ℝ)..c1, S.L s ^ 2) := by
    have test' : S'.TestLow b₀ (negLaw q).meas ∨ S'.TestHigh R₀ P₂ (negLaw q).meas :=
      test.imp (TestLow.neg hS hS' hr) (TestHigh.neg hS hS' hr)
    obtain ⟨-, k, -⟩ := lS' (negLaw q) b₀ hb test'
    have cut' : S'.cut (S'.n - 1) = 1 - c1 := by
      rw [hr.1, hS.cut_neg hS' hr (by omega), show S.n - (S.n - 1) = 1 by omega]
    have L1 : S'.L 1 = S.L 0 := by rw [hS.L_neg hS' hr, sub_self]
    rw [cut', L1, sub_sub_cancel] at k
    set g' : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal
      (|condMean unitCoeff (negLaw q) S'.P ((negLaw q).meas.quantile s) - S'.P.meas.quantile s| ^ 2) with hg'
    have same : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), g' (1 - t) = g t := by
      filter_upwards [negLaw_quantile_ae q, ae_restrict_mem measurableSet_Ioo] with t e1 ht
      have e2 : S'.P.meas.quantile (1 - t) = -S.P.meas.quantile t := by
        rw [hS.quantile_P_neg hS' hr ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
      rw [hg', hg, hf]
      dsimp only
      rw [e1, e2, hr.P_eq, condMean_neg (.inl hS.hasGaussianMoment), neg_sub_neg, abs_sub_comm]
    have sub : Ioo (0 : ℝ) c1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (p12.trans p2.le)
    have e3 : ∫⁻ u in Ioo 0 c1, g u = ∫⁻ u in Ioo 0 c1, g' (1 - u) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) same] with t ht
      exact ht.symm
    have mp := Measure.measurePreserving_sub_left (volume : Measure ℝ) 1
    have e4 : ∫⁻ u in Ioo 0 c1, g' (1 - u) = ∫⁻ s in Ioo (1 - c1) 1, g' s := by
      have := mp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding g' (Ioo (1 - c1) 1)
      rwa [preimage_const_sub_Ioo, sub_self, sub_sub_cancel] at this
    rw [e3, e4]
    refine k.trans (ENNReal.ofReal_le_ofReal ?_)
    have e5 : ∫ s in (0 : ℝ)..c1, S.L s ^ 2 = c1 * S.L 0 ^ 2 := by
      have e : ∫ s in (0 : ℝ)..c1, S.L s ^ 2 = ∫ _ in (0 : ℝ)..c1, S.L 0 ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le p1.le] at hs
        have a : S.pos s = S.pos 0 := by rw [hS.pos_low hs.2, hS.pos_low p1.le]
        simp only [L_eq_pos hS, a]
      rw [e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [e5]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg p1.le (L00 0))
    linarith [sq_nonneg C₁]
  have total : ∫⁻ u in Ioo (0 : ℝ) 1, g u ≤ ENNReal.ofReal (M * C₃ * S.K ^ 2) := by
    have cover : Ioo (0 : ℝ) 1 ⊆ Ioo 0 c1 ∪ Icc c1 c2 ∪ Ioo c2 1 := by
      intro u hu
      rcases lt_or_ge u c1 with a | a
      · exact Or.inl (Or.inl ⟨hu.1, a⟩)
      rcases le_or_gt u c2 with b | b
      · exact Or.inl (Or.inr ⟨a, b⟩)
      · exact Or.inr ⟨b, hu.2⟩
    have u1 := lintegral_union_le (μ := volume) g (Ioo 0 c1 ∪ Icc c1 c2) (Ioo c2 1)
    have u2 := lintegral_union_le (μ := volume) g (Ioo 0 c1) (Icc c1 c2)
    refine ((lintegral_mono_set cover).trans (u1.trans (add_le_add (u2.trans (add_le_add lob midb)) upb))).trans ?_
    have n1 := mul_nonneg M0.le (intervalIntegral.integral_nonneg (μ := volume) p1.le fun s _ => L00 s)
    have n2 := mul_nonneg M0.le (intervalIntegral.integral_nonneg (μ := volume) p12 fun s _ => L00 s)
    have n3 := mul_nonneg M0.le (intervalIntegral.integral_nonneg (μ := volume) p2.le fun s _ => L00 s)
    rw [← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (add_nonneg n1 n2) n3, ← mul_add, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals (iv _ _) (iv _ _),
      intervalIntegral.integral_add_adjacent_intervals (iv _ _) (iv _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k := mul_le_mul_of_nonneg_left len M0.le
    have k' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 (sq_nonneg S.K)) M0.le
    linear_combination k + k'
  have m : AEStronglyMeasurable f ranks := by
    have a : AEMeasurable (fun u => condMean unitCoeff q S.P (q.meas.quantile u)) ranks :=
      (measurable_condMean unitCoeff q S.P).comp_aemeasurable (measurePreserving_ranks q).measurable.aemeasurable
    have b : AEMeasurable S.P.meas.quantile ranks := (measurePreserving_ranks S.P).measurable.aemeasurable
    exact (a.sub b).aestronglyMeasurable
  have sq : eLpNorm f 2 ranks ^ 2 = ∫⁻ u in Ioo (0 : ℝ) 1, g u := by
    rw [TauCeti.eLpNorm_two_sq_eq_lintegral m]
    change ∫⁻ u in Ioo (0 : ℝ) 1, ‖f u‖ₑ ^ 2 = _
    refine lintegral_congr fun u => ?_
    rw [hg]
    dsimp only
    rw [ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  have K0 : 0 ≤ S.K := one_div_nonneg.2 (mul_nonneg hS.n_pos.le hS.tau_pos.le)
  change eLpNorm f 2 ranks ≤ _
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [sq, ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) K0), mul_pow, Real.sq_sqrt (mul_nonneg M0.le C30.le)]
  exact total

/-- **l. 15240–15256**: the passage from `𝖢°` to `𝖢` in `L²`, for every law with the Gaussian moments of l. 12246 -/
theorem sample_cross {a₀ C₀ : ℝ} (ha : 0 < a₀) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S : RankData, S.Valid → ∀ q ν : PTwo ℝ, GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas →
    GaussianMomentLE (a₀ * S.τ ^ 2) C₀ ν.meas →
      volume.real {s ∈ Ioo (0 : ℝ) 1 | 1 / S.τ ^ 10 < |q.meas.quantile s|} ≤ C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ∧
      eLpNorm (fun s => condMean unitCoeff q ν (q.meas.quantile s)) 4 ranks ≤ ENNReal.ofReal (C / S.τ) ∧
      eLpNorm (fun s => condMean unitCoeff q S.P (q.meas.quantile s)) 4 ranks ≤ ENNReal.ofReal (C / S.τ) ∧
      (CloseCross S a₀ C₀ q ν → eLpNorm (fun s => condMean unitCoeff q ν (q.meas.quantile s) - condMean unitCoeff q S.P (q.meas.quantile s)) 2 ranks ≤
        ENNReal.ofReal (Real.exp (-(1 / S.τ ^ 40)) + C / S.τ * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2))) := by
  set C₁ := max C₀ 1 with hC₁
  have C11 : 1 ≤ C₁ := le_max_right _ _
  have C10 : 0 < C₁ := zero_lt_one.trans_le C11
  set M := √(√(2 * C₁ / a₀ ^ 2)) with hM
  set N : ℝ := √(√25352) with hN
  have M0 : 0 ≤ M := Real.sqrt_nonneg _
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have r4 : ∀ x : ℝ, 0 ≤ x → √(√x) ^ 4 = x := fun x hx => by
    rw [show √(√x) ^ 4 = (√(√x) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  set C := C₁ * (M + N) + M + N + C₁ with hC
  have CM : M ≤ C := by
    have := mul_nonneg C10.le (add_nonneg M0 N0)
    linarith
  have CN : N ≤ C := by
    have := mul_nonneg C10.le (add_nonneg M0 N0)
    linarith
  have C1C : C₁ ≤ C := by
    have := mul_nonneg C10.le (add_nonneg M0 N0)
    linarith
  have CE : C₁ * (M + N) ≤ C := by linarith
  refine ⟨a₀ / 4, C, by positivity, by linarith, fun S hS q ν hq hν => ?_⟩
  have t0 := hS.tau_pos
  set a := a₀ * S.τ ^ 2 with haa
  have a0 : 0 < a := mul_pos ha (pow_pos t0 2)
  set R := 1 / S.τ ^ 10 with hR
  have R0 : 0 < R := by positivity
  have le1 : ∀ ρ : PTwo ℝ, GaussianMomentLE a C₀ ρ.meas → GaussianMomentLE a C₁ ρ.meas := fun ρ h =>
    le_trans h (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  -- the mass beyond `R`
  set E : Set ℝ := {y | R < |y|} with hE
  have Em : MeasurableSet E := measurableSet_lt measurable_const measurable_abs
  have mass : q.meas.real E ≤ C₁ * Real.exp (-(a * R ^ 2)) := by
    have k := mul_meas_ge_le_lintegral₀ (μ := q.meas)
      (f := fun y : ℝ => ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2))) (by fun_prop) (ENNReal.ofReal (Real.exp (a * R ^ 2)))
    have sub : E ⊆ {y | ENNReal.ofReal (Real.exp (a * R ^ 2)) ≤ ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2))} := by
      intro y hy
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ a0.le))
      exact pow_le_pow_left₀ R0.le (by rw [Real.norm_eq_abs]; exact le_of_lt hy) 2
    have k' := (mul_le_mul' le_rfl (measure_mono sub)).trans (k.trans (le1 q hq))
    have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top k'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal C10.le] at r
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact r
  have dec : Real.exp (-(a * R ^ 2)) ≤ Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ a₀ * S.τ ^ 2 * R ^ 2 := by positivity
    rw [haa]
    linarith
  -- the fourth moments
  have four : ∀ (ρ : PTwo ℝ), GaussianMomentLE a C₀ ρ.meas → eLpNorm (condMean unitCoeff q ρ) 4 q.meas ≤ ENNReal.ofReal (M / S.τ) := by
    intro ρ h
    refine eLpNorm_four_le _ _ _ (div_nonneg M0 t0.le) ((lintegral_four_of_gaussian a0 (le1 ρ h)).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_pow, hM, r4 _ (by positivity), haa]
    exact le_of_eq (by field_simp)
  have fourP : eLpNorm (condMean unitCoeff q S.P) 4 q.meas ≤ ENNReal.ofReal (N / S.τ) := by
    refine eLpNorm_four_le _ _ _ (div_nonneg N0 t0.le) ?_
    obtain ⟨i4, b4⟩ := target_fourth hS.target
    have e : ∫⁻ y, ‖y‖ₑ ^ 4 ∂S.P.meas = ∫⁻ x, ENNReal.ofReal (x ^ 4 / S.τ ^ 4) ∂S.p.meas := by
      rw [show S.P.meas = _ from hS.rescaled, lintegral_map (by fun_prop) (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), Even.pow_abs ⟨2, rfl⟩, div_pow]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (i4.div_const _) (ae_of_all _ fun x => by positivity), integral_div]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_pow, hN, r4 _ (by norm_num)]
    exact div_le_div_of_nonneg_right b4 (by positivity)
  have comp : ∀ (F : ℝ → ℝ), Measurable F → ∀ p : ℝ≥0∞, eLpNorm (fun s => F (q.meas.quantile s)) p ranks = eLpNorm F p q.meas :=
    fun F hF p => eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (measurePreserving_ranks q)
  refine ⟨?_, ?_, ?_, fun close => ?_⟩
  · have e : volume.real {s ∈ Ioo (0 : ℝ) 1 | R < |q.meas.quantile s|} = q.meas.real E := by
      have mp := measurePreserving_ranks q
      have k := mp.measure_preimage Em.nullMeasurableSet
      rw [ranks, Measure.restrict_apply' measurableSet_Ioo, inter_comm] at k
      unfold Measure.real
      rw [← k]
      rfl
    rw [e]
    exact mass.trans (mul_le_mul C1C dec (Real.exp_pos _).le (by linarith))
  · rw [comp _ (measurable_condMean _ _ _)]
    exact (four ν hν).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right CM t0.le))
  · rw [comp _ (measurable_condMean _ _ _)]
    exact fourP.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right CN t0.le))
  set d : ℝ → ℝ := fun x => condMean unitCoeff q ν x - condMean unitCoeff q S.P x with hd
  have dm : Measurable d := (measurable_condMean _ _ _).sub (measurable_condMean _ _ _)
  rw [comp d dm]
  have small0 : 0 ≤ C / S.τ * Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2) :=
    mul_nonneg (div_nonneg (by linarith) t0.le) (Real.exp_pos _).le
  rw [ENNReal.ofReal_add (Real.exp_pos _).le small0]
  rcases close with e | ⟨-, -, close⟩
  · have z : d = 0 := by
      funext x
      rw [hd, e]
      exact sub_self _
    rw [z, eLpNorm_zero]
    exact zero_le
  have split : d = Eᶜ.indicator d + E.indicator d := (indicator_compl_add_self E d).symm
  have s1 : eLpNorm (Eᶜ.indicator d) 2 q.meas ≤ ENNReal.ofReal (Real.exp (-(1 / S.τ ^ 40))) := by
    have b : ∀ᵐ x ∂q.meas, ‖Eᶜ.indicator d x‖ ≤ Real.exp (-(1 / S.τ ^ 40)) := by
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Eᶜ
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        have h1 : |x| ≤ R := not_lt.1 hx
        have hx' : x ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10) := abs_le.1 h1
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans (close x hx' x hx')
      · rw [indicator_of_notMem hx, norm_zero]
        exact (Real.exp_pos _).le
    refine (eLpNorm_le_of_ae_bound (dm.indicator Em.compl).aestronglyMeasurable b).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  have s2 : eLpNorm (E.indicator d) 2 q.meas ≤
      ENNReal.ofReal (C / S.τ * Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict Em.nullMeasurableSet]
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := q.meas.restrict E) (f := d) (p := 2) (q := 4)
      (by norm_num) dm.aestronglyMeasurable
    have e2 : (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal : ℝ) = 1 / 4 := by norm_num
    rw [e2, Measure.restrict_apply_univ] at h1
    have h2 : eLpNorm d 4 (q.meas.restrict E) ≤ ENNReal.ofReal ((M + N) / S.τ) := by
      refine (eLpNorm_mono_measure d Measure.restrict_le_self).trans ?_
      refine (eLpNorm_sub_le (by norm_num)).trans ?_
      rw [add_div, ENNReal.ofReal_add (div_nonneg M0 t0.le) (div_nonneg N0 t0.le)]
      exact add_le_add (four ν hν) fourP
    have h3 : q.meas E ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₁ * Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2)) := by
      have m4 : q.meas E ≤ ENNReal.ofReal ((C₁ * Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2)) ^ 4) := by
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal (mass.trans ?_)
        rw [mul_pow, ← Real.exp_natCast_mul]
        refine mul_le_mul (le_self_pow₀ C11 four_ne_zero) (le_of_eq ?_) (Real.exp_pos _).le (by positivity)
        rw [haa]
        congr 1
        push_cast
        ring
      have x0 : 0 ≤ C₁ * Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2) := mul_nonneg C10.le (Real.exp_pos _).le
      refine (ENNReal.rpow_le_rpow m4 (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg x0 _) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul x0]
      norm_num
    refine h1.trans ((mul_le_mul' h2 h3).trans ?_)
    rw [← ENNReal.ofReal_mul (div_nonneg (add_nonneg M0 N0) t0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (M + N) / S.τ * (C₁ * Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2)) =
        C₁ * (M + N) / S.τ * Real.exp (-(a₀ / 4) * S.τ ^ 2 * R ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right CE t0.le) (Real.exp_pos _).le
  conv_lhs => rw [split]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add s1 s2)

end SGF.EndText
