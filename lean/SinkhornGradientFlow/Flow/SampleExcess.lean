module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.TailLevels
import SinkhornGradientFlow.Scales.Tail
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # The maximum of a sample and the excess over a level

Manuscript, lines 12322–12324 (probabilities of a small and of a large maximum) and lines 12327–12332 (first two moments of the excess). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

theorem maximum_probability (P : PTwo ℝ) (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j, HasLaw (Z j) P.meas Pr) (hi : iIndepFun Z Pr) (M : ℕ) [NeZero M] (z : ℝ) :
    Pr {w | ⨆ j : Fin M, Z j w < z} ≤ ENNReal.ofReal (Real.exp (-(M * P.meas.real (Ici z)))) ∧
      Pr {w | z < ⨆ j : Fin M, Z j w} ≤ ENNReal.ofReal (M * P.meas.real (Ici z)) := by
  have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  have law : ∀ (j : ℕ) {s : Set ℝ}, MeasurableSet s → Pr (Z j ⁻¹' s) = P.meas s := fun j s hs => by
    rw [← (hZ j).map_eq, Measure.map_apply_of_aemeasurable (hZ j).aemeasurable hs]
  constructor
  · have e : {w | ⨆ j : Fin M, Z j w < z} = ⋂ j ∈ Finset.range M, Z j ⁻¹' Iio z := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_preimage, mem_Iio]
      refine ⟨fun h j hj => (le_ciSup (finite_range fun j : Fin M => Z j w).bddAbove ⟨j, hj⟩).trans_lt h, fun h => ?_⟩
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin M => Z j w)
      rw [← hj]; exact h j j.2
    rw [e, hi.measure_inter_preimage_eq_mul (Finset.range M) (sets := fun _ => Iio z) fun _ _ => measurableSet_Iio, Finset.prod_congr rfl fun j _ => law j measurableSet_Iio,
      Finset.prod_const, Finset.card_range]
    have e2 : P.meas (Iio z) = ENNReal.ofReal (1 - P.meas.real (Ici z)) := by
      rw [← ofReal_measureReal, ← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    have h1 : P.meas.real (Ici z) ≤ 1 := measureReal_le_one
    rw [e2, ← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_neg, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
  · have s : {w | z < ⨆ j : Fin M, Z j w} ⊆ ⋃ j : Fin M, Z j ⁻¹' Ici z := fun w hw => by
      have hw : z < ⨆ j : Fin M, Z j w := hw
      obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hw
      exact mem_iUnion.2 ⟨j, hj.le⟩
    refine (measure_mono s).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    rw [Finset.sum_congr rfl fun (j : Fin M) _ => law j measurableSet_Ici, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast, ofReal_measureReal]

/-- the layer-cake formula for the powers of the excess -/
theorem excess_layercake (P : PTwo ℝ) (τ : ℝ) {i : ℕ} (hi : 1 ≤ i) (z : ℝ) :
    ∫ t, (τ * max (t - z) 0) ^ i ∂P.meas = i * τ ^ i * ∫ s in Ioi (0 : ℝ), s ^ (i - 1) * P.meas.real (Ici (z + s)) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have n1 : ∀ t : ℝ, 0 ≤ max (t - z) 0 := fun t => le_max_right _ _
  have A : ∫ t, max (t - z) 0 ^ i ∂P.meas = i * ∫ s in Ioi (0 : ℝ), s ^ (i - 1) * P.meas.real (Ici (z + s)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => pow_nonneg (n1 t) _) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae]
    · have L := lintegral_rpow_eq_lintegral_meas_le_mul P.meas (f := fun t => max (t - z) 0) (ae_of_all _ n1) (by fun_prop) hi0
      simp only [Real.rpow_natCast] at L
      rw [L, ENNReal.toReal_mul, ENNReal.toReal_ofReal hi0.le]
      congr 2
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : (0 : ℝ) < s := hs
      have e : {t : ℝ | s ≤ max (t - z) 0} = Ici (z + s) := by
        ext t; simp only [mem_ofPred_eq, mem_Ici, le_max_iff]
        exact ⟨fun h => h.elim (fun h => by linarith) fun h => absurd h (not_le.2 hs0), fun h => Or.inl (by linarith)⟩
      have e2 : ((i : ℝ) - 1) = ((i - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub hi]; ring
      rw [e, e2, Real.rpow_natCast, mul_comm, ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : (0 : ℝ) < s := hs
      simp only [Pi.zero_apply]; positivity
    · have : Measurable fun s : ℝ => P.meas.real (Ici (z + s)) := by
        have a : Antitone fun s : ℝ => P.meas.real (Ici (z + s)) := fun s t hst => measureReal_mono (Ici_subset_Ici.2 (by linarith))
        exact a.measurable
      exact ((measurable_id.pow_const _).mul this).aestronglyMeasurable
  calc _ = ∫ t, τ ^ i * max (t - z) 0 ^ i ∂P.meas := by simp only [mul_pow]
    _ = _ := by rw [integral_const_mul, A]; ring

/-- the moments of the excess over a level far out, in the units of the target -/
theorem target_excess {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p) {i : ℕ} (hi : i = 1 ∨ i = 2) {y : ℝ} (hy : 14 ≤ y) :
    ∫ t, max (t - y) 0 ^ i ∂p.meas ≤ 32 * Real.exp 5 * y ^ (-(i : ℤ)) * p.meas.real (Ici y) := by
  have i1 : 1 ≤ i := by omega
  have m7 := abs_le.1 h.abs_mode_le
  have hy' : mode U + 1 ≤ y := by linarith
  have d := h.deriv_sub (by linarith : mode U ≤ y)
  rw [h.deriv_mode, sub_zero] at d
  have a1 : y / 4 ≤ deriv U y := by linarith [d.1]
  have a0 : 0 < deriv U y := by linarith
  have u0 := h.density_pos y
  have Q := target_real_Ici_pos h y
  have hz := (hazard_bounds h hy)
  obtain ⟨g1, -⟩ := h.mills le_rfl hy'
  simp only [Real.rpow_zero, one_mul, zero_add, Real.rpow_one, div_one] at g1
  rw [← target_real_Ici h] at g1
  have g2 := (h.mills (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hy').2
  have e : ∫ t, max (t - y) 0 ^ i ∂p.meas = ∫ t in Ioi y, (t - y) ^ (i : ℝ) * lineDensity U t := by
    have e1 : (fun t : ℝ => max (t - y) 0 ^ i) = (Ioi y).indicator fun t => (t - y) ^ i := by
      funext t
      by_cases ht : t ∈ Ioi y
      · rw [indicator_of_mem ht, max_eq_left (by linarith [mem_Ioi.1 ht])]
      · rw [indicator_of_notMem ht, max_eq_right (by linarith [not_lt.1 ht]), zero_pow (by omega)]
    rw [e1, integral_indicator measurableSet_Ioi, h.potential.setIntegral_density measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Real.rpow_natCast]
  rw [e]
  refine g2.trans ?_
  have G : Real.Gamma ((i : ℝ) + 1) ≤ 2 := by
    rw [Real.Gamma_nat_eq_factorial]; rcases hi with rfl | rfl <;> norm_num [Nat.factorial]
  have E : Real.exp 5 * Real.exp (-5) = 1 := by rw [← Real.exp_add]; norm_num
  have g3 : lineDensity U y / deriv U y ≤ Real.exp 5 * p.meas.real (Ici y) := by
    calc _ = Real.exp 5 * (Real.exp (-5) * (lineDensity U y / deriv U y)) := by rw [← mul_assoc, E, one_mul]
      _ ≤ _ := by gcongr
  have y0 : 0 < y := by linarith
  have pw : 1 / deriv U y ^ i ≤ 16 * y ^ (-(i : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc y ^ i = 4 ^ i * (y / 4) ^ i := by rw [← mul_pow]; congr 1; ring
      _ ≤ 16 * deriv U y ^ i := by
        gcongr
        rcases hi with rfl | rfl <;> norm_num
  have e3 : deriv U y ^ ((i : ℝ) + 1) = deriv U y ^ i * deriv U y := by rw [Real.rpow_add a0, Real.rpow_one, Real.rpow_natCast]
  rw [e3]
  have z0 : 0 < y ^ (-(i : ℤ)) := by positivity
  calc Real.Gamma ((i : ℝ) + 1) * (lineDensity U y / (deriv U y ^ i * deriv U y)) = Real.Gamma ((i : ℝ) + 1) * (1 / deriv U y ^ i * (lineDensity U y / deriv U y)) := by
        field_simp
    _ ≤ 2 * (16 * y ^ (-(i : ℤ)) * (Real.exp 5 * p.meas.real (Ici y))) := by gcongr
    _ = _ := by ring

/-- the excess in rescaled units and in the units of the target -/
theorem rescaled_excess {p P : PTwo ℝ} {τ : ℝ} (hτ : 0 < τ) (hP : IsRescaled τ p P) (i : ℕ) (z : ℝ) :
    ∫ t, (τ * max (t - z) 0) ^ i ∂P.meas = ∫ t, max (t - τ * z) 0 ^ i ∂p.meas := by
  rw [show P.meas = _ from hP, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [mul_max_of_nonneg _ _ hτ.le, mul_zero, mul_sub, mul_div_cancel₀ _ hτ.ne']

theorem excess_moments : ∃ C z₀ : ℝ, 0 < z₀ ∧ ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ →
    IsRescaled τ p P → ∀ i : ℕ, i = 1 ∨ i = 2 → ∀ z : ℝ, z₀ ≤ τ * z →
      ∫ t, (τ * max (t - z) 0) ^ i ∂P.meas = i * τ ^ i * ∫ s in Ioi (0 : ℝ), s ^ (i - 1) * P.meas.real (Ici (z + s)) ∧
      ∫ t, (τ * max (t - z) 0) ^ i ∂P.meas ≤ C * (τ * z) ^ (-(i : ℤ)) * P.meas.real (Ici z) := by
  refine ⟨32 * Real.exp 5, 14, by norm_num, fun U p P τ h hτ hP i hi z hz => ⟨excess_layercake P τ (by omega) z, ?_⟩⟩
  rw [rescaled_excess hτ hP, rescaled_real_Ici hτ hP]
  exact target_excess h hi hz

end SGF.IterationText
