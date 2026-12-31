module
public import SinkhornGradientFlow.Violation.PacketBounds

/-! # Swaps across a gap, and the ranks of an inverse interval

Manuscript, Appendix B, lines 14752–14776 and 15149–15157. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 14759–14776**: the comparison of `r = Φ_q(y)` with `Φ(t)` for `t = 𝖢°(y)`, for every source law: the swaps with separation `Δ` across a gap. The two
integrals are over the target -/
theorem rank_swap : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (y Δ : ℝ), 0 < Δ → let t := condMean unitCoeff q S.P y
    |q.meas.real (Iic y) - S.P.meas.real (Iic t)| ≤ q.meas.real (Ioo (y - Δ) (y + Δ)) +
      C * (∫ z in Iic t, Real.exp (-(Δ * (t - z))) ∂S.P.meas + ∫ z in Ici t, Real.exp (-(Δ * (z - t))) ∂S.P.meas) := by
  obtain ⟨c₀, h0, H⟩ := exists_halfmass
  refine ⟨c₀⁻¹, by positivity, ?_⟩
  filter_upwards [big_valid] with S hS q y Δ hΔ t
  have hm : 0 < S.τ ^ 2 / 2 := by have := hS.tau_pos; positivity
  have hP := hS.target.isStronglyLogConcave hS.tau_pos hS.rescaled
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q S.P
  have hG : HasGaussianMoment S.P.meas ∨ S.P = q := .inl hS.hasGaussianMoment
  obtain ⟨h1, h2⟩ := H hm hP h y
  set lam := rowLaw unitCoeff S.P g with hlam
  have hp (x : ℝ) : IsProbabilityMeasure (lam x) := h.isProbabilityMeasure_rowLaw hG x
  set φ₁ : ℝ → ℝ≥0∞ := (Iic t).indicator fun z => ENNReal.ofReal (Real.exp (-(Δ * (t - z)))) with hφ₁
  set φ₂ : ℝ → ℝ≥0∞ := (Ici t).indicator fun z => ENNReal.ofReal (Real.exp (-(Δ * (z - t)))) with hφ₂
  have m1 : Measurable φ₁ := Measurable.indicator (by fun_prop) measurableSet_Iic
  have m2 : Measurable φ₂ := Measurable.indicator (by fun_prop) measurableSet_Ici
  have ml : Measurable lam := measurable_rowLaw _ _ h.measurable_right
  have mI : Measurable fun x => lam x (Iic t) := (Measure.measurable_coe measurableSet_Iic).comp ml
  have c1 : ENNReal.ofReal c₀ ≤ lam y (Iic t) := by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h1
  have c2 : ENNReal.ofReal c₀ ≤ lam y (Ici t) := by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h2
  have hc0 : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.2 h0).ne'
  have inv {a b : ℝ≥0∞} (h : ENNReal.ofReal c₀ * a ≤ b) : a ≤ ENNReal.ofReal c₀⁻¹ * b := by
    rw [ENNReal.ofReal_inv_of_pos h0, ← ENNReal.mul_le_iff_le_inv hc0 ENNReal.ofReal_ne_top]; exact h
  -- one position
  have pt (x : ℝ) : ENNReal.ofReal |(Iic y).indicator (fun _ => (1 : ℝ)) x - (lam x).real (Iic t)| ≤
      (Ioo (y - Δ) (y + Δ)).indicator (fun _ => (1 : ℝ≥0∞)) x + ENNReal.ofReal c₀⁻¹ * (∫⁻ z, φ₁ z ∂lam x + ∫⁻ z, φ₂ z ∂lam x) := by
    have l0 : 0 ≤ (lam x).real (Iic t) := measureReal_nonneg
    have l1 : (lam x).real (Iic t) ≤ 1 := measureReal_le_one
    rcases le_or_gt x (y - Δ) with hx | hx
    · refine (inv (b := ∫⁻ z, φ₁ z ∂lam x) ?_).trans ((by gcongr; exact le_self_add : _ ≤ ENNReal.ofReal c₀⁻¹ * (∫⁻ z, φ₁ z ∂lam x + ∫⁻ z, φ₂ z ∂lam x)).trans le_add_self)
      rw [indicator_of_mem (mem_Iic.2 (by linarith)), abs_of_nonneg (by linarith), ← probReal_compl_eq_one_sub measurableSet_Iic, ofReal_measureReal, compl_Iic, hφ₁,
        lintegral_indicator measurableSet_Iic, mul_comm]
      have k := h.swap_sets_low hG (x := x) (x' := y) (Δ := Δ) (by linarith) measurableSet_Ioi measurableSet_Iic (A := Ioi t) (B := Iic t) (b := t) Ioi_subset_Ici_self le_rfl hΔ.le
      refine (mul_le_mul_right c1 _).trans (k.trans (le_of_eq ?_))
      simp only [neg_mul]; rfl
    rcases lt_or_ge x (y + Δ) with hx' | hx'
    · refine le_add_right ?_
      rw [show (Ioo (y - Δ) (y + Δ)).indicator (fun _ => (1 : ℝ≥0∞)) x = 1 from indicator_of_mem (show x ∈ Ioo (y - Δ) (y + Δ) from ⟨hx, hx'⟩) _]
      refine ENNReal.ofReal_le_one.2 ?_
      by_cases hxy : x ∈ Iic y
      · rw [indicator_of_mem hxy, abs_le]; constructor <;> linarith
      · rw [indicator_of_notMem hxy, abs_le]; constructor <;> linarith
    · refine (inv (b := ∫⁻ z, φ₂ z ∂lam x) ?_).trans ((by gcongr; exact le_add_self : _ ≤ ENNReal.ofReal c₀⁻¹ * (∫⁻ z, φ₁ z ∂lam x + ∫⁻ z, φ₂ z ∂lam x)).trans le_add_self)
      rw [indicator_of_notMem (by simp only [mem_Iic, not_le]; linarith), zero_sub, abs_neg, abs_of_nonneg l0, ofReal_measureReal, hφ₂, lintegral_indicator measurableSet_Ici]
      have k := h.swap_sets hG (x := y) (x' := x) (Δ := Δ) hx' measurableSet_Ici measurableSet_Iic (A := Ici t) (B := Iic t) (b := t) le_rfl le_rfl hΔ.le
      refine (mul_le_mul_left c2 _).trans (k.trans (le_of_eq ?_))
      simp only [neg_mul]; rfl
  -- integration over the source
  have i1 : Integrable ((Iic y).indicator fun _ => (1 : ℝ)) q.meas := (integrable_const 1).indicator measurableSet_Iic
  have i2 : Integrable (fun x => (lam x).real (Iic t)) q.meas :=
    Integrable.of_bound mI.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have e1 : ∫ x, (lam x).real (Iic t) ∂q.meas = S.P.meas.real (Iic t) := by
    have k := h.lintegral_lintegral_rowLaw (F := (Iic t).indicator 1) (measurable_one.indicator measurableSet_Iic)
    simp only [lintegral_indicator_one measurableSet_Iic] at k
    rw [measureReal_def, ← k, ← integral_toReal mI.aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)]; rfl
  have e2 : q.meas.real (Iic y) - S.P.meas.real (Iic t) = ∫ x, ((Iic y).indicator (fun _ => (1 : ℝ)) x - (lam x).real (Iic t)) ∂q.meas := by
    rw [integral_sub i1 i2, e1, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
  have r1 : ∫⁻ z, φ₁ z ∂S.P.meas = ENNReal.ofReal (∫ z in Iic t, Real.exp (-(Δ * (t - z))) ∂S.P.meas) := by
    rw [hφ₁, lintegral_indicator measurableSet_Iic, ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine Integrable.of_bound (by fun_prop) 1 ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun u (hu : u ≤ t) => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg hΔ.le (sub_nonneg.2 hu)]
  have r2 : ∫⁻ z, φ₂ z ∂S.P.meas = ENNReal.ofReal (∫ z in Ici t, Real.exp (-(Δ * (z - t))) ∂S.P.meas) := by
    rw [hφ₂, lintegral_indicator measurableSet_Ici, ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine Integrable.of_bound (by fun_prop) 1 ((ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun u (hu : t ≤ u) => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg hΔ.le (sub_nonneg.2 hu)]
  have n1 : 0 ≤ ∫ z in Iic t, Real.exp (-(Δ * (t - z))) ∂S.P.meas := integral_nonneg fun _ => (Real.exp_pos _).le
  have n2 : 0 ≤ ∫ z in Ici t, Real.exp (-(Δ * (z - t))) ∂S.P.meas := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), e2]
  have mR {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable fun x => ∫⁻ z, φ z ∂lam x := (Measure.measurable_lintegral hφ).comp ml
  calc _ ≤ ∫⁻ x, ENNReal.ofReal |(Iic y).indicator (fun _ => (1 : ℝ)) x - (lam x).real (Iic t)| ∂q.meas := by
        refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans (le_of_eq ?_)
        exact ofReal_integral_eq_lintegral_ofReal (i1.sub i2).abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ ∫⁻ x, ((Ioo (y - Δ) (y + Δ)).indicator (fun _ => (1 : ℝ≥0∞)) x + ENNReal.ofReal c₀⁻¹ * (∫⁻ z, φ₁ z ∂lam x + ∫⁻ z, φ₂ z ∂lam x)) ∂q.meas := lintegral_mono pt
    _ = q.meas (Ioo (y - Δ) (y + Δ)) + ENNReal.ofReal c₀⁻¹ * (∫⁻ z, φ₁ z ∂S.P.meas + ∫⁻ z, φ₂ z ∂S.P.meas) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioo), lintegral_const_mul (f := fun x => ∫⁻ z, φ₁ z ∂lam x + ∫⁻ z, φ₂ z ∂lam x) _ ((mR m1).add (mR m2)), lintegral_add_left (mR m1),
          h.lintegral_lintegral_rowLaw m1, h.lintegral_lintegral_rowLaw m2, lintegral_indicator_const measurableSet_Ioo, one_mul]
    _ = _ := by
        rw [r1, r2, ← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_mul (by positivity), ← ofReal_measureReal (s := Ioo (y - Δ) (y + Δ)),
          ← ENNReal.ofReal_add measureReal_nonneg (by positivity)]

/-- **l. 15149–15157**: if the positions outside the branch map to the correct sides of `I`, the ranks of `I_k` for `q_k` are those of `I` for `q_{k+1}`. For every
law and every continuous map -/
theorem inverse_ranks (q ν : PTwo ℝ) (hν : HasGaussianMoment ν.meas) {h a b a' b' x₁ x₂ : ℝ} (h1 : x₁ < a') (h2 : a' ≤ b') (h3 : b' < x₂)
    (hm : StrictMonoOn (mapT q ν h) (Icc x₁ x₂)) (ha : mapT q ν h a' = a) (hb : mapT q ν h b' = b)
    (hl : ∀ y ≤ x₁, mapT q ν h y < a) (hr : ∀ y, x₂ ≤ y → b < mapT q ν h y) :
    q.meas.real (Iio a') = (out q ν h).real (Iio a) ∧ q.meas.real (Ioi b') = (out q ν h).real (Ioi b) ∧
      mapT q ν h ⁻¹' Icc a b = Icc a' b' := by
  have m := measurable_mapT q ν h
  have e (A : Set ℝ) (hA : MeasurableSet A) : (out q ν h).real A = q.meas.real (mapT q ν h ⁻¹' A) := by rw [out, step_eq_map, map_measureReal_apply m hA]
  have I1 : a' ∈ Icc x₁ x₂ := ⟨h1.le, by linarith⟩
  have I2 : b' ∈ Icc x₁ x₂ := ⟨by linarith, h3.le⟩
  have hab : a ≤ b := by rw [← ha, ← hb]; exact hm.monotoneOn I1 I2 h2
  have lo (z : ℝ) : mapT q ν h z < a ↔ z < a' := by
    rcases le_total z x₁ with hz | hz
    · exact ⟨fun _ => by linarith, fun _ => hl z hz⟩
    rcases le_total x₂ z with hz' | hz'
    · exact ⟨fun k => by linarith [hr z hz'], fun k => by linarith⟩
    · rw [← ha]; exact hm.lt_iff_lt ⟨hz, hz'⟩ I1
  have up (z : ℝ) : b < mapT q ν h z ↔ b' < z := by
    rcases le_total z x₁ with hz | hz
    · exact ⟨fun k => by linarith [hl z hz], fun k => by linarith⟩
    rcases le_total x₂ z with hz' | hz'
    · exact ⟨fun _ => by linarith, fun _ => hr z hz'⟩
    · rw [← hb]; exact hm.lt_iff_lt I2 ⟨hz, hz'⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [e _ measurableSet_Iio]; congr 1; ext z; exact (lo z).symm
  · rw [e _ measurableSet_Ioi]; congr 1; ext z; exact (up z).symm
  · ext z
    simp only [mem_preimage, mem_Icc]
    rw [← not_lt, ← not_lt, lo, up, not_lt, not_lt]

end RankData
end SGF
