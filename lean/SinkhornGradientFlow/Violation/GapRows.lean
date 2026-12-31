module
public import SinkhornGradientFlow.Violation.TailGap
import SinkhornGradientFlow.RankEstimate.Rows
import SinkhornGradientFlow.Flow.RowCov

/-! # The rows on the two sides of a gap

Manuscript, Appendix B, lines 12544–12566: the row at `y` gives a fixed mass to `(-∞, t + ζ y/2]`, and swapping outputs bounds the rows to the left of the gap.
Only (gibbs) is used, with a discrete target law. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

variable {q ν : PTwo ℝ} {f g : ℝ → ℝ}

/-- `∫ w₋ dλ_x` decreases in `x`, l. 12551–12553 -/
theorem row_neg_anti (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {x y : ℝ} (hxy : x ≤ y) :
    ∫⁻ w, ENNReal.ofReal (-w) ∂rowLaw unitCoeff ν g y ≤ ∫⁻ w, ENNReal.ofReal (-w) ∂rowLaw unitCoeff ν g x := by
  have hG : HasGaussianMoment ν.meas ∨ ν = q := .inl hν
  have p1 := hd.isProbabilityMeasure_rowLaw hG x
  have p2 := hd.isProbabilityMeasure_rowLaw hG y
  have cake (μ : Measure ℝ) : ∫⁻ w, ENNReal.ofReal (-w) ∂μ = ∫⁻ s in Ioi (0 : ℝ), μ {w | s ≤ max (-w) 0} := by
    rw [← lintegral_eq_lintegral_meas_le μ (f := fun w => max (-w) 0) (ae_of_all _ fun w => le_max_right _ _) (by fun_prop)]
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  rw [cake, cake]
  refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have e : {w : ℝ | s ≤ max (-w) 0} = (Ioi (-s))ᶜ := by
    ext w
    simp only [compl_Ioi, mem_Iic]
    constructor
    · intro h; have := (le_max_iff.1 h).resolve_right (not_le.2 hs); linarith
    · intro h; exact le_max_of_le_left (le_neg.2 h)
  rw [e, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  exact tsub_le_tsub_left (hd.rowLaw_mono hG hxy (IsUpperSet.Ioi _) measurableSet_Ioi) 1

/-- `½ ∫ w₋ dλ_y ≤ ∫ w₋ dν` if half of the mass of `q` lies to the left of `y` -/
theorem row_neg_le (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {y N : ℝ} (hy : 1 / 2 ≤ q.meas.real (Iic y))
    (h : ∫⁻ w, ENNReal.ofReal (-w) ∂ν.meas ≤ ENNReal.ofReal N) : ∫⁻ w, ENNReal.ofReal (-w) ∂rowLaw unitCoeff ν g y ≤ ENNReal.ofReal (2 * N) := by
  have k := hd.lintegral_lintegral_rowLaw (F := fun w => ENNReal.ofReal (-w)) (by fun_prop)
  have k1 : (∫⁻ w, ENNReal.ofReal (-w) ∂rowLaw unitCoeff ν g y) * q.meas (Iic y) ≤ ENNReal.ofReal N := by
    refine le_trans ?_ ((k.le).trans h)
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Iic fun x hx => row_neg_anti hd hν hx).trans (setLIntegral_le_lintegral _ _)
  have k2 : ENNReal.ofReal (1 / 2) ≤ q.meas (Iic y) := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hy
  have k3 := (mul_le_mul_right k2 _).trans k1
  calc _ = ENNReal.ofReal 2 * ((∫⁻ w, ENNReal.ofReal (-w) ∂rowLaw unitCoeff ν g y) * ENNReal.ofReal (1 / 2)) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul two_pos.le]; norm_num
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal N := mul_le_mul_right k3 _
    _ = _ := (ENNReal.ofReal_mul two_pos.le).symm

/-- **l. 12554–12557**: Markov's inequality for `w₊` in the row at `y` -/
theorem row_low_mass (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {y N w₀ : ℝ} (hw : 0 < w₀) (hN : 0 ≤ N)
    (h : ∫⁻ w, ENNReal.ofReal (-w) ∂rowLaw unitCoeff ν g y ≤ ENNReal.ofReal N) : 1 - (condMean unitCoeff q ν y + N) / w₀ ≤ (rowLaw unitCoeff ν g y).real (Iic w₀) := by
  have hG : HasGaussianMoment ν.meas ∨ ν = q := .inl hν
  have p2 := hd.isProbabilityMeasure_rowLaw hG y
  set ly := rowLaw unitCoeff ν g y with hly
  obtain ⟨M, -, -, hi⟩ := hd.exists_moments hG
  have i1 : Integrable (fun w : ℝ => w) ly := by simpa using (hi 1 y).1
  have i2 : Integrable (fun w : ℝ => max w 0) ly := i1.sup (integrable_zero ℝ ℝ ly)
  have i3 : Integrable (fun w : ℝ => max (-w) 0) ly := i1.neg.sup (integrable_zero ℝ ℝ ly)
  have e1 : ∫ w, max w 0 ∂ly = condMean unitCoeff q ν y + ∫ w, max (-w) 0 ∂ly := by
    rw [hd.condMean_eq, ← integral_add i1 i3]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    rcases le_total w 0 with h | h
    · simp only; rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · simp only; rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have e2 : ∫ w, max (-w) 0 ∂ly ≤ N := by
    refine (ENNReal.ofReal_le_ofReal_iff hN).1 (le_trans (le_of_eq ?_) h)
    rw [ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun x => le_max_right _ _)]
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  have e3 : w₀ * ly.real (Ioi w₀) ≤ ∫ w, max w 0 ∂ly := by
    calc w₀ * ly.real (Ioi w₀) = ∫ w in Ioi w₀, w₀ ∂ly := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in Ioi w₀, max w 0 ∂ly := setIntegral_mono_on (integrable_const _).integrableOn i2.integrableOn measurableSet_Ioi fun w (hw : w₀ < w) => hw.le.trans (le_max_left _ _)
      _ ≤ _ := setIntegral_le_integral i2 (ae_of_all _ fun x => le_max_right _ _)
  have e4 : ly.real (Ioi w₀) ≤ (condMean unitCoeff q ν y + N) / w₀ := by rw [le_div_iff₀ hw]; linarith
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  linarith

/-- **l. 12558–12561**: the exchange of outputs across the gap -/
theorem row_left (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {x y Δ z w₀ : ℝ} (hx : x + Δ ≤ y) (hΔ : 0 ≤ Δ) (hw : w₀ ≤ z) :
    (rowLaw unitCoeff ν g x).real (Ici z) * (rowLaw unitCoeff ν g y).real (Iic w₀) ≤ Real.exp (-(Δ * (z - w₀))) := by
  have hG : HasGaussianMoment ν.meas ∨ ν = q := .inl hν
  have p2 := hd.isProbabilityMeasure_rowLaw hG y
  have k := hd.swap_sets hG hx (measurableSet_Ici (a := z)) (measurableSet_Iic (a := w₀)) (b := w₀) (Ici_subset_Ici.2 hw) le_rfl hΔ
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (k.trans ?_)
  calc _ ≤ ∫⁻ _ in Ici z, ENNReal.ofReal (Real.exp (-(Δ * (z - w₀)))) ∂rowLaw unitCoeff ν g y :=
        setLIntegral_mono' measurableSet_Ici fun u (hu : z ≤ u) => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
    _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right' prob_le_one

/-- **l. 12562–12566**: the contributions of the left, the middle and the right to the mass of the target -/
theorem mass_split (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {A : Set ℝ} (hA : MeasurableSet A) {y Δ e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ≤ y - Δ, (rowLaw unitCoeff ν g x).real A ≤ e) : ν.meas.real A ≤ e + (q.meas.real (Icc (y - Δ) (y + Δ)) + q.meas.real (Ici (y + Δ))) := by
  have hG : HasGaussianMoment ν.meas ∨ ν = q := .inl hν
  have hp (x : ℝ) : IsProbabilityMeasure (rowLaw unitCoeff ν g x) := hd.isProbabilityMeasure_rowLaw hG x
  have k := hd.lintegral_lintegral_rowLaw (F := A.indicator 1) (measurable_one.indicator hA)
  simp only [lintegral_indicator_one hA] at k
  have b1 : ∫⁻ x in Iic (y - Δ), rowLaw unitCoeff ν g x A ∂q.meas ≤ ENNReal.ofReal e := by
    calc _ ≤ ∫⁻ _ in Iic (y - Δ), ENNReal.ofReal e ∂q.meas := setLIntegral_mono' measurableSet_Iic fun x hx =>
          (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) he).2 (h x hx)
      _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right' prob_le_one
  have b2 : ∫⁻ x in Ioi (y - Δ), rowLaw unitCoeff ν g x A ∂q.meas ≤ q.meas (Icc (y - Δ) (y + Δ)) + q.meas (Ici (y + Δ)) := by
    calc _ ≤ ∫⁻ _ in Ioi (y - Δ), 1 ∂q.meas := lintegral_mono fun x => prob_le_one
      _ = q.meas (Ioi (y - Δ)) := setLIntegral_one _
      _ ≤ q.meas (Icc (y - Δ) (y + Δ) ∪ Ici (y + Δ)) := measure_mono fun x (hx : y - Δ < x) => (le_total x (y + Δ)).imp (fun h => ⟨hx.le, h⟩) id
      _ ≤ _ := measure_union_le _ _
  have b3 : ν.meas A ≤ ENNReal.ofReal e + (q.meas (Icc (y - Δ) (y + Δ)) + q.meas (Ici (y + Δ))) := by
    rw [← k, ← lintegral_add_compl _ (measurableSet_Iic (a := y - Δ)), compl_Iic]; exact add_le_add b1 b2
  have b4 := ENNReal.toReal_mono (by finiteness) b3
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal he] at b4

/-- the first moment of the negative part of the target, `∫ w₋ dν ≲ 1/τ` -/
theorem target_neg {c C τ : ℝ} (hc : 0 < c) (hC : 0 < C) (τ0 : 0 < τ) (h : GaussianMomentLE (c * τ ^ 2) C ν.meas) :
    ∫⁻ w, ENNReal.ofReal (-w) ∂ν.meas ≤ ENNReal.ofReal ((1 + C / c) / τ) := by
  have e : ∫⁻ w, ENNReal.ofReal (-w) ∂ν.meas = ∫⁻ w, ENNReal.ofReal w ∂(negLaw ν).meas := by
    rw [negLaw_meas, lintegral_map (by fun_prop) measurable_neg]
  have k := exc_gauss (a := c * τ ^ 2) (r := 1 / τ) (by positivity) (by positivity) (moment_neg h)
  rw [e]
  calc _ ≤ ∫⁻ w, (ENNReal.ofReal (1 / τ) + ENNReal.ofReal (w - 1 / τ)) ∂(negLaw ν).meas :=
        lintegral_mono fun w => by simpa using ENNReal.ofReal_add_le (p := 1 / τ) (q := w - 1 / τ)
    _ = ENNReal.ofReal (1 / τ) + exc (negLaw ν).meas (1 / τ) := by rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one, exc]
    _ ≤ ENNReal.ofReal (1 / τ) + ENNReal.ofReal (C / c / τ) := by
        refine add_le_add le_rfl (k.trans (ENNReal.ofReal_le_ofReal ?_))
        rw [max_eq_left hC.le, div_le_iff₀ (by positivity)]
        have : C / c / τ * (2 * (c * τ ^ 2) * (1 / τ)) = 2 * C := by field_simp
        rw [this]
        have k1 : Real.exp (-(c * τ ^ 2 * (1 / τ) ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        nlinarith
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end RankData
end SGF
