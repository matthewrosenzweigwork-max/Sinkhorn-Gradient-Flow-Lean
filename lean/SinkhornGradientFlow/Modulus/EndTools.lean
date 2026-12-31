module
public import SinkhornGradientFlow.Scales.LocalScales
public import SinkhornGradientFlow.Scales.Translation

/-! # Tools for (sc:endmod): a remote first cell, removal of a tail, contraction under translation

Manuscript, lines 13158–13203. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace IsRankTarget
variable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsRankTarget U p)
include h

/-- lines 13190–13203, at the upper end: if `a - z` is less than the sum of the two mean excesses, then the tails at `a` and `z` are comparable -/
theorem tails_comparable {z a : ℝ} (hz : mode U ≤ z) (hza : z ≤ a) (hlt : a - z ≤ (cellMean p.meas z ⊤ - z) + (cellMean p.meas a ⊤ - a)) :
    (Real.exp (3 + (2 * Real.exp 3 + (2 * Real.exp 3) ^ 2)) * (1 + 4 * Real.exp 3))⁻¹ * p.meas.real (Ioi z) ≤ p.meas.real (Ioi a) := by
  have ha := hz.trans hza
  have bz := h.deriv_nonneg hz
  have ba := h.deriv_nonneg ha
  have e1 := (h.mean_excess hz).2
  have e2 := (h.mean_excess ha).2
  have mono := h.deriv_mono hza
  have hs := (h.deriv_sub hza).2
  have hE := Real.exp_pos 3
  set v := 1 + deriv U z with hv
  have v1 : 1 ≤ v := by linarith
  have v0 : 0 < v := by linarith
  have e3 : Real.exp 3 / (1 + deriv U a) ≤ Real.exp 3 / v := by gcongr; linarith
  have k1 : (a - z) * v ≤ 2 * Real.exp 3 := by
    have : a - z ≤ 2 * Real.exp 3 / v := by rw [mul_div_assoc]; linarith
    rwa [le_div_iff₀ v0] at this
  have k0 : 0 ≤ a - z := sub_nonneg.2 hza
  have k2 : a - z ≤ 2 * Real.exp 3 := by nlinarith
  have dU : U a - U z ≤ 2 * Real.exp 3 + (2 * Real.exp 3) ^ 2 := by
    have := (h.taylor z a).2
    have e : deriv U z * (a - z) ≤ (a - z) * v := by rw [hv]; nlinarith
    have : (a - z) ^ 2 ≤ (2 * Real.exp 3) ^ 2 := by gcongr
    linarith
  have va : 1 + deriv U a ≤ (1 + 4 * Real.exp 3) * v := by nlinarith
  have va0 : 0 < 1 + deriv U a := by linarith
  have t1 := (h.tail_mass hz).2
  have t2 := (h.tail_mass ha).1
  have pz := h.density_pos z
  set E := 2 * Real.exp 3 + (2 * Real.exp 3) ^ 2 with hEdef
  have hd : Real.exp (-E) * lineDensity U z ≤ lineDensity U a := by
    rw [h.density_eq z a, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) pz.le
  have pa := h.density_pos a
  refine le_trans ?_ t2
  calc _ ≤ (Real.exp (3 + E) * (1 + 4 * Real.exp 3))⁻¹ * (Real.exp 1 * (lineDensity U z / v)) := by gcongr
    _ = Real.exp (-2) * (Real.exp (-E) * lineDensity U z / ((1 + 4 * Real.exp 3) * v)) := by
        have e4 : Real.exp (3 + E) = Real.exp 1 * Real.exp 2 * Real.exp E := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [e4, Real.exp_neg, Real.exp_neg]; field_simp
    _ ≤ _ := by gcongr

/-- the same at the lower end -/
theorem tails_comparable_low {z a : ℝ} (hz : z ≤ mode U) (hza : a ≤ z) (hlt : z - a ≤ (z - cellMean p.meas ⊥ z) + (a - cellMean p.meas ⊥ a)) :
    (Real.exp (3 + (2 * Real.exp 3 + (2 * Real.exp 3) ^ 2)) * (1 + 4 * Real.exp 3))⁻¹ * p.meas.real (Iic z) ≤ p.meas.real (Iic a) := by
  obtain ⟨p', e, h'⟩ := h.exists_neg
  have k := h'.tails_comparable (z := -z) (a := -a) (by rw [h.mode_neg h']; linarith) (by linarith) (by
    rw [h.cellMean_neg_target e, h.cellMean_neg_target e]; linarith)
  rwa [h.real_Iio_neg e, h.real_Iio_neg e, h.real_Iio, h.real_Iio] at k

theorem second_moment_zero : ∫ y, y ^ 2 ∂p.meas ≤ 14 ^ 2 := by
  have h1 := h.second_moment
  have h2 := abs_le.1 h.abs_mode_le
  have i1 := integrable_sq_PTwo p (mode U)
  calc _ ≤ ∫ y, (2 * (y - mode U) ^ 2 + 2 * 7 ^ 2) ∂p.meas := by
        refine integral_mono (by simpa using integrable_sq_PTwo p 0) ((i1.const_mul 2).add (integrable_const _)) fun y => ?_
        have : (mode U) ^ 2 ≤ 7 ^ 2 := by nlinarith
        simp only
        nlinarith [sq_nonneg (y - 2 * mode U)]
    _ = 2 * (∫ y, (y - mode U) ^ 2 ∂p.meas) + 2 * 7 ^ 2 := by
        rw [integral_add (i1.const_mul 2) (integrable_const _), integral_const_mul]; simp
    _ ≤ _ := by linarith

/-- lines 13166–13174: removal of the tail `(-∞, a)` from the first cell -/
theorem mean_remove_tail {a y m : ℝ} (hay : a < y) (hm : 0 < m) (hmy : m ≤ p.meas.real (Iic y)) (hs : p.meas.real (Iic a) ≤ m / 2) :
    cellMean p.meas a y ≤ cellMean p.meas ⊥ y + 28 * √(p.meas.real (Iic a)) / m := by
  have hp := h.potential
  set s := p.meas.real (Iic a) with hsdef
  have hsa : s = rankOf p.meas a := (rankOf_coe _ _).symm
  have s0 : 0 < s := by rw [hsa, hp.rankOf_eq]; exact hp.cell_pos (EReal.bot_lt_coe a)
  have s1 : s ≤ 1 := measureReal_le_one
  have ec : p.meas.real (cell ⊥ a) = s := by rw [hsa, hp.rankOf_eq]
  have ey : p.meas.real (cell ⊥ y) = p.meas.real (Iic y) := by rw [← hp.rankOf_eq, rankOf_coe]
  have hay' : (a : EReal) < y := EReal.coe_lt_coe_iff.2 hay
  have sp1 := hp.real_cell_split (EReal.bot_lt_coe a) hay'
  have sp2 := hp.setIntegral_cell_split (EReal.bot_lt_coe a) hay' (integrable_id_PTwo p)
  have mc {u v : EReal} (huv : u < v) : ∫ z in cell u v, z ∂p.meas = p.meas.real (cell u v) * cellMean p.meas u v := by
    have := hp.cell_pos huv
    rw [cellMean_def]; field_simp
  rw [mc (EReal.bot_lt_coe y), mc hay', mc (EReal.bot_lt_coe a)] at sp2
  -- the mean of the first cell is negative
  have m0 : cellMean p.meas ⊥ y ≤ 0 := by
    have k := hp.cellMean_mono (EReal.bot_lt_coe y) bot_lt_top le_rfl le_top
    have e : cellMean p.meas ⊥ ⊤ = 0 := by
      have : cell ⊥ ⊤ = univ := by ext z; simp [cell]
      rw [cellMean_def, this, setIntegral_univ, h.centered, mul_zero]
    rwa [e] at k
  -- the removed first moment
  have mt : -(14 * √s) ≤ s * cellMean p.meas ⊥ a := by
    have k := sq_integral_sub_le p 0 (u := 0) (v := s) (left_mem_Icc.2 zero_le_one) ⟨s0.le, s1⟩
    simp only [sub_zero] at k
    have e1 := hp.setIntegral_ranks (F := fun v => v) (by fun_prop) ⊥ a
    have e2 := hp.setIntegral_ranks (F := fun v => v ^ 2) (by fun_prop) ⊥ a
    rw [rankOf_bot, ← hsa] at e1 e2
    rw [intervalIntegral.integral_of_le s0.le, intervalIntegral.integral_of_le s0.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, e1, e2,
      mc (EReal.bot_lt_coe a), ec, abs_of_pos s0, abs_of_nonneg (setIntegral_nonneg (measurableSet_cell _ _) fun _ _ => sq_nonneg _)] at k
    have e3 : ∫ v in cell ⊥ a, v ^ 2 ∂p.meas ≤ 14 ^ 2 :=
      (setIntegral_le_integral (by simpa using integrable_sq_PTwo p 0) (ae_of_all _ fun _ => sq_nonneg _)).trans h.second_moment_zero
    have k2 : (s * cellMean p.meas ⊥ a) ^ 2 ≤ (14 * √s) ^ 2 := by
      rw [mul_pow 14, Real.sq_sqrt s0.le]
      calc _ ≤ s * 14 ^ 2 := k.trans (by gcongr)
        _ = _ := by ring
    exact (abs_le.1 (abs_le_of_sq_le_sq k2 (by positivity))).1
  set A := p.meas.real (cell a y)
  have hA : m / 2 ≤ A := by rw [ec, ey] at sp1; linarith
  have hA0 : 0 < A := by linarith
  -- the identity `A (m(a,y) - m(-∞,y)) = s (m(-∞,y) - m(-∞,a))`
  have key : A * (cellMean p.meas a y - cellMean p.meas ⊥ y) ≤ 14 * √s := by
    rw [sp1, ec] at sp2
    have : s * cellMean p.meas ⊥ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos s0.le m0
    linarith
  have hq := Real.sqrt_nonneg s
  have : cellMean p.meas a y - cellMean p.meas ⊥ y ≤ 28 * √s / m := by
    rw [le_div_iff₀ hm]
    rcases le_total (cellMean p.meas a y - cellMean p.meas ⊥ y) 0 with hn | hn
    · nlinarith
    · nlinarith
  linarith

/-- lines 13176–13190: the mean of a short interval moves with speed at most `1 - c d²` -/
theorem mean_contraction {u v B : ℝ} (huv : u < v) (hd : v - u ≤ 1 / 2) (hB : ∀ y ∈ Icc u (v + (v - u)), (1 + |deriv U y|) * (v - u) ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ v - u) :
    cellMean p.meas ((u + t : ℝ)) ((v + t : ℝ)) - cellMean p.meas u v ≤ (1 - (24 * Real.exp (2 * B) ^ 2)⁻¹ * (v - u) ^ 2) * t := by
  have hp := h.potential
  set d := v - u with hdd
  have d0 : 0 < d := sub_pos.2 huv
  have hder (r : ℝ) : HasDerivAt (fun t : ℝ => cellMean p.meas ((u + t : ℝ)) ((v + t : ℝ)))
      (1 - cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell ((u + r : ℝ)) ((v + r : ℝ)))]) r := by
    have k := (translation_derivative h (a := ((u + r : ℝ) : EReal)) (b := ((v + r : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 (by linarith))).1
    have k2 : HasDerivAt (fun t : ℝ => t - r) 1 r := (hasDerivAt_id r).sub_const r
    have k3 := HasDerivAt.comp r (by simpa using k) k2
    rw [mul_one] at k3
    refine k3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply]
    rw [← EReal.coe_add, ← EReal.coe_add]; congr 2 <;> ring
  have hcov (r : ℝ) (hr : r ∈ Icc 0 t) : (24 * Real.exp (2 * B) ^ 2)⁻¹ * d ^ 2 ≤
      cov[fun y => y, deriv U; ProbabilityTheory.cond p.meas (cell ((u + r : ℝ)) ((v + r : ℝ)))] := by
    have hlt : ((u + r : ℝ) : EReal) < (v + r : ℝ) := EReal.coe_lt_coe_iff.2 (by linarith)
    refine le_trans ?_ (h.half_error_le_cov hlt)
    have sub : Icc (u + r) (v + r) ⊆ Icc u (v + d) := Icc_subset_Icc (by linarith [hr.1]) (by linarith [hr.2])
    have rat {x y : ℝ} (hx : x ∈ Icc u (v + d)) (hy : y ∈ Icc u (v + d)) : lineDensity U y ≤ Real.exp (2 * B) * lineDensity U x :=
      (h.density_ratio (B := 2 * B) (by linarith) (fun y hy => by
        have := hB y hy
        have e : v + d - u = 2 * d := by rw [hdd]; ring
        rw [e]; linarith) hx hy).2
    have hu : u + r ∈ Icc u (v + d) := sub ⟨le_rfl, by linarith⟩
    set q := lineDensity U (u + r)
    have q0 : 0 < q := h.density_pos _
    have hE := Real.exp_pos (2 * B)
    have k1 := h.le_cellError (a := ((u + r : ℝ) : EReal)) (b := ((v + r : ℝ) : EReal)) (c := u + r) (d := v + r) (κ := q / Real.exp (2 * B)) (by linarith)
      (by rw [cell_coe]) (by positivity) fun y hy => by
        rw [div_le_iff₀ hE, mul_comm]; exact rat (sub ⟨hy.1.le, hy.2.le⟩) hu
    have k2 : p.meas.real (cell ((u + r : ℝ) : EReal) ((v + r : ℝ) : EReal)) ≤ Real.exp (2 * B) * q * d := by
      rw [h.mass_cell (by linarith)]
      calc _ ≤ ∫ _ in (u + r)..(v + r), Real.exp (2 * B) * q := intervalIntegral.integral_mono_on (by linarith) (h.continuous_density.intervalIntegrable _ _) (by simp)
              fun y hy => rat hu (sub hy)
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, hdd]; ring
    have k3 := hp.cell_pos hlt
    rw [show v + r - (u + r) = d by rw [hdd]; ring] at k1
    set A := p.meas.real (cell ((u + r : ℝ) : EReal) ((v + r : ℝ) : EReal))
    set Er := cellError p.meas ((u + r : ℝ) : EReal) ((v + r : ℝ) : EReal)
    set E := Real.exp (2 * B)
    have k4 : d ^ 2 / (12 * E ^ 2) * A ≤ Er := by
      refine le_trans ?_ k1
      calc _ ≤ d ^ 2 / (12 * E ^ 2) * (E * q * d) := by gcongr
        _ = _ := by field_simp
    have k5 : d ^ 2 / (12 * E ^ 2) ≤ A⁻¹ * Er := by rw [le_inv_mul_iff₀ k3]; linarith
    calc _ = 1 / 2 * (d ^ 2 / (12 * E ^ 2)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have key := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (f := fun t : ℝ => cellMean p.meas ((u + t : ℝ)) ((v + t : ℝ)))
    (C := 1 - (24 * Real.exp (2 * B) ^ 2)⁻¹ * d ^ 2) (fun r _ => (hder r).continuousAt.continuousWithinAt)
    (fun r _ => (hder r).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [(hder r).deriv]; linarith [hcov r (interior_subset hr)]) 0 (left_mem_Icc.2 ht) t (right_mem_Icc.2 ht) ht
  simpa using key

end IsRankTarget
end SGF
