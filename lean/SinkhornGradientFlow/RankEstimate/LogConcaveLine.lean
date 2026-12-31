module
public import SinkhornGradientFlow.Defs.Basic
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Real
import TauCeti.Analysis.Convex.LogConcave
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Log-concave laws on the line

Manuscript, Appendix B, lines 13250–13271: the tails, the third moment and the mass on either side of the mean of a law with
log-concave survival functions. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the functions `t ↦ ρ[t, ∞)` and `t ↦ ρ(-∞, t]` are log-concave -/
@[expose] def LogConcaveTails (ρ : Measure ℝ) : Prop := ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ x y : ℝ,
  ρ.real (Ici x) ^ (1 - θ) * ρ.real (Ici y) ^ θ ≤ ρ.real (Ici ((1 - θ) * x + θ * y)) ∧
  ρ.real (Iic x) ^ (1 - θ) * ρ.real (Iic y) ^ θ ≤ ρ.real (Iic ((1 - θ) * x + θ * y))

/-- the measure with density `e^{-W}`, `W` convex, has log-concave tails -/
theorem logConcaveTails_tilted {W : ℝ → ℝ} (hW : ConvexOn ℝ univ W) (hi : Integrable fun y => Real.exp (-W y)) :
    LogConcaveTails (volume.tilted fun y => -W y) := by
  set Z := ∫ y, Real.exp (-W y) with hZ
  have hZ0 : 0 < Z := integral_exp_pos hi
  have e (S : Set ℝ) (hS : MeasurableSet S) :
      (volume.tilted fun y => -W y).real S = (∫ y, S.indicator (fun y => Real.exp (-W y)) y) / Z := by
    rw [Measure.real, tilted_apply' _ _ hS, integral_indicator hS, ← integral_div, hZ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _).integrableOn (ae_of_all _ fun _ => by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
  have key (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (A B D : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
      (hABD : ∀ x ∈ A, ∀ y ∈ B, (1 - θ) * x + θ * y ∈ D) :
      (volume.tilted fun y => -W y).real A ^ (1 - θ) * (volume.tilted fun y => -W y).real B ^ θ ≤ (volume.tilted fun y => -W y).real D := by
    have hn (S : Set ℝ) (y : ℝ) : 0 ≤ S.indicator (fun y => Real.exp (-W y)) y := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    have hI (S : Set ℝ) : 0 ≤ ∫ y, S.indicator (fun y => Real.exp (-W y)) y := integral_nonneg (hn S)
    have h2 := MeasureTheory.Measure.integral_rpow_mul_integral_rpow_le_integral (volume : Measure ℝ) h0.le h1.le
      (f := A.indicator fun y => Real.exp (-W y)) (g := B.indicator fun y => Real.exp (-W y))
      (h := D.indicator fun y => Real.exp (-W y)) (hi.indicator hD) (hn A) (hn B) fun x y => by
        by_cases hx : x ∈ A
        · by_cases hy : y ∈ B
          · have hz := hABD x hx y hy
            simp only [smul_eq_mul]
            rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
            have := hW.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 h1.le) h0.le (by ring)
            simp only [smul_eq_mul] at this
            linarith
          · rw [indicator_of_notMem hy, Real.zero_rpow h0.ne', mul_zero]; exact hn D _
        · rw [indicator_of_notMem hx, Real.zero_rpow (by linarith), zero_mul]; exact hn D _
    rw [e A hA, e B hB, e D hD, Real.div_rpow (hI A) hZ0.le, Real.div_rpow (hI B) hZ0.le, div_mul_div_comm, ← Real.rpow_add hZ0,
      sub_add_cancel, Real.rpow_one]
    exact div_le_div_of_nonneg_right h2 hZ0.le
  intro θ h0 h1 x y
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rcases h1.eq_or_lt with rfl | h1
  · simp
  refine ⟨key θ h0 h1 _ _ _ measurableSet_Ici measurableSet_Ici measurableSet_Ici fun u hu v hv => ?_,
    key θ h0 h1 _ _ _ measurableSet_Iic measurableSet_Iic measurableSet_Iic fun u hu v hv => ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hu (by linarith)) (mul_le_mul_of_nonneg_left hv h0.le)
  · exact add_le_add (mul_le_mul_of_nonneg_left hu (by linarith)) (mul_le_mul_of_nonneg_left hv h0.le)

section moments
variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

private theorem tail_aux {x y : ℝ} (hx0 : 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) {A : ℝ} (hA : 3 / 4 ≤ A) (hy : y ≤ 1 / 4)
    (h : A ^ (1 - 1 / (1 + t)) * x ^ (1 / (1 + t)) ≤ y) : x ≤ (1 / 3) ^ t := by
  have h1t : 0 < 1 + t := by linarith
  have hA0 : 0 < A := by linarith
  have h2 := Real.rpow_le_rpow (by positivity) h h1t.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA0.le, ← Real.rpow_mul hx0,
    show (1 - 1 / (1 + t)) * (1 + t) = t by field_simp; ring, show 1 / (1 + t) * (1 + t) = 1 by field_simp, Real.rpow_one] at h2
  have hy0 : 0 ≤ y := le_trans (by positivity) h
  have h3 : y ^ (1 + t) ≤ (1 / 4 : ℝ) ^ t := (Real.rpow_le_rpow hy0 hy h1t.le).trans
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have h4 : (3 / 4 : ℝ) ^ t ≤ A ^ t := Real.rpow_le_rpow (by norm_num) hA ht
  have h5 : (3 / 4 : ℝ) ^ t * x ≤ (1 / 4) ^ t := (mul_le_mul_of_nonneg_right h4 hx0).trans (h2.trans h3)
  have h6 : (1 / 4 : ℝ) ^ t = (3 / 4) ^ t * (1 / 3) ^ t := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [h6] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- exponential tails at the scale of the standard deviation -/
theorem LogConcaveTails.tail (h : LogConcaveTails ρ) (h2 : MemLp id 2 ρ) (hs : 0 < variance id ρ) {t : ℝ} (ht : 0 ≤ t) :
    ρ.real {y | (2 + 4 * t) * √(variance id ρ) ≤ |y - ∫ z, z ∂ρ|} ≤ 2 * (1 / 3) ^ t := by
  set a := ∫ z, z ∂ρ with ha
  set s := √(variance id ρ) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hs
  have hch : ρ.real {y | 2 * s ≤ |y - a|} ≤ 1 / 4 := by
    have := meas_ge_le_variance_div_sq h2 (c := 2 * s) (by positivity)
    rw [mul_pow, Real.sq_sqrt hs.le, show variance id ρ / (2 ^ 2 * variance id ρ) = 1 / 4 by field_simp; norm_num] at this
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) this
  have h1t : 0 < 1 + t := by linarith
  have hθ0 : 0 ≤ 1 / (1 + t) := by positivity
  have hθ1 : 1 / (1 + t) ≤ 1 := by rw [div_le_one h1t]; linarith
  have g1 : ρ.real (Ici (a + 2 * s)) ≤ 1 / 4 := (measureReal_mono fun y hy => by
    simp only [mem_Ici, mem_setOf_eq] at hy ⊢; exact le_trans (by linarith) (le_abs_self _)).trans hch
  have g2 : ρ.real (Iic (a - 2 * s)) ≤ 1 / 4 := (measureReal_mono fun y hy => by
    simp only [mem_Iic, mem_setOf_eq] at hy ⊢; exact le_trans (by linarith) (neg_le_abs _)).trans hch
  have g3 : 3 / 4 ≤ ρ.real (Ici (a - 2 * s)) := by
    have : ρ.real (Ici (a - 2 * s))ᶜ ≤ 1 / 4 := (measureReal_mono (by rw [compl_Ici]; exact Iio_subset_Iic_self)).trans g2
    rw [probReal_compl_eq_one_sub measurableSet_Ici] at this
    linarith
  have g4 : 3 / 4 ≤ ρ.real (Iic (a + 2 * s)) := by
    have : ρ.real (Iic (a + 2 * s))ᶜ ≤ 1 / 4 := (measureReal_mono (by rw [compl_Iic]; exact Ioi_subset_Ici_self)).trans g1
    rw [probReal_compl_eq_one_sub measurableSet_Iic] at this
    linarith
  have k1 := (h _ hθ0 hθ1 (a - 2 * s) (a + (2 + 4 * t) * s)).1
  have k2 := (h _ hθ0 hθ1 (a + 2 * s) (a - (2 + 4 * t) * s)).2
  rw [show (1 - 1 / (1 + t)) * (a - 2 * s) + 1 / (1 + t) * (a + (2 + 4 * t) * s) = a + 2 * s by field_simp; ring] at k1
  rw [show (1 - 1 / (1 + t)) * (a + 2 * s) + 1 / (1 + t) * (a - (2 + 4 * t) * s) = a - 2 * s by field_simp; ring] at k2
  have b1 := tail_aux measureReal_nonneg ht g3 g1 k1
  have b2 := tail_aux measureReal_nonneg ht g4 g2 k2
  have hsub : {y | (2 + 4 * t) * s ≤ |y - a|} ⊆ Ici (a + (2 + 4 * t) * s) ∪ Iic (a - (2 + 4 * t) * s) := fun y hy => by
    simp only [mem_setOf_eq, mem_union, mem_Ici, mem_Iic] at hy ⊢
    rcases le_abs.1 hy with h | h
    · left; linarith
    · right; linarith
  linarith [(measureReal_mono hsub).trans (measureReal_union_le (μ := ρ) (Ici (a + (2 + 4 * t) * s)) (Iic (a - (2 + 4 * t) * s)))]

/-- the tails without a restriction on the level -/
theorem LogConcaveTails.tail_exp (h : LogConcaveTails ρ) (h2 : MemLp id 2 ρ) (hs : 0 < variance id ρ) {t : ℝ} (ht : 0 ≤ t) :
    ρ.real {y | t * √(variance id ρ) ≤ |y - ∫ z, z ∂ρ|} ≤ 4 * Real.exp (-(Real.log 3 / 4) * t) := by
  have e (u : ℝ) : ((1 : ℝ) / 3) ^ u = Real.exp (-(Real.log 3 * u)) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; congr 1; ring
  have h3 : Real.exp (Real.log 3 / 2) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    have : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have h3' : 1 ≤ Real.exp (Real.log 3 / 2) := Real.one_le_exp (by positivity)
  have key : Real.exp (-(Real.log 3 * ((t - 2) / 4))) = Real.exp (Real.log 3 / 2) * Real.exp (-(Real.log 3 / 4) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rcases le_total 2 t with h4 | h4
  · have := h.tail h2 hs (t := (t - 2) / 4) (by linarith)
    rw [show 2 + 4 * ((t - 2) / 4) = t by ring, e, key] at this
    refine this.trans ?_
    nlinarith [Real.exp_pos (-(Real.log 3 / 4) * t)]
  · refine (measureReal_le_one).trans ?_
    have h5 : 1 ≤ Real.exp (-(Real.log 3 * ((t - 2) / 4))) := Real.one_le_exp (by
      have : 0 < Real.log 3 := Real.log_pos (by norm_num)
      nlinarith)
    rw [key] at h5
    nlinarith [Real.exp_pos (-(Real.log 3 / 4) * t)]

end moments

/-- **l. 13262**: the third moment is at most a constant times the cube of the standard deviation -/
theorem exists_third_moment_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], LogConcaveTails ρ → MemLp id 2 ρ →
    0 < variance id ρ → Integrable (fun y => |y - ∫ z, z ∂ρ| ^ 3) ρ ∧
      ∫ y, |y - ∫ z, z ∂ρ| ^ 3 ∂ρ ≤ C * √(variance id ρ) ^ 3 := by
  set c : ℝ := Real.log 3 / 4 with hc
  have hc0 : 0 < c := by have : 0 < Real.log 3 := Real.log_pos (by norm_num); positivity
  have hI : IntegrableOn (fun t : ℝ => 4 * Real.exp (-c * t) * t ^ (3 - 1 : ℝ)) (Ioi 0) := by
    have := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := c) (by norm_num) one_pos hc0).const_mul 4
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    norm_num; ring
  set K := 3 * ∫ t in Ioi (0 : ℝ), 4 * Real.exp (-c * t) * t ^ (3 - 1 : ℝ) with hK
  refine ⟨max 1 K, le_max_left _ _, fun ρ _ h h2 hs => ?_⟩
  set a := ∫ z, z ∂ρ with ha
  set s := √(variance id ρ) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hs
  have hm : Measurable fun y : ℝ => |y - a| / s := by fun_prop
  have h4 : ∫⁻ y, ENNReal.ofReal ((|y - a| / s) ^ (3 : ℝ)) ∂ρ ≤ ENNReal.ofReal K := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul ρ (ae_of_all _ fun y => by positivity) hm.aemeasurable (by norm_num), hK,
      ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hI
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => by positivity))]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_) _
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h.tail_exp h2 hs ht.le))
    congr 1; ext y; simp only [mem_setOf_eq, le_div_iff₀ hs0, ← hsdef, ← ha]
  have hK0 : 0 ≤ K := by
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by positivity)
  have e3 (y : ℝ) : (|y - a| / s) ^ (3 : ℝ) = |y - a| ^ 3 / s ^ 3 := by rw [← div_pow]; exact_mod_cast Real.rpow_natCast _ 3
  simp only [e3] at h4
  have hm3 : Measurable fun y : ℝ => |y - a| ^ 3 / s ^ 3 := by fun_prop
  have h5 : Integrable (fun y => |y - a| ^ 3 / s ^ 3) ρ := ⟨hm3.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)]
    exact h4.trans_lt ENNReal.ofReal_lt_top⟩
  have h6 : ∫ y, |y - a| ^ 3 / s ^ 3 ∂ρ ≤ K := by
    rw [← ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun y => by positivity)] at h4
    exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h4
  refine ⟨(h5.mul_const (s ^ 3)).congr (ae_of_all _ fun y => by simp only; field_simp), ?_⟩
  rw [integral_div, div_le_iff₀ (by positivity)] at h6
  exact h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **(sc:halfmass)** for log-concave laws: a fixed part of the mass lies on either side of the mean -/
theorem exists_mass_beside_mean : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], LogConcaveTails ρ → MemLp id 2 ρ →
    0 < variance id ρ → c₀ ≤ ρ.real (Iic (∫ z, z ∂ρ)) ∧ c₀ ≤ ρ.real (Ici (∫ z, z ∂ρ)) := by
  obtain ⟨C, hC, H⟩ := exists_third_moment_bound
  refine ⟨1 / (4 * C ^ 2), by positivity, fun ρ _ h h2 hs => ?_⟩
  obtain ⟨i3, b3⟩ := H ρ h h2 hs
  set a := ∫ z, z ∂ρ with ha
  set s := √(variance id ρ) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hs
  have i1 : Integrable (fun y : ℝ => y) ρ := h2.integrable (by norm_num)
  have m2 : MemLp (fun y : ℝ => y - a) 2 ρ := h2.sub (memLp_const a)
  have i2 : Integrable (fun y : ℝ => (y - a) ^ 2) ρ := m2.integrable_sq
  have v : ∫ y, (y - a) ^ 2 ∂ρ = s ^ 2 := by
    rw [hsdef, Real.sq_sqrt hs.le, variance_eq_integral measurable_id.aemeasurable]; rfl
  have ia : Integrable (fun y : ℝ => |y - a|) ρ := (i1.sub (integrable_const a)).abs
  -- `s² ≤ (λ E|Y-a| + E|Y-a|³/λ)/2` with `λ = C s`
  have h4 : s / C ≤ ∫ y, |y - a| ∂ρ := by
    have h5 : ∫ y, (y - a) ^ 2 ∂ρ ≤ ∫ y, (C * s / 2 * |y - a| + 1 / (2 * (C * s)) * |y - a| ^ 3) ∂ρ := by
      refine integral_mono i2 ((ia.const_mul _).add (i3.const_mul _)) fun y => ?_
      simp only
      have hu : 0 ≤ |y - a| := abs_nonneg _
      rw [← sq_abs]
      have : C * s / 2 * |y - a| + 1 / (2 * (C * s)) * |y - a| ^ 3 - |y - a| ^ 2 = |y - a| * (C * s - |y - a|) ^ 2 / (2 * (C * s)) := by
        field_simp; ring
      have : 0 ≤ |y - a| * (C * s - |y - a|) ^ 2 / (2 * (C * s)) := by positivity
      linarith
    rw [integral_add (ia.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, v] at h5
    have h6 : 1 / (2 * (C * s)) * ∫ y, |y - a| ^ 3 ∂ρ ≤ s ^ 2 / 2 := by
      calc _ ≤ 1 / (2 * (C * s)) * (C * s ^ 3) := mul_le_mul_of_nonneg_left b3 (by positivity)
        _ = s ^ 2 / 2 := by field_simp
    rw [div_le_iff₀ (by positivity)]
    have h7 : s ^ 2 / 2 ≤ C * s / 2 * ∫ y, |y - a| ∂ρ := by linarith
    have h8 : s * s ≤ s * (C * ∫ y, |y - a| ∂ρ) := by linarith [h7]
    linarith [le_of_mul_le_mul_left h8 hs0]
  have hz : ∫ y, (y - a) ∂ρ = 0 := by rw [integral_sub i1 (integrable_const _)]; simp [ha]
  -- Cauchy–Schwarz on one side
  have side (S : Set ℝ) (hS : MeasurableSet S) (h7 : s / (2 * C) ≤ ∫ y in S, |y - a| ∂ρ) : 1 / (4 * C ^ 2) ≤ ρ.real S := by
    have h8 : ∫ y in S, |y - a| ∂ρ ≤ ∫ y in S, (C * s + 1 / (4 * C * s) * (y - a) ^ 2) ∂ρ := by
      refine integral_mono ia.integrableOn ((integrable_const _).add (i2.const_mul _).integrableOn) fun y => ?_
      simp only
      have : C * s + 1 / (4 * C * s) * (y - a) ^ 2 - |y - a| = (2 * C * s - |y - a|) ^ 2 / (4 * C * s) := by
        rw [← sq_abs (y - a)]; field_simp; ring
      have : 0 ≤ (2 * C * s - |y - a|) ^ 2 / (4 * C * s) := by positivity
      linarith
    rw [integral_add (integrable_const _) (i2.const_mul _).integrableOn, setIntegral_const, smul_eq_mul, integral_const_mul (1 / (4 * C * s))] at h8
    have h9 : ∫ y in S, (y - a) ^ 2 ∂ρ ≤ s ^ 2 := v ▸ setIntegral_le_integral i2 (ae_of_all _ fun y => sq_nonneg _)
    have h10 : 1 / (4 * C * s) * ∫ y in S, (y - a) ^ 2 ∂ρ ≤ 1 / (4 * C * s) * s ^ 2 := mul_le_mul_of_nonneg_left h9 (by positivity)
    have h11 : s / (2 * C) ≤ ρ.real S * (C * s) + 1 / (4 * C * s) * s ^ 2 := h7.trans (h8.trans (add_le_add_right h10 _))
    have h12 : (1 / (4 * C ^ 2)) * (C * s) ≤ ρ.real S * (C * s) := by
      have e1 : (1 / (4 * C ^ 2)) * (C * s) = s / (2 * C) - 1 / (4 * C * s) * s ^ 2 := by field_simp; ring
      linarith
    exact le_of_mul_le_mul_right h12 (by positivity)
  have iz : Integrable (fun y : ℝ => y - a) ρ := i1.sub (integrable_const a)
  have half (S : Set ℝ) (hS : MeasurableSet S) (σ : ℝ) (hσ : ∀ y, S.indicator (fun y => |y - a|) y = 1 / 2 * |y - a| + σ * (y - a)) :
      s / (2 * C) ≤ ∫ y in S, |y - a| ∂ρ := by
    rw [← integral_indicator hS, integral_congr_ae (ae_of_all _ hσ), integral_add (ia.const_mul _) (iz.const_mul _),
      integral_const_mul, integral_const_mul, hz, mul_zero, add_zero]
    calc s / (2 * C) = 1 / 2 * (s / C) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by norm_num)
  constructor
  · refine side _ measurableSet_Iic (half _ measurableSet_Iic (-(1 / 2)) fun y => ?_)
    rcases le_or_gt y a with hy | hy
    · rw [indicator_of_mem (mem_Iic.2 hy), abs_of_nonpos (by linarith)]; ring
    · rw [indicator_of_notMem (by simpa using hy), abs_of_pos (by linarith)]; ring
  · refine side _ measurableSet_Ici (half _ measurableSet_Ici (1 / 2) fun y => ?_)
    rcases le_or_gt a y with hy | hy
    · rw [indicator_of_mem (mem_Ici.2 hy), abs_of_nonneg (by linarith)]; ring
    · rw [indicator_of_notMem (by simpa using hy), abs_of_neg (by linarith)]; ring

end SGF
