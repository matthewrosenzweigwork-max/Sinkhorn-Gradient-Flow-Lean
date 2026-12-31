module
public import SinkhornGradientFlow.Admissible.Dense

/-! # The self displacement on a short interval with a buffer

Manuscript, Appendix B, lines 14365–14386: the integral in (sc:physical) is split into the interval, the rest of the buffer, and the positions outside. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- lines 14372–14375: the sums over a set of small mass, by (sc:localb) -/
theorem gauss_small_mass : ∃ C : ℝ, 0 < C ∧ ∀ (q : PTwo ℝ) (K : Set ℝ) (M z : ℝ), MeasurableSet K → 0 ≤ M → (∀ j : ℤ, q.meas.real (unitIco z j ∩ K) ≤ M) →
    ∫ y in K, (1 + |z - y|) ^ 2 * wh z y ∂rowFactor q ≤ C * √M := by
  obtain ⟨C, hC, h⟩ := RankData.exists_gauss_sum 1 le_rfl
  refine ⟨C * √(Real.exp (1 / 2)), by positivity, fun q K M z hK hM hm => ?_⟩
  have h0 (y : ℝ) : 0 ≤ (1 + |z - y|) ^ 2 * wh z y := by have := wh_pos z y; positivity
  have e0 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) (by unfold wh; fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (h ((rowFactor q).restrict K) z √(Real.exp (1 / 2) * M) (by positivity) fun j => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [Measure.restrict_apply (measurableSet_unitIco z j), one_pow, mul_one]
    have k := factor_sq_le q ((measurableSet_unitIco z j).inter hK) fun x hx y hy => unitIco_near x hx.1 y hy.1
    have k2 : q.meas (unitIco z j ∩ K) ≤ ENNReal.ofReal M := by
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hm j)
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity), ENNReal.ofReal_mul e0.le]
    exact k.trans (by gcongr)
  · rw [Real.sqrt_mul e0.le, mul_assoc]

theorem abs_mul_wt_le (z y : ℝ) : |z - y| * wt z y ≤ (1 + |z - y|) ^ 2 * wh z y * wh z y := by
  have e : wt z y = wh z y * wh z y := by rw [wt, wh, ← Real.exp_add]; congr 1; ring
  have := wh_pos z y
  rw [e, mul_assoc]
  gcongr
  nlinarith [abs_nonneg (z - y)]

namespace RankData

/-- **lines 14376–14386**: `I = [a, b]` is short and the rest of `[x - r, x + r]` has mass at most `M` -/
theorem self_packet : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s → ∀ a b r M : ℝ, x ∈ Icc a b → b - a ≤ 1 / 2 → 1 ≤ r → 0 ≤ M →
    q.meas.real (Icc (x - r) (x + r) \ Icc a b) ≤ M → ∀ z ∈ Icc a b,
      factorSum q z * |selfDisp q z| ≤ (b - a) * factorSum q z + C * √M + C * √(S.mu s) * Real.exp (-(r ^ 2 / 16)) := by
  obtain ⟨C₁, hC₁, h1⟩ := gauss_small_mass
  obtain ⟨C₂, hC₂, h2⟩ := factor_growth
  refine ⟨C₁ + C₂ * Real.exp C₂, by positivity, ?_⟩
  filter_upwards [h2, big_valid] with S h2 hS q hq x s hx a b r M hxI hab hr hM hm z hz
  have g0 := factorSum_pos q z
  obtain ⟨i1, e1⟩ := selfDisp_eq q z
  have e2 : factorSum q z * |selfDisp q z| = |∫ y, (z - y) * wt z y ∂rowFactor q| := by rw [e1, abs_div, abs_of_pos g0]; field_simp
  set K := Icc (x - r) (x + r) \ Icc a b with hK
  have mK : MeasurableSet K := measurableSet_Icc.diff measurableSet_Icc
  have iF := integrable_gauss q z
  set F : ℝ → ℝ := fun y => (1 + |z - y|) ^ 2 * wh z y with hF
  have F0 (y : ℝ) : 0 ≤ F y := by have := wh_pos z y; positivity
  have zx : |x - z| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hxI.1, hxI.2]
  have ba : 0 ≤ b - a := by linarith [hz.1, hz.2]
  have pt (y : ℝ) : ‖(z - y) * wt z y‖ ≤ (b - a) * wt z y + K.indicator F y + Real.exp (-(r ^ 2 / 16)) * F y := by
    have w0 := wt_pos z y
    have h0 := wh_pos z y
    have wh1 : wh z y ≤ 1 := by rw [wh]; exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (z - y)])
    have k := abs_mul_wt_le z y
    have t3 : 0 ≤ Real.exp (-(r ^ 2 / 16)) * F y := mul_nonneg (Real.exp_pos _).le (F0 y)
    have t2 : 0 ≤ K.indicator F y := indicator_nonneg (fun y _ => F0 y) y
    have t1 : 0 ≤ (b - a) * wt z y := mul_nonneg ba w0.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos w0]
    by_cases hy : y ∈ Icc a b
    · have : |z - y| ≤ b - a := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
      have := mul_le_mul_of_nonneg_right this w0.le
      linarith
    · by_cases hy' : y ∈ Icc (x - r) (x + r)
      · have e : K.indicator F y = F y := indicator_of_mem (⟨hy', hy⟩ : y ∈ K) F
        have : F y * wh z y ≤ F y := mul_le_of_le_one_right (F0 y) wh1
        rw [e]; change _ ≤ F y * wh z y at k; linarith
      · have far : r / 2 ≤ |z - y| := by
          have : r ≤ |x - y| := by
            by_contra hne
            obtain ⟨p1, p2⟩ := abs_lt.1 (not_le.1 hne)
            exact hy' ⟨by linarith, by linarith⟩
          have := abs_sub_le x z y
          linarith
        have w : wh z y ≤ Real.exp (-(r ^ 2 / 16)) := by
          rw [wh]
          refine Real.exp_le_exp.2 ?_
          have := pow_le_pow_left₀ (by linarith) far 2
          rw [sq_abs] at this
          linarith [this, show (r / 2) ^ 2 = r ^ 2 / 4 by ring]
        have := mul_le_mul_of_nonneg_left w (F0 y)
        change _ ≤ F y * wh z y at k
        linarith
  have i2 : Integrable (fun y => (b - a) * wt z y) (rowFactor q) := (integrable_wt q z).const_mul _
  have i3 : Integrable (K.indicator F) (rowFactor q) := iF.indicator mK
  have i4 : Integrable (fun y => Real.exp (-(r ^ 2 / 16)) * F y) (rowFactor q) := iF.const_mul _
  have k1 := h1 q K M z mK hM fun j => (measureReal_mono inter_subset_right).trans hm
  have k2 := (h2 q hq x s hx z).2.1
  have m0 := hS.mu_pos s
  have k3 : ∫ y, F y ∂rowFactor q ≤ C₂ * Real.exp C₂ * √(S.mu s) := by
    refine k2.trans ?_
    calc _ ≤ C₂ * √(S.mu s) * Real.exp (C₂ * 1) := by gcongr; linarith
      _ = _ := by rw [mul_one]; ring
  rw [e2]
  calc _ ≤ ∫ y, ((b - a) * wt z y + K.indicator F y + Real.exp (-(r ^ 2 / 16)) * F y) ∂rowFactor q :=
        norm_integral_le_of_norm_le ((i2.add i3).add i4) (ae_of_all _ pt)
    _ = (b - a) * factorSum q z + ∫ y in K, F y ∂rowFactor q + Real.exp (-(r ^ 2 / 16)) * ∫ y, F y ∂rowFactor q := by
        rw [integral_add (f := fun y => (b - a) * wt z y + K.indicator F y) (i2.add i3) i4, integral_add i2 i3, integral_const_mul, integral_const_mul, integral_indicator mK]; rfl
    _ ≤ (b - a) * factorSum q z + C₁ * √M + Real.exp (-(r ^ 2 / 16)) * (C₂ * Real.exp C₂ * √(S.mu s)) := by gcongr
    _ ≤ (b - a) * factorSum q z + (C₁ + C₂ * Real.exp C₂) * √M + (C₁ + C₂ * Real.exp C₂) * √(S.mu s) * Real.exp (-(r ^ 2 / 16)) := by
        have p1 : 0 ≤ C₂ * Real.exp C₂ * √M := by positivity
        have p2 : 0 ≤ C₁ * √(S.mu s) * Real.exp (-(r ^ 2 / 16)) := by positivity
        nlinarith

/-- lines 14363–14367: the factor on a short interval of positions, from its mass -/
theorem factor_packet : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, S.Spread q.meas 3 → ∀ x s, IsRank q.meas x s → ∀ a b κ : ℝ, x ∈ Icc a b → b - a ≤ 1 → 0 ≤ κ →
    κ * S.mu s ≤ q.meas.real (Icc a b) → ENNReal.ofReal (κ / C * √(S.mu s)) ≤ rowFactor q (Icc a b) ∧ ∀ z ∈ Icc a b, κ / C * √(S.mu s) ≤ factorSum q z := by
  obtain ⟨C, hC, h⟩ := factor_growth
  set D := C * Real.exp C with hD
  have C0 : 0 < C := by linarith
  have D1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp C0.le)
  have D0 : 0 < D := by linarith
  have E1 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  refine ⟨D * Real.exp (1 / 2), one_le_mul_of_one_le_of_one_le D1 E1, ?_⟩
  filter_upwards [h, big_valid] with S h hS q hq x s hx a b κ hxI hab hκ hm
  have m0 := hS.mu_pos s
  have s0 : 0 < √(S.mu s) := Real.sqrt_pos.2 m0
  have ss := Real.mul_self_sqrt m0.le
  have near : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |y - z| ≤ 1 := fun y hy z hz => by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
  have up : ∀ z ∈ Icc a b, factorSum q z ≤ D * √(S.mu s) := fun z hz => by
    refine (h q hq x s hx z).1.trans ?_
    calc _ ≤ C * √(S.mu s) * Real.exp (C * 1) := by gcongr; exact near x hxI z hz
      _ = _ := by rw [mul_one]; ring
  have k1 : q.meas (Icc a b) ≤ ENNReal.ofReal (D * √(S.mu s)) * rowFactor q (Icc a b) := by
    rw [meas_eq_setLIntegral, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun z hz => ENNReal.ofReal_le_ofReal (up z hz)
  have k2 : ENNReal.ofReal (κ / D * √(S.mu s)) ≤ rowFactor q (Icc a b) := by
    have p : 0 < D * √(S.mu s) := by positivity
    have e : ENNReal.ofReal (κ * S.mu s) = ENNReal.ofReal (D * √(S.mu s)) * ENNReal.ofReal (κ / D * √(S.mu s)) := by
      rw [← ENNReal.ofReal_mul p.le]; congr 1; field_simp; linear_combination -κ * ss
    have k3 : ENNReal.ofReal (κ * S.mu s) ≤ q.meas (Icc a b) := by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hm
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top).1 (e ▸ k3.trans k1)
  have e : κ / (D * Real.exp (1 / 2)) = κ / D / Real.exp (1 / 2) := by rw [div_div]
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) k2, fun z hz => ?_⟩
  · have : κ / D / Real.exp (1 / 2) ≤ κ / D := div_le_self (by positivity) E1
    rw [e]; exact mul_le_mul_of_nonneg_right this s0.le
  · have k4 := factor_le_of_near q measurableSet_Icc (x := z) (d := 1) fun y hy => near z hz y hy
    have k5 := (ENNReal.ofReal_le_ofReal_iff (by have := factorSum_pos q z; positivity)).1 (k2.trans k4)
    rw [one_pow] at k5
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

end RankData
end SGF
