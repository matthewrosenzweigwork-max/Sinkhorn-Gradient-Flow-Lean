module
public import SinkhornGradientFlow.Violation.TailTools

/-! # No return from the right tail, where the cross mean is close to the largest observation

Manuscript, Appendix B, lines 12437–12473. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 12447–12466**: the self mean at `y ≥ b/2`. `ρ` is `H_* (1-h)^j`, `m` a lower bound of the mass in `[A₀, y]` -/
theorem self_mean_far (q : PTwo ℝ) {b y A₀ h ρ m C' : ℝ} (hh : h ∈ Icc (1 / 2 : ℝ) 1) (C'0 : 0 < C') (m0 : 0 < m) (b1 : 16 ≤ b) (hy : b / 2 ≤ y) (hA : |A₀| ≤ b / 100)
    (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 - h) / 16) (hm : m ≤ q.meas.real (Icc A₀ y))
    (hb : ∀ t : ℝ, 4 ≤ t → rowFactor q (Ici (b + t)) ≤ ENNReal.ofReal (C' * Real.exp (-((1 - ρ) ^ 2 * t ^ 2 / 2)))) :
    y - selfDisp q y ≤ b + (y - A₀ - b ^ 2 / (16 * y) + (1 - h) * y / 4) + 4 * C' / m * Real.exp (-(b ^ 2 / 8)) / y := by
  have y0 : 0 < y := by linarith
  obtain ⟨A1, A2⟩ := abs_le.1 hA
  obtain ⟨h0, h1⟩ := hh
  obtain ⟨d, hd⟩ : ∃ d, d = b ^ 2 / (16 * y) := ⟨_, rfl⟩
  have dy : d * (16 * y) = b ^ 2 := by rw [hd]; field_simp
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have d1 : d ≤ b / 8 := by rw [hd, div_le_iff₀ (by positivity)]; nlinarith
  have d2 : d ≤ y / 4 := by linarith
  rw [← hd]
  obtain ⟨t, ht⟩ : ∃ t, t = y - A₀ - d + (1 - h) * y / 4 := ⟨_, rfl⟩
  have q0 : 0 ≤ (1 - h) * y := mul_nonneg (by linarith) y0.le
  have q1 : (1 - h) * y ≤ y / 2 := by nlinarith
  have t0 : y / 2 ≤ y - A₀ - d := by linarith
  have t1 : y / 2 ≤ t := by rw [ht]; linarith
  have t4 : 4 ≤ t := by linarith
  have tp : 0 < t := by linarith
  have r1 : 31 / 32 ≤ 1 - ρ := by linarith
  have rt : y - A₀ - d ≤ (1 - ρ) * t := by
    have k1 : t ≤ 6 / 5 * y := by rw [ht]; linarith
    have k2 : ρ * t ≤ (1 - h) / 16 * (6 / 5 * y) := mul_le_mul hρ k1 tp.le (by linarith)
    rw [sub_mul, one_mul]
    nlinarith
  rw [← ht]
  have zy : 3 / 4 * b ≤ b + t - y := by rw [ht]; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - ρ := ⟨_, rfl⟩
  rw [← hr] at r1 rt hb
  have r2 : 1 / 2 ≤ r ^ 2 := by nlinarith
  -- the excess of the self factor
  have E : exc (rowFactor q) (b + t) ≤ ENNReal.ofReal (C' * Real.exp (-(r ^ 2 * t ^ 2 / 2)) / (r ^ 2 * t)) := by
    refine lintegral_excess_le measurable_id (by positivity) (by positivity) fun s hs => ?_
    have k := hb (t + s) (by linarith)
    rw [← add_assoc] at k
    refine k.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C'0.le
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg s)]
  have S := self_mean_upper q (y := y) (by linarith) (by positivity) E
  have g0 := factorSum_pos q y
  have G := factor_lower q (measurableSet_Icc (a := A₀) (b := y)) (y := y) (d := y - A₀) fun z hz => by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have G' : m * Real.exp (-((y - A₀) ^ 2 / 2)) ≤ factorSum q y := by
    calc _ ≤ Real.exp ((y - A₀) ^ 2 / 2) * factorSum q y * Real.exp (-((y - A₀) ^ 2 / 2)) := mul_le_mul_of_nonneg_right (hm.trans G) (Real.exp_pos _).le
      _ = Real.exp ((y - A₀) ^ 2 / 2) * Real.exp (-((y - A₀) ^ 2 / 2)) * factorSum q y := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have fin : Real.exp (-((b + t - y) ^ 2 / 2)) * (C' * Real.exp (-(r ^ 2 * t ^ 2 / 2)) / (r ^ 2 * t)) / factorSum q y ≤ 4 * C' / m * Real.exp (-(b ^ 2 / 8)) / y := by
    calc _ ≤ Real.exp (-((b + t - y) ^ 2 / 2)) * (C' * Real.exp (-(r ^ 2 * t ^ 2 / 2)) / (1 / 2 * (y / 2))) / (m * Real.exp (-((y - A₀) ^ 2 / 2))) := by gcongr
      _ = 4 * C' / m * (Real.exp (-((b + t - y) ^ 2 / 2)) * Real.exp (-(r ^ 2 * t ^ 2 / 2)) * (Real.exp (-((y - A₀) ^ 2 / 2)))⁻¹) / y := by field_simp; norm_num
      _ = 4 * C' / m * Real.exp (-((b + t - y) ^ 2 / 2) + -(r ^ 2 * t ^ 2 / 2) + (y - A₀) ^ 2 / 2) / y := by rw [← Real.exp_neg, neg_neg, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) y0.le
          have k1 : (y - A₀ - d) ^ 2 ≤ r ^ 2 * t ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) rt 2
          have k2 : (3 / 4 * b) ^ 2 ≤ (b + t - y) ^ 2 := pow_le_pow_left₀ (by linarith) zy 2
          have k3 : (y - A₀) * d ≤ 21 / 20 * y * d := mul_le_mul_of_nonneg_right (by linarith) d0
          nlinarith [sq_nonneg d]
  linarith

theorem error_lt {C' p E b y : ℝ} (p0 : 0 < p) (y0 : 0 < y) (b1 : 1 ≤ b) (h : 256 * C' * E < p) : 4 * C' / (p / 2) * E / y < b ^ 2 / (32 * y) := by
  have e : 4 * C' / (p / 2) * E / y = 256 * C' * E / p / (32 * y) := by field_simp; ring
  rw [e]
  gcongr
  exact ((div_lt_one p0).2 h).trans_le (one_le_pow₀ b1)

/-- **l. 12467–12473** -/
theorem gain_far {A₀ b y h c s : ℝ} (hh : h ∈ Icc (1 / 2 : ℝ) 1) (y0 : 0 < y) (hA : A₀ ≤ y / 4) (hc : b - b ^ 2 / (32 * y) ≤ c)
    (hs : y - s < b + (y - A₀ - b ^ 2 / (16 * y) + (1 - h) * y / 4) + b ^ 2 / (32 * y)) : A₀ < (1 - h) * y + h * (c + s) := by
  obtain ⟨h0, h1⟩ := hh
  have e3 : b ^ 2 / (16 * y) = b ^ 2 / (32 * y) + b ^ 2 / (32 * y) := by field_simp; ring
  have k1 : A₀ - (1 - h) * y / 4 < c + s := by rw [e3] at hs; linarith
  have k2 : h * (A₀ - (1 - h) * y / 4) < h * (c + s) := mul_lt_mul_of_pos_left k1 (by linarith)
  have k4 : h * y ≤ y := mul_le_of_le_one_left y0.le h1
  have k3 : 0 ≤ (1 - h) * (y - A₀ - h * y / 4) := mul_nonneg (by linarith) (by linarith)
  have k5 : (1 - h) * (y - A₀ - h * y / 4) = (1 - h) * y + h * (A₀ - (1 - h) * y / 4) - A₀ := by ring
  linarith

/-- **l. 12437–12473**: the positions `y ≥ b_*/2` at which the inequality (sc:crossfar) holds -/
theorem barrier_far {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hH : 0 < H₀) (P₀ : ℕ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ),
    TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j → ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 →
      τ ^ P₀ ≤ (orbit ν q₀ h j).meas.real (Ici A₀) → ∀ y : ℝ, b / 2 ≤ y → b - b ^ 2 / (32 * y) ≤ condMean unitCoeff (orbit ν q₀ h j) ν y →
        A₀ < mapT (orbit ν q₀ h j) ν h y := by
  have _ := hC
  obtain ⟨Cs, C', Cs0, C'0, t₁, t10, H⟩ := emp_outer (C := C) hc
  obtain ⟨C₁, c₁, C₁0, c₁0, I⟩ := iter_tail hc C
  obtain ⟨τ₀, τ₀0, hτ₀⟩ := exists_threshold ((ev_small (100 * H₀) one_pos).and ((ev_small 16 one_pos).and ((ev_exp (2 * C₁) c₁0 P₀).and (ev_exp (256 * C' + 1) (by norm_num : (0 : ℝ) < 1 / 8) P₀))))
  refine ⟨min t₁ τ₀, by positivity, fun τ τ0 hτ P q₀ ν M b T h hh j hj A₀ hA hmass y hy hcross => ?_⟩
  simp only [le_min_iff] at hτ
  obtain ⟨p1, p2, p3, p4⟩ := hτ₀ τ τ0 hτ.2
  have τ1 : τ ≤ 1 := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 / τ := ⟨_, rfl⟩
  have βτ : β * τ = 1 := by rw [hβ]; field_simp
  have β0 : 0 < β := by rw [hβ]; positivity
  have β1 : 16 ≤ β := by nlinarith
  have hb : β ^ 30 ≤ b := by have := T.size.1; rwa [← one_div_pow, ← hβ] at this
  have pw {m n : ℕ} (h : m ≤ n) : β ^ m ≤ β ^ n := pow_le_pow_right₀ (by linarith) h
  have b1 : β ≤ b := by have := pw (show 1 ≤ 30 by norm_num); rw [pow_one] at this; linarith
  have A1 : |A₀| ≤ b / 100 := by
    refine hA.trans ?_
    have e : H₀ / τ ^ 3 = H₀ * τ * β ^ 4 := by rw [hβ]; field_simp
    rw [e]
    have := pw (show 4 ≤ 30 by norm_num)
    nlinarith [pow_pos β0 4]
  have y0 : 0 < y := by linarith
  have hν : HasGaussianMoment ν.meas := hasGaussianMoment_of_le (by positivity) T.target
  obtain ⟨e1, e2⟩ := H τ τ0 hτ.1 q₀ ν b T.source hν (by linarith) T.top.2.1 h hh j hj
  set q := orbit ν q₀ h j with hq
  -- the mass between `A₀` and `y`
  have yβ : β ≤ τ * y := by
    have k1 : β ^ 2 * 8 ≤ b := by
      have := pw (show 3 ≤ 30 by norm_num)
      nlinarith [pow_pos β0 2]
    nlinarith
  have far : q.meas.real (Ioi y) ≤ τ ^ P₀ / 2 := by
    have k1 := I τ τ0 τ1 q₀ ν T.source T.target h ⟨by linarith [hh.1], hh.2⟩ j y (by linarith)
    have k2 : C₁ * Real.exp (-(c₁ * (τ * y) ^ 2)) ≤ C₁ * Real.exp (-(c₁ * β ^ 2)) := by gcongr
    rw [← hβ] at p3
    have k3 : q.meas.real (Ioi y) ≤ q.meas.real (Ici y) := measureReal_mono Ioi_subset_Ici_self
    linarith
  have hm : τ ^ P₀ / 2 ≤ q.meas.real (Icc A₀ y) := by
    have k1 : q.meas.real (Ici A₀) ≤ q.meas.real (Icc A₀ y) + q.meas.real (Ioi y) :=
      (measureReal_mono fun z (hz : z ∈ Ici A₀) => (le_or_gt z y).imp (fun h => ⟨hz, h⟩) id).trans (measureReal_union_le _ _)
    linarith
  have P0 : 0 < τ ^ P₀ := by positivity
  have S := self_mean_far q (ρ := Cs / τ * (1 - h) ^ j) hh C'0 (half_pos P0) (by linarith) hy A1 (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.2 hh.2) j)) e1 hm fun t ht => (e2 t ht).2
  -- the error is smaller than the gain
  have err : 4 * C' / (τ ^ P₀ / 2) * Real.exp (-(b ^ 2 / 8)) / y < b ^ 2 / (32 * y) := by
    have k1 : Real.exp (-(b ^ 2 / 8)) ≤ Real.exp (-(1 / 8 * β ^ 2)) := Real.exp_le_exp.2 (by nlinarith)
    rw [← hβ] at p4
    have k2 : 256 * C' * Real.exp (-(b ^ 2 / 8)) < τ ^ P₀ := by
      refine lt_of_le_of_lt ?_ p4
      have := Real.exp_pos (-(1 / 8 * β ^ 2))
      nlinarith
    exact error_lt P0 y0 (by linarith) k2
  obtain ⟨A3, A4⟩ := abs_le.1 A1
  have fin := gain_far hh y0 (by linarith : A₀ ≤ y / 4) hcross (S.trans_lt (add_lt_add_right err _))
  rw [mapT, mapH]; linarith

end RankData
end SGF
