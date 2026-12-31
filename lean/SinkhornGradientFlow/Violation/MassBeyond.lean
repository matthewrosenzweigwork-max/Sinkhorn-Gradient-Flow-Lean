module
public import SinkhornGradientFlow.Violation.GapRows

/-! # The mass to the right of the gap

Manuscript, Appendix B, lines 12544–12569. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 12545–12547**: `z = t + ζ y` stays below the threshold of (sc:sample-tail) -/
theorem level_below {y b t ξ₀ : ℝ} (hξ1 : ξ₀ ≤ 1 / 1000) (y0 : 0 < y) (hyb : y ≤ 4 * b) (ht : t ≤ y + y / 500) (hf : y < b / 2 ∨ t < b - b ^ 2 / (32 * y)) :
    t + y / 1000 ≤ (1 - ξ₀) * b := by
  have b0 : 0 < b := by linarith
  have k0 : ξ₀ * b ≤ 1 / 1000 * b := mul_le_mul_of_nonneg_right hξ1 b0.le
  rcases hf with h | h
  · linarith
  · have k1 : b / 128 ≤ b ^ 2 / (32 * y) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith

/-- the two exponentially small terms are at most a quarter of `P_+(z)`, l. 12562–12566 -/
theorem small_terms {C Cq τ y z T : ℝ} (hCq : Cq = Real.log 20004 + C) (hC : 0 < C) (τ0 : 0 < τ) (h1 : 320000 * C * τ < 1) (h2 : 80000 * Cq * τ < 1) (h3 : τ ≤ 1)
    (hy : 1 / τ ≤ y) (hz : 0 ≤ z) (hzy : z ≤ 2 * y) (hT : Real.exp (-(C * (1 + (τ * z) ^ 2))) ≤ T) : 5001 * Real.exp (-(y ^ 2 / 40000)) ≤ T / 4 := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have ty : 1 ≤ τ * y := by rwa [div_le_iff₀' τ0] at hy
  have y1 : 1 ≤ y := by nlinarith
  have k1 : Cq ≤ y ^ 2 / 80000 := by
    have a1 : 80000 * Cq * τ * y ≤ 1 * y := mul_le_mul_of_nonneg_right h2.le y0.le
    have a0 : 0 < Cq := by rw [hCq]; have := Real.log_pos (show (1 : ℝ) < 20004 by norm_num); linarith
    have a2 : 80000 * Cq * 1 ≤ 80000 * Cq * (τ * y) := mul_le_mul_of_nonneg_left ty (by positivity)
    nlinarith
  have k2 : C * (τ * z) ^ 2 ≤ y ^ 2 / 80000 := by
    have a1 : (τ * z) ^ 2 ≤ (τ * (2 * y)) ^ 2 := by gcongr
    have a2 : C * (τ * z) ^ 2 ≤ C * (τ * (2 * y)) ^ 2 := mul_le_mul_of_nonneg_left a1 hC.le
    have a3 : 320000 * C * τ ^ 2 ≤ 1 := by
      have : 320000 * C * τ * τ ≤ 1 * 1 := mul_le_mul h1.le h3 τ0.le zero_le_one
      nlinarith
    have a4 := mul_le_mul_of_nonneg_right a3 (sq_nonneg y)
    nlinarith
  have k3 : 20004 * Real.exp (-(y ^ 2 / 40000)) ≤ T := by
    refine le_trans ?_ hT
    rw [← Real.exp_log (show (0 : ℝ) < 20004 by norm_num), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [hCq] at k1; linarith)
  linarith

/-- the rows to the left of the gap give little mass to `[z, ∞)`, l. 12549–12561 -/
theorem left_rows {q ν : PTwo ℝ} {f g : ℝ → ℝ} (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {y l N : ℝ} (y0 : 0 < y) (hl : y / 10 ≤ l)
    (hN : 0 ≤ N) (hNy : 2 * N ≤ y / 4000) (hy : 1 / 2 ≤ q.meas.real (Iic y)) (h : ∫⁻ w, ENNReal.ofReal (-w) ∂ν.meas ≤ ENNReal.ofReal N)
    (t0 : 0 ≤ condMean unitCoeff q ν y) (ht : condMean unitCoeff q ν y ≤ y + y / 500) {x : ℝ} (hx : x ≤ y - l / 2) :
    (rowLaw unitCoeff ν g x).real (Ici (condMean unitCoeff q ν y + y / 1000)) ≤ 5000 * Real.exp (-(y ^ 2 / 40000)) := by
  have k0 := row_neg_le hd hν hy h
  set t := condMean unitCoeff q ν y with htd
  have w0 : 0 < t + y / 2000 := by linarith
  have k1 := row_low_mass hd hν w0 (by linarith : 0 ≤ 2 * N) k0
  have k2 := row_left hd hν (x := x) (y := y) (Δ := l / 2) (z := t + y / 1000) (w₀ := t + y / 2000) (by linarith) (by linarith) (by linarith)
  have k3 : 1 / 5000 ≤ (rowLaw unitCoeff ν g y).real (Iic (t + y / 2000)) := by
    refine le_trans ?_ k1
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ w0]
    linarith
  have k4 : Real.exp (-(l / 2 * (t + y / 1000 - (t + y / 2000)))) ≤ Real.exp (-(y ^ 2 / 40000)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : y / 10 * y ≤ l * y := mul_le_mul_of_nonneg_right hl y0.le
    nlinarith
  have k5 := (mul_le_mul_of_nonneg_left k3 (measureReal_nonneg (μ := rowLaw unitCoeff ν g x) (s := Ici (t + y / 1000)))).trans (k2.trans k4)
  linarith

/-- **l. 12544–12569**: the mass to the right of the gap; `t = 𝖢(y)`, `z = t + ζ y`, `ζ = 1/1000`. Only (gibbs) is used, with a discrete target law -/
theorem mass_beyond {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) (hH : 0 < H₀) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ,
      firstTime τ ≤ j → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → y ≤ 4 * b → (y < b / 2 ∨ condMean unitCoeff (orbit ν q₀ h j) ν y < b - b ^ 2 / (32 * y)) →
        ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 → mapT (orbit ν q₀ h j) ν h y ≤ A₀ → let q := orbit ν q₀ h j; let t := condMean unitCoeff q ν y
          t + y / 1000 ≤ (1 - ξ₀) * b ∧ P.meas.real (Ici (t + y / 1000)) / 4 ≤ q.meas.real (Ici (y + (t - A₀) / 2)) := by
  obtain ⟨C', t₁, C'0, t10, H⟩ := tail_gap (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz hξ hξ1 hH
  obtain ⟨R, R1, HR⟩ := half_mass hc C
  obtain ⟨Ct, Ct0, HT⟩ := target_tail_lower
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = 1 + C / c := ⟨_, rfl⟩
  have N10 : 0 < N₁ := by rw [hN₁]; positivity
  obtain ⟨Cq, hCq⟩ : ∃ Cq, Cq = Real.log 20004 + Ct := ⟨_, rfl⟩
  obtain ⟨τ₀, τ₀0, ev⟩ := exists_threshold ((ev_small 1 one_pos).and ((ev_small (1000 * H₀) one_pos).and ((ev_small (320000 * Ct) one_pos).and ((ev_small (80000 * Cq) one_pos).and
    (ev_small (1000 * C' + 8000 * N₁ + R + 20 * z₀) one_pos)))))
  refine ⟨min t₁ τ₀, by positivity, fun τ τ0 hτ U p P q₀ ν M b hU hP T h hh j hj y hy hyb hf A₀ hA hT => ?_⟩
  simp only [le_min_iff] at hτ
  obtain ⟨p1, p2, p3, p4, p5⟩ := ev τ τ0 hτ.2
  have τ1 : τ ≤ 1 := by linarith
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have A1 := abs_le.1 (level_small τ0 τ1 p2 hy hA)
  have hm := HR τ τ0 τ1 q₀ ν T.source T.target h ⟨by linarith [hh.1], hh.2⟩ j
  have hν : HasGaussianMoment ν.meas := hasGaussianMoment_of_le (by positivity) T.target
  have hG := H τ τ0 hτ.1 U p P q₀ ν M b hU hP T h hh j hj y hy hyb A₀ hA hT
  intro q t
  obtain ⟨g1, -, -, g4, g5⟩ := hG
  -- `y` exceeds all terms of order `1/τ`
  have y2 : 1 / τ ^ 2 ≤ y := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one τ0.le τ1 (by norm_num))) hy
  have y1 : 1 / τ ≤ y := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one τ0.le τ1 (by norm_num))) y2
  have big : (1000 * C' + 8000 * N₁ + R + 20 * z₀) / τ ≤ y := by
    refine le_trans ?_ y2
    rw [div_le_div_iff₀ τ0 (by positivity)]
    nlinarith
  have s1 : 1000 * (C' / τ) + 8000 * (N₁ / τ) + R / τ + 20 * (z₀ / τ) ≤ y := le_trans (le_of_eq (by ring)) big
  have q1 : 0 < C' / τ := by positivity
  have q2 : 0 < N₁ / τ := by positivity
  have q3 : 0 < R / τ := by positivity
  have q4 : 0 < z₀ / τ := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = t - A₀ := ⟨_, rfl⟩
  change y / 10 ≤ t - A₀ at g1
  change t - A₀ ≤ y + C' / τ at g4
  change q.meas.real (Icc (y - (t - A₀) / 2) (y + (t - A₀) / 2)) ≤ Real.exp (-(3 * (t - A₀) ^ 2 / 8)) at g5
  rw [← hl] at g1 g4 g5 ⊢
  have t1 : t ≤ y + y / 500 := by linarith
  have t0 : 0 ≤ t := by linarith
  have h1 := level_below hξ1 y0 hyb t1 hf
  refine ⟨h1, ?_⟩
  have h0 : z₀ ≤ τ * (t + y / 1000) := by
    rw [← div_le_iff₀' τ0]; linarith
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff q ν
  have hy2 : 1 / 2 ≤ q.meas.real (Iic y) := hm.trans (measureReal_mono fun x (hx : x ∈ Icc (-(R / τ)) (R / τ)) => hx.2.trans (by linarith))
  have hneg := target_neg hc hC τ0 T.target
  rw [← hN₁] at hneg
  have rows : ∀ x ≤ y - l / 2, (rowLaw unitCoeff ν g x).real (Ici (t + y / 1000)) ≤ 5000 * Real.exp (-(y ^ 2 / 40000)) := fun x hx =>
    left_rows hd hν y0 g1 q2.le (by linarith) hy2 hneg t0 t1 hx
  have k := mass_split hd hν (measurableSet_Ici (a := t + y / 1000)) (y := y) (Δ := l / 2) (by positivity) rows
  have k1 : Real.exp (-(3 * l ^ 2 / 8)) ≤ Real.exp (-(y ^ 2 / 40000)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : (y / 10) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) g1 2
    nlinarith [sq_nonneg y]
  have k2 := small_terms hCq Ct0 τ0 p3 p4 τ1 y1 (z := t + y / 1000) (by linarith) (by linarith) (HT U p P τ _ hU τ0 hP (by linarith))
  have k3 := (T.tail (t + y / 1000) h0 h1).1
  linarith

end RankData
end SGF
