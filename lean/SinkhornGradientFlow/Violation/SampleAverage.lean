module
public import SinkhornGradientFlow.Violation.TailTools
public import SinkhornGradientFlow.Violation.TargetTail

/-! # Averages of the positions over events of small probability

Manuscript, Appendix B, lines 12475–12507: (sc:sampleavg). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem target_tail_log : ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ z : ℝ), IsRankTarget U p → 0 < τ → IsRescaled τ p P → 0 ≤ z →
    0 < P.meas.real (Ici z) ∧ ∀ C' : ℝ, 0 < C' → Real.log (C' / (P.meas.real (Ici z) / 4)) ≤ Real.log (4 * C') + C * (1 + (τ * z) ^ 2) := by
  obtain ⟨C, C0, H⟩ := target_tail_lower
  refine ⟨C, C0, fun U p P τ z hU τ0 hP hz => ?_⟩
  have h := H U p P τ z hU τ0 hP hz
  have h0 : 0 < P.meas.real (Ici z) := (Real.exp_pos _).trans_le h
  refine ⟨h0, fun C' C'0 => ?_⟩
  have h1 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h1
  rw [show C' / (P.meas.real (Ici z) / 4) = 4 * C' / P.meas.real (Ici z) by field_simp, Real.log_div (by positivity) h0.ne']
  linarith

/-- the excess of the target, from the second bound in (sc:sample-tail) -/
theorem exc_target {ν : PTwo ℝ} {z X : ℝ} (h : ∫ t, max (t - z) 0 ∂ν.meas ≤ X) : exc ν.meas z ≤ ENNReal.ofReal X := by
  have i0 : Integrable (fun x : ℝ => x) ν.meas := (ν.memLp_id.integrable one_le_two)
  have i1 : Integrable (fun x : ℝ => max (x - z) 0) ν.meas := (i0.sub (integrable_const z)).sup (integrable_zero ℝ ℝ ν.meas)
  have e : exc ν.meas z = ∫⁻ x, ENNReal.ofReal (max (x - z) 0) ∂ν.meas := by simp only [exc, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  rw [e, ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal h

/-- **l. 12495–12505**: a level `A` over which `q_j` has the excess at most `D u`, `u = P_+(z)/4` -/
theorem excess_sample {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ C' : ℝ, 1 ≤ C' ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ (P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), TailEvent c C z₀ ξ₀ τ P q₀ ν M b →
    ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ (j : ℕ) (z : ℝ), 0 ≤ z → z₀ ≤ τ * z → z ≤ (1 - ξ₀) * b → ∀ u : ℝ, 0 < u → u = P.meas.real (Ici z) / 4 →
      ∃ A D : ℝ, 0 ≤ D ∧ exc (orbit ν q₀ h j).meas A ≤ ENNReal.ofReal (D * u) ∧ A + D ≤ z + C' / τ + C' * (1 + (1 - h) ^ j / τ) * √(Real.log (C' / u)) := by
  obtain ⟨K, K0, hK⟩ := exists_exc_selfDisp
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 + 1 / c := ⟨_, rfl⟩
  have i0 : 0 < 1 / c := by positivity
  have κ1 : 1 ≤ κ := by rw [hκ]; linarith
  have cκ : c * κ = c + 1 := by rw [hκ]; field_simp
  have cκ2 : 1 ≤ c * κ ^ 2 := by nlinarith
  refine ⟨5 * C + K + κ + 3, by linarith, fun τ τ0 τ1 P q₀ ν M b T h hh j z hz h0 h1 u u0 hu => ?_⟩
  have u1 : u ≤ 1 := by rw [hu]; linarith [measureReal_le_one (μ := P.meas) (s := Ici z)]
  have l3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have lu : 1 ≤ Real.log (3 / u) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ u0]
    nlinarith [Real.exp_pos 1]
  obtain ⟨L, hL⟩ : ∃ L, L = √(Real.log (3 / u)) := ⟨_, rfl⟩
  have L2 : L ^ 2 = Real.log (3 / u) := by rw [hL]; exact Real.sq_sqrt (by linarith)
  have L1 : 1 ≤ L := by rw [hL]; exact Real.one_le_sqrt.2 lu
  have eL : Real.exp (-L ^ 2) = u / 3 := by rw [L2, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have LC : L ≤ √(Real.log ((5 * C + K + κ + 3) / u)) := by
    rw [hL]; exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by gcongr; linarith))
  have a0 : 0 ≤ 1 - h := sub_nonneg.2 hh.2
  obtain ⟨l, hl⟩ : ∃ l, l = (1 - h) ^ j := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have l1 : l ≤ 1 := by rw [hl]; exact pow_le_one₀ a0 (by linarith [hh.1])
  have hν : HasGaussianMoment ν.meas := hasGaussianMoment_of_le (by positivity) T.target
  have E := exc_orbit hK hν q₀ (h := h) ⟨by linarith [hh.1], hh.2⟩ (κ * L / τ) z (r := L) (by linarith) j
  rw [← hl] at E ⊢
  have g1 : exc q₀.meas (κ * L / τ) ≤ ENNReal.ofReal (C / τ * u) := by
    refine (exc_gauss (a := c * τ ^ 2) (by positivity) (by positivity) T.source).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : c * τ ^ 2 * (κ * L / τ) ^ 2 = c * κ ^ 2 * L ^ 2 := by field_simp
    have e2 : 2 * (c * τ ^ 2) * (κ * L / τ) = 2 * (c * κ) * τ * L := by field_simp
    have k1 : Real.exp (-(c * κ ^ 2 * L ^ 2)) ≤ u := by
      refine (Real.exp_le_exp.2 (show -(c * κ ^ 2 * L ^ 2) ≤ -L ^ 2 by nlinarith [sq_nonneg L])).trans ?_
      rw [eL]; linarith
    rw [e1, e2, cκ, max_eq_left hC.le, div_le_iff₀ (by positivity)]
    calc C * Real.exp (-(c * κ ^ 2 * L ^ 2)) ≤ C * u * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left k1 hC.le
      _ ≤ C * u * (2 * (c + 1) * L) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by field_simp
  have g2 : exc ν.meas z ≤ ENNReal.ofReal (4 * C / τ * u) := by
    refine exc_target ((T.tail z h0 h1).2.trans (le_of_eq ?_))
    rw [hu]; field_simp
  have g3 : K * Real.exp (-L ^ 2) / L ≤ K / τ * u := by
    rw [eL, div_le_iff₀ (by linarith)]
    have k1 : 1 ≤ L / τ := (one_le_div τ0).2 (τ1.trans L1)
    calc K * (u / 3) ≤ K * u * 1 := by nlinarith [mul_pos K0 u0]
      _ ≤ K * u * (L / τ) := mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = _ := by ring
  refine ⟨_, (5 * C + K) / τ, by positivity, E.trans ?_, ?_⟩
  · calc _ ≤ 1 * ENNReal.ofReal (C / τ * u) + 1 * (ENNReal.ofReal (4 * C / τ * u) + ENNReal.ofReal (K / τ * u)) := by
          gcongr
          · exact ENNReal.ofReal_le_one.2 l1
          · exact ENNReal.ofReal_le_one.2 (by linarith)
      _ = _ := by
          rw [one_mul, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · obtain ⟨S, hS⟩ : ∃ S, S = √(Real.log ((5 * C + K + κ + 3) / u)) := ⟨_, rfl⟩
    rw [← hS] at LC ⊢
    have S0 : 0 ≤ S := by linarith
    have k1 : (1 - l) * (z + L) ≤ z + L := mul_le_of_le_one_left (by linarith) (by linarith)
    have k2 : l * (κ * L / τ) ≤ l * (κ * S / τ) := by gcongr
    have k3 : (5 * C + K) / τ ≤ (5 * C + K + κ + 3) / τ := div_le_div_of_nonneg_right (by linarith) τ0.le
    have k4 : (5 * C + K + κ + 3) * (1 + l / τ) * S = (5 * C + K + κ + 3) * S + l * ((5 * C + K + κ + 3) * S / τ) := by ring
    have k5 : l * (κ * S / τ) ≤ l * ((5 * C + K + κ + 3) * S / τ) := by gcongr; linarith
    have k6 : 1 * S ≤ (5 * C + K + κ + 3) * S := mul_le_mul_of_nonneg_right (by linarith) S0
    rw [k4]; linarith

/-- the average over an event from the excess -/
theorem average_le_of_exc {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {q : PTwo ℝ} {Z : Ω → ℝ} (hZ : HasLaw Z q.meas Pr) {E : Set Ω}
    {A D u : ℝ} (u0 : 0 < u) (hu : Pr.real E = u) (D0 : 0 ≤ D) (h : exc q.meas A ≤ ENNReal.ofReal (D * u)) : (Pr.real E)⁻¹ * ∫ w in E, Z w ∂Pr ≤ A + D := by
  have i0 : Integrable (fun x : ℝ => x) q.meas := q.memLp_id.integrable one_le_two
  have i1 : Integrable (fun x : ℝ => max (x - A) 0) q.meas := (i0.sub (integrable_const A)).sup (integrable_zero ℝ ℝ q.meas)
  have mZ := hZ.aemeasurable
  have j0 : Integrable Z Pr := by
    have := i0; rw [← hZ.map_eq] at this
    exact this.comp_aemeasurable mZ
  have j1 : Integrable (fun w => max (Z w - A) 0) Pr := (j0.sub (integrable_const A)).sup (integrable_zero _ ℝ Pr)
  have k1 : ∫ w in E, Z w ∂Pr ≤ ∫ w in E, (A + max (Z w - A) 0) ∂Pr := by
    refine setIntegral_mono j0.integrableOn ((integrable_const A).add j1).integrableOn fun w => ?_
    have := le_max_left (Z w - A) 0
    simp only; linarith
  have k2 : ∫ w in E, max (Z w - A) 0 ∂Pr ≤ D * u := by
    refine (setIntegral_le_integral j1 (ae_of_all _ fun w => le_max_right _ _)).trans ?_
    have e : ∫ w, max (Z w - A) 0 ∂Pr = ∫ x, max (x - A) 0 ∂q.meas := by
      rw [← hZ.map_eq, integral_map mZ (by fun_prop)]
    have e' : exc q.meas A = ENNReal.ofReal (∫ x, max (x - A) 0 ∂q.meas) := by
      rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => le_max_right _ _)]
      simp only [exc, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
    rw [e]
    rw [e'] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  rw [integral_add (integrable_const A).integrableOn j1.integrableOn, setIntegral_const, hu, smul_eq_mul] at k1
  rw [hu, inv_mul_le_iff₀ u0]
  linarith

/-- **the last equality in (sc:sampleavg)**: `A + D ≤ (1+δ) z` for `j ≥ J_τ` and `z ≳ R_τ` -/
theorem excess_late (C' z₀ : ℝ) (hC' : 1 ≤ C') (hz : 0 < z₀) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ (j : ℕ) (z : ℝ), z₀ ≤ τ * z → firstTime τ ≤ j → κ / τ ^ 10 ≤ z →
      z + C' / τ + C' * (1 + (1 - h) ^ j / τ) * √(Real.log (C' / (P.meas.real (Ici z) / 4))) ≤ (1 + δ) * z := by
  obtain ⟨Ct, Ct0, H⟩ := target_tail_log
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = Real.log (4 * C') + Ct := ⟨_, rfl⟩
  have l4 : 0 ≤ Real.log (4 * C') := Real.log_nonneg (by linarith)
  have C₃0 : 0 < C₃ := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = C' + 2 * C' * √C₃ := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; have := Real.sqrt_nonneg C₃; positivity
  obtain ⟨τ₀, τ₀0, ev⟩ := exists_threshold ((ev_small 1 one_pos).and ((ev_small (2 * B) hδ).and (ev_small (2 * B) (mul_pos hδ hκ))))
  refine ⟨min τ₀ 1, by positivity, min_le_right _ _, fun τ τ0 hτ U p P hU hP h hh j z h0 hj hz' => ?_⟩
  obtain ⟨-, p2, p3⟩ := ev τ τ0 (hτ.trans (min_le_left _ _))
  have τ1 : τ ≤ 1 := hτ.trans (min_le_right _ _)
  have z0 : 0 < z := pos_of_mul_pos_right (hz.trans_le h0) τ0.le
  have k0 := (H U p P τ z hU τ0 hP z0.le).2 C' (by linarith)
  -- the logarithm
  have w0 : 0 < τ * z := by positivity
  have k1 : √(Real.log (C' / (P.meas.real (Ici z) / 4))) ≤ √C₃ * (1 + τ * z) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, k0.trans ?_⟩
    rw [show (√C₃ * (1 + τ * z)) ^ 2 = C₃ * (1 + τ * z) ^ 2 by rw [mul_pow, Real.sq_sqrt C₃0.le], hC₃]
    nlinarith [mul_nonneg l4 (sq_nonneg (τ * z)), mul_nonneg l4 w0.le, mul_pos Ct0 w0]
  have k2 : (1 - h) ^ j / τ ≤ 1 := by
    rw [div_le_one τ0]
    refine (pow_firstTime τ0 hh hj).trans ?_
    have : 2 * τ ^ 2 * (1 - h) ≤ 2 * τ ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hh.1]) (by positivity)
    nlinarith
  have k3 : C' * (1 + (1 - h) ^ j / τ) * √(Real.log (C' / (P.meas.real (Ici z) / 4))) ≤ C' * 2 * (√C₃ * (1 + τ * z)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) k1 (Real.sqrt_nonneg _) (by positivity)
  have s0 := Real.sqrt_nonneg C₃
  have k4 : C' / τ + C' * 2 * √C₃ ≤ B / τ := by
    rw [hB, add_div]
    refine add_le_add le_rfl ?_
    rw [le_div_iff₀ τ0]
    have : C' * 2 * √C₃ * τ ≤ C' * 2 * √C₃ * 1 := mul_le_mul_of_nonneg_left τ1 (by positivity)
    linarith
  have k5 : B / τ ≤ δ * z / 2 := by
    have t10 : τ ^ 10 ≤ τ ^ 2 := pow_le_pow_of_le_one τ0.le τ1 (by norm_num)
    have k6 : κ / τ ^ 2 ≤ z := le_trans (div_le_div_of_nonneg_left hκ.le (by positivity) t10) hz'
    refine le_trans ?_ (by have := mul_le_mul_of_nonneg_left k6 hδ.le; linarith : δ * (κ / τ ^ 2) / 2 ≤ δ * z / 2)
    rw [show δ * (κ / τ ^ 2) / 2 = δ * κ / (2 * τ) / τ by field_simp]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    linarith
  have k7 : C' * 2 * √C₃ * (τ * z) ≤ δ * z / 2 := by
    have : C' * 2 * √C₃ * τ ≤ δ / 2 := by
      have : C' * 2 * √C₃ * τ ≤ B * τ := mul_le_mul_of_nonneg_right (by rw [hB]; linarith) τ0.le
      linarith
    nlinarith
  linarith

/-- **l. 12475–12507, (sc:sampleavg)**: `E` is any event of probability `u = P_+(z)/4` for a random position with law `q_j`. The first clause is for every time, the
second one for `j ≥ J_τ` -/
theorem sample_average {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) : ∃ C' : ℝ, 1 ≤ C' ∧ ∀ δ > 0, ∀ κ > 0, ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ →
    τ ≤ τ₀ → ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b →
      ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ (j : ℕ) (z : ℝ), z₀ ≤ τ * z → z ≤ (1 - ξ₀) * b → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Z : Ω → ℝ),
        HasLaw Z (orbit ν q₀ h j).meas Pr → ∀ E : Set Ω, MeasurableSet E → Pr.real E = P.meas.real (Ici z) / 4 →
          (Pr.real E)⁻¹ * ∫ w in E, Z w ∂Pr ≤ z + C' / τ + C' * (1 + (1 - h) ^ j / τ) * √(Real.log (C' / Pr.real E)) ∧
          (firstTime τ ≤ j → κ / τ ^ 10 ≤ z → (Pr.real E)⁻¹ * ∫ w in E, Z w ∂Pr ≤ (1 + δ) * z) := by
  obtain ⟨C', C'1, H⟩ := excess_sample (z₀ := z₀) (ξ₀ := ξ₀) hc hC
  have _ := hξ
  refine ⟨C', C'1, fun δ hδ κ hκ => ?_⟩
  obtain ⟨τ₀, τ₀0, τ₀1, L⟩ := excess_late C' z₀ C'1 hz hδ hκ
  obtain ⟨Ct, -, Ht⟩ := target_tail_log
  refine ⟨τ₀, τ₀0, fun τ τ0 hτ U p P q₀ ν M b hU hP T h hh j z h0 h1 Ω _ Pr _ Z hZ E _ hE => ?_⟩
  have z0 : 0 < z := pos_of_mul_pos_right (hz.trans_le h0) τ0.le
  have u0 : 0 < P.meas.real (Ici z) / 4 := by have := (Ht U p P τ z hU τ0 hP z0.le).1; positivity
  obtain ⟨A, D, D0, e1, e2⟩ := H τ τ0 (hτ.trans τ₀1) P q₀ ν M b T h hh j z z0.le h0 h1 _ u0 rfl
  have k := average_le_of_exc hZ u0 hE D0 e1
  refine ⟨by rw [hE] at k ⊢; exact k.trans e2, fun hj hz' => k.trans (e2.trans (L τ τ0 hτ U p P hU hP h hh j z h0 hj hz'))⟩

/-- the use of (sc:sampleavg) in l. 12510 and 12570: a level with mass `u` beyond it is at most `(1+δ) z` -/
theorem level_le {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
      ∀ z : ℝ, z₀ ≤ τ * z → z ≤ (1 - ξ₀) * b → κ / τ ^ 10 ≤ z → ∀ x : ℝ, P.meas.real (Ici z) / 4 ≤ (orbit ν q₀ h j).meas.real (Ici x) → x ≤ (1 + δ) * z := by
  obtain ⟨C', C'1, H⟩ := excess_sample (z₀ := z₀) (ξ₀ := ξ₀) hc hC
  obtain ⟨τ₀, τ₀0, τ₀1, L⟩ := excess_late C' z₀ C'1 hz hδ hκ
  obtain ⟨Ct, -, Ht⟩ := target_tail_log
  refine ⟨τ₀, τ₀0, fun τ τ0 hτ U p P q₀ ν M b hU hP T h hh j hj z h0 h1 hz' x hx => ?_⟩
  have z0 : 0 < z := pos_of_mul_pos_right (hz.trans_le h0) τ0.le
  have u0 : 0 < P.meas.real (Ici z) / 4 := by have := (Ht U p P τ z hU τ0 hP z0.le).1; positivity
  obtain ⟨A, D, D0, e1, e2⟩ := H τ τ0 (hτ.trans τ₀1) P q₀ ν M b T h hh j z z0.le h0 h1 _ u0 rfl
  refine le_trans ?_ (e2.trans (L τ τ0 hτ U p P hU hP h hh j z h0 hj hz'))
  rcases le_total x A with hxA | hxA
  · linarith
  rcases hxA.eq_or_lt with hxA | hxA
  · linarith
  have k := real_tail_le (d := x - A) (sub_pos.2 hxA) (by positivity) e1
  rw [add_sub_cancel, le_div_iff₀ (sub_pos.2 hxA)] at k
  have k2 := (mul_le_mul_of_nonneg_right hx (sub_pos.2 hxA).le).trans k
  have k3 : x - A ≤ D := le_of_mul_le_mul_right (by linarith) u0
  linarith

end RankData
end SGF
