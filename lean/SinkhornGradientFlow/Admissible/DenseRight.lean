module
public import SinkhornGradientFlow.Admissible.Cross
public import SinkhornGradientFlow.Scales.QuantileOrders
public import SinkhornGradientFlow.DefsB.Rest4

/-! # A lower bound of the mass next to a position with a large cross mean

Manuscript, Appendix B, lines 13740–13788: (sc:denseright), its reflection, and (sc:interior-tail). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the quantile function of the target near an interior rank; from (sc:level) and (sc:localp) -/
theorem interior_increment {α : ℝ} (hα : 0 < α) : ∃ C κ : ℝ, 1 ≤ C ∧ 0 < κ ∧ κ ≤ α / 2 ∧ ∀ᶠ S in big, ∀ s, S.Interior α s → ∀ t, |t - s| ≤ κ * S.mu s →
    t ∈ Ioo (0 : ℝ) 1 ∧ S.Interior (α / C) t ∧ S.Near 1 s t ∧ |S.P.meas.quantile t - S.P.meas.quantile s| ≤ C * (|t - s| / S.mu s) * S.L s := by
  have c1 := one_le_cellConst
  set M := (cellConst ^ (1 + 1)) ^ 2 with hM
  have M1 : 1 ≤ M := one_le_pow₀ (one_le_pow₀ c1)
  obtain ⟨A, hA, N₁, h1⟩ := exists_level (α := α / (2 * M)) (by positivity)
  set C := 2 * M + A * (cellConst ^ (1 + 1)) ^ 3 with hC
  have hC0 : 0 ≤ A * (cellConst ^ (1 + 1)) ^ 3 := by positivity
  have hC1 : 1 ≤ C := by linarith
  refine ⟨C, min (α / 2) (2 * cellConst ^ 3)⁻¹, hC1, by positivity, min_le_left _ _, ?_⟩
  filter_upwards [big_cells, eventually_of_large ⟨N₁, h1⟩] with S hc h1 s hi t ht
  obtain ⟨hS, hc⟩ := hc
  have ms := hS.mu_pos s
  have ht0 := hS.tau_pos
  have q0 := hS.third_pos s
  have n0 := hS.n_pos
  have i1 := hi.trans (min_le_left _ _)
  have i2 := hi.trans (min_le_right _ _)
  have p1 : 0 < α * S.mu s := by positivity
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have key (u : ℝ) (hu : |u - s| ≤ min (α / 2) (2 * cellConst ^ 3)⁻¹ * S.mu s) : u ∈ Ioo (0 : ℝ) 1 ∧ S.Interior (α / (2 * M)) u ∧ S.Near 1 s u := by
    have k1 := abs_le.1 (hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ms.le))
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have n1 := hc.near_of_small hS (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hu') (min_le_right _ _) hu
    refine ⟨hu', ?_, n1⟩
    have k2 : S.mu u ≤ M * S.mu s := hc.near_mu hS n1.symm
    have k3 : α / (2 * M) * S.mu u ≤ α / 2 * S.mu s := by
      calc _ ≤ α / (2 * M) * (M * S.mu s) := by gcongr
        _ = _ := by field_simp
    rw [Interior]
    exact k3.trans (le_min (by linarith) (by linarith))
  obtain ⟨k1, k2, k3⟩ := key t ht
  refine ⟨k1, ?_, k3, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (hS.mu_pos t).le) k2
    gcongr; linarith
  · rw [hS.quantile_P k1.1 k1.2, hS.quantile_P hs.1 hs.2, ← sub_div, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    have d (u : ℝ) (hu : u ∈ segment ℝ s t) : HasDerivWithinAt S.p.meas.quantile (lineDensity S.U (S.p.meas.quantile u))⁻¹ (segment ℝ s t) u ∧
        ‖(lineDensity S.U (S.p.meas.quantile u))⁻¹‖ ≤ A * (cellConst ^ (1 + 1)) ^ 3 / S.third s ^ 3 := by
      have hu' : |u - s| ≤ |t - s| := by
        rw [segment_eq_uIcc] at hu; exact abs_sub_left_of_mem_uIcc hu
      obtain ⟨a1, a2, a3⟩ := key u (hu'.trans ht)
      refine ⟨(hS.target.hasDerivAt_quantile a1).hasDerivWithinAt, ?_⟩
      have a4 := (h1 u a1 a2).2
      have dp := hS.target.density_pos (S.p.meas.quantile u)
      rw [Real.norm_of_nonneg (inv_pos.2 dp).le, inv_le_comm₀ dp (by positivity), inv_div, div_le_iff₀ (by positivity)]
      calc S.third s ^ 3 ≤ (cellConst ^ (1 + 1) * S.third u) ^ 3 := by gcongr; exact (hc.near_cells hS a3).1
        _ = (cellConst ^ (1 + 1)) ^ 3 * S.third u ^ 3 := by ring
        _ ≤ (cellConst ^ (1 + 1)) ^ 3 * (A * lineDensity S.U (S.p.meas.quantile u)) := by gcongr
        _ = _ := by ring
    have := (convex_segment s t).norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu => (d u hu).1) (fun u hu => (d u hu).2)
      (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine this.trans ?_
    have e : C * (|t - s| / S.mu s) * S.L s * S.τ = C / S.third s ^ 3 * |t - s| := by
      have e1 := hS.mu_eq_len s
      have l0 := hc.len_pos hS s
      rw [mul_assoc, mul_comm (S.L s), ← hS.len_eq, e1]; field_simp
    rw [e]
    gcongr
    linarith

/-- **(sc:denseright)** for the true target -/
theorem dense_right_population {α : ℝ} (hα : 0 < α) : ∃ η κ D₀ : ℝ, 0 < η ∧ 0 < κ ∧ 0 < D₀ ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (x s : ℝ), IsRank q.meas x s →
    S.Interior α s → S.A s - η * S.L s ≤ condMean unitCoeff q S.P x → κ * S.mu s ≤ q.meas.real (Iic (x + D₀ / S.L s)) - s := by
  obtain ⟨I, hI, N₁, h1⟩ := interior_means hα
  obtain ⟨C, κ₁, hC, hκ₁, hκα, h2⟩ := interior_increment hα
  set η := I⁻¹ / 4 with hη
  have η0 : 0 < η := by positivity
  set κ := min κ₁ (η / C) with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨B, hB, h3⟩ := cross_general 1 κ0
  have B0 : 0 < B := by linarith
  have hBη : 0 < B / η := by positivity
  refine ⟨η, κ, B + B / η, η0, κ0, by positivity, ?_⟩
  filter_upwards [big_valid, eventually_of_large ⟨N₁, h1⟩, h2, h3] with S hS h1 h2 h3 q x s hx hi hA
  have ms := hS.mu_pos s
  have l0 := hS.L_pos s
  by_contra hne
  obtain ⟨⟨a1, -⟩, -⟩ := h1 s hi
  have p : 0 < κ * S.mu s := by positivity
  obtain ⟨m1, -, n1, a2⟩ := h2 s hi (s + κ * S.mu s) (by rw [add_sub_cancel_left, abs_of_pos p]; gcongr; exact min_le_left _ _)
  rw [add_sub_cancel_left, abs_of_pos p, mul_div_cancel_right₀ _ ms.ne'] at a2
  have a3 : C * κ ≤ η := by
    calc _ ≤ C * (η / C) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have a4 := (le_abs_self _).trans (a2.trans (mul_le_mul_of_nonneg_right a3 l0.le))
  have e : (B + B / η) / S.L s * S.L s = B + B / η := by field_simp
  have b := h3 q x s ((B + B / η) / S.L s) (κ * S.mu s) hx n1 le_rfl m1.2.le (by rw [e]; linarith) (by linarith)
  have b2 : rankMean S.P.meas s (s + κ * S.mu s) ≤ S.P.meas.quantile (s + κ * S.mu s) := rankMean_le_quantile S.P hx.mem.1 (by linarith) m1.2
  have b3 : B / ((B + B / η) / S.L s * √((B + B / η) / S.L s * S.L s)) ≤ η * S.L s := by
    rw [e]
    have k1 : 1 ≤ √(B + B / η) := Real.one_le_sqrt.2 (by linarith)
    rw [div_le_iff₀ (by positivity)]
    calc B = η * (B / η) * 1 := by field_simp
      _ ≤ η * (B + B / η) * √(B + B / η) := by gcongr; linarith
      _ = _ := by field_simp
  have b4 : I⁻¹ * S.L s = 4 * (η * S.L s) := by rw [hη]; ring
  have : 0 < η * S.L s := by positivity
  linarith

/-- **(sc:denseright)** with its reflection, for the true target -/
theorem dense_sides {α : ℝ} (hα : 0 < α) : ∃ η κ D₀ : ℝ, 0 < η ∧ 0 < κ ∧ 0 < D₀ ∧ ∀ᶠ S in big, ∀ (q : PTwo ℝ) (x s : ℝ), IsRank q.meas x s →
    S.Interior α s → (S.A s - η * S.L s ≤ condMean unitCoeff q S.P x → κ * S.mu s ≤ q.meas.real (Iic (x + D₀ / S.L s)) - s) ∧
      (condMean unitCoeff q S.P x ≤ S.Am s + η * S.L s → κ * S.mu s ≤ s - q.meas.real (Iio (x - D₀ / S.L s))) := by
  obtain ⟨η, κ, D₀, h1, h2, h3, h⟩ := dense_right_population hα
  refine ⟨η, κ, D₀, h1, h2, h3, ?_⟩
  filter_upwards [h, big_valid, big_reflect h] with S h hS hr q x s hx hi
  refine ⟨h q x s hx hi, fun hs => ?_⟩
  obtain ⟨S', hS', h'⟩ := hS.exists_reflection
  have hP := hS.target.isStronglyLogConcave hS.tau_pos hS.rescaled
  have ht := hS.tau_pos
  have ms := hS.mu_pos s
  have p : 0 < α * S.mu s := by positivity
  have i1 := hi.trans (min_le_left _ _)
  have i2 := hi.trans (min_le_right _ _)
  have := hr S' hS' h' (negLaw q) (-x) (1 - s) hx.neg (hi.neg hS hS' h') (by
    rw [h'.P_eq, condMean_neg (.inl (hP.hasGaussianMoment (by positivity))), hS.A_neg hS' h' ⟨by linarith, by linarith⟩, hS.L_neg hS' h', sub_sub_cancel]
    linarith)
  rw [hS.L_neg hS' h', hS.mu_neg hS' h', sub_sub_cancel, show -x + D₀ / S.L s = -(x - D₀ / S.L s) by ring, negLaw_Iic] at this
  linarith

/-- the mass of the positions at distance at least `r` under a Gaussian moment bound -/
theorem tail_of_moment {a C : ℝ} (ha : 0 < a) {q : Measure ℝ} [IsProbabilityMeasure q] (h : GaussianMomentLE a C q) {r : ℝ} (hr : 0 ≤ r) :
    q.real {z | r ≤ |z|} ≤ max C 0 * Real.exp (-(a * r ^ 2)) := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have h1 : ENNReal.ofReal (Real.exp (a * r ^ 2)) * q {z | r ≤ |z|} ≤ ENNReal.ofReal C := by
    refine le_trans ?_ h
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (measurableSet_le measurable_const _root_.measurable_abs) fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
      (setLIntegral_le_lintegral _ _)
    have : r ≤ ‖z‖ := hz
    gcongr
  calc _ = ENNReal.ofReal (Real.exp (-(a * r ^ 2))) * (ENNReal.ofReal (Real.exp (a * r ^ 2)) * q {z | r ≤ |z|}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ ENNReal.ofReal (Real.exp (-(a * r ^ 2))) * ENNReal.ofReal C := mul_le_mul_right h1 _
    _ = ENNReal.ofReal (Real.exp (-(a * r ^ 2))) * ENNReal.ofReal (max C 0) := by simp [ENNReal.ofReal_max]
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- **(sc:interior-tail)**, lines 13782–13788: the ranks of the positions beyond `R_τ/2`, `R_τ = τ^{-10}`, and the ranks interior at level `α` -/
theorem interior_tail {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ ϑ > 0, ∀ᶠ S in big, ∀ q : PTwo ℝ, GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas → ∀ x s, IsRank q.meas x s → 1 / S.τ ^ 10 / 2 ≤ |x| →
      min s (1 - s) ≤ q.meas.real {z | 1 / S.τ ^ 10 / 2 ≤ |z|} ∧
      q.meas.real {z | 1 / S.τ ^ 10 / 2 ≤ |z|} ≤ C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ∧
      C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ≤ ϑ * S.τ ^ 3 ∧
      c * (S.n : ℝ) ^ (-3 : ℤ) ≤ S.mu s ∧ S.τ ^ 3 ≤ (S.n : ℝ) ^ (-3 : ℤ)) ∧
    ∀ α > 0, ∀ᶠ S in big, ∀ q : PTwo ℝ, GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas → ∀ x s, IsRank q.meas x s → S.Interior α s →
      |x| < 1 / S.τ ^ 10 / 2 := by
  have c1 := one_le_cellConst
  set c := min (a₀ / 4) (cellConst ^ 2)⁻¹ with hc
  have c0 : 0 < c := by positivity
  set C := max C₀ 0 + 1 with hC
  have C0 : 0 < C := by positivity
  have first : ∀ ϑ > 0, ∀ᶠ S in big, ∀ q : PTwo ℝ, GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas → ∀ x s, IsRank q.meas x s → 1 / S.τ ^ 10 / 2 ≤ |x| →
      min s (1 - s) ≤ q.meas.real {z | 1 / S.τ ^ 10 / 2 ≤ |z|} ∧
      q.meas.real {z | 1 / S.τ ^ 10 / 2 ≤ |z|} ≤ C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ∧
      C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ≤ ϑ * S.τ ^ 3 ∧
      c * (S.n : ℝ) ^ (-3 : ℤ) ≤ S.mu s ∧ S.τ ^ 3 ≤ (S.n : ℝ) ^ (-3 : ℤ) := by
    intro ϑ hϑ
    have lim : Tendsto (fun u : ℝ => C * (u ^ 3 * Real.exp (-(c * u)))) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (tendsto_id.const_mul_atTop c0)
      have e := (this.const_mul (C * c⁻¹ ^ 3))
      rw [mul_zero] at e
      refine e.congr fun u => ?_
      simp only [Function.comp, id]
      rw [mul_pow]; field_simp
    filter_upwards [big_cells, tendsto_inv_tau.eventually (lim.eventually (gt_mem_nhds hϑ)), tendsto_inv_tau.eventually_ge_atTop 1, tendsto_K.eventually_ge_atTop 1]
      with S hS hl hu hK q hq x s hx hx'
    obtain ⟨hS, hc'⟩ := hS
    have ht := hS.tau_pos
    have n0 := hS.n_pos
    have q0 := hS.third_pos s
    set u := S.τ⁻¹ with hud
    have u0 : 0 < u := by positivity
    have e1 : S.τ = u⁻¹ := by rw [hud, inv_inv]
    have t0 : 0 ≤ 1 / S.τ ^ 10 / 2 := by positivity
    have hn : S.n * S.τ ≤ 1 := by
      have := hS.K_eq
      have : 0 < S.n * S.τ := by positivity
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases le_total 0 x with h | h
      · refine (min_le_right _ _).trans ?_
        rw [abs_of_nonneg h] at hx'
        have := hx.1
        have e : q.meas.real (Ici x) = 1 - q.meas.real (Iio x) := by rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
        calc 1 - s ≤ q.meas.real (Ici x) := by linarith
          _ ≤ _ := measureReal_mono fun z hz => (hx'.trans (mem_Ici.1 hz)).trans (le_abs_self z)
      · refine (min_le_left _ _).trans (hx.2.trans (measureReal_mono fun z hz => ?_))
        rw [abs_of_nonpos h] at hx'
        exact (hx'.trans (neg_le_neg (mem_Iic.1 hz))).trans (neg_le_abs z)
    · refine (tail_of_moment (a := a₀ * S.τ ^ 2) (by positivity) hq t0).trans ?_
      refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le C0.le
      have : c ≤ a₀ / 4 := min_le_left _ _
      have k : 0 ≤ S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2 := by positivity
      nlinarith
    · have t3 : c * u ≤ c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2 := by
        calc c * u ≤ c * u ^ 18 := by gcongr; exact le_self_pow₀ hu (by norm_num)
          _ = _ := by rw [e1]; field_simp
      calc C * Real.exp (-c * S.τ ^ 2 * (1 / S.τ ^ 10) ^ 2) ≤ C * Real.exp (-(c * u)) := by gcongr; linarith
        _ = C * (u ^ 3 * Real.exp (-(c * u))) * S.τ ^ 3 := by rw [e1]; field_simp
        _ ≤ _ := by gcongr
    · have k1 := hc'.one_le_nq hS s
      have : c ≤ (cellConst ^ 2)⁻¹ := min_le_right _ _
      calc _ ≤ (cellConst ^ 2)⁻¹ * (S.n : ℝ) ^ (-3 : ℤ) := by gcongr
        _ ≤ S.mu s := by
          rw [inv_mul_le_iff₀ (by positivity), hS.mu_eq, zpow_neg, inv_le_iff_one_le_mul₀ (by positivity)]
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ (cellConst * (S.n * S.third s)) ^ 2 := by gcongr
            _ = _ := by rw [zpow_ofNat]; field_simp
    · rw [zpow_neg, ← one_div, le_div_iff₀ (by positivity), zpow_ofNat, ← mul_pow, mul_comm]
      exact pow_le_one₀ (by positivity) hn
  refine ⟨c, C, c0, C0, first, fun α hα => ?_⟩
  filter_upwards [first (α * c / 2) (by positivity), big_valid] with S h hS q hq x s hx hi
  by_contra hne
  obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq x s hx (not_lt.1 hne)
  have ht := hS.tau_pos
  have k1 : α * (c * S.τ ^ 3) ≤ α * S.mu s := by
    have : c * S.τ ^ 3 ≤ c * (S.n : ℝ) ^ (-3 : ℤ) := by gcongr
    gcongr; linarith
  have k2 : 0 < α * (c * S.τ ^ 3) := by positivity
  have := (((k1.trans hi).trans h1).trans h2).trans h3
  linarith

end RankData
end SGF
