module
public import SinkhornGradientFlow.Violation.PositionScales

/-! # The scales at a position of the target, and the bound for the cross mean on the range of the samples

Manuscript, Appendix B, lines 14777–14791, (sc:scoret), (sc:stats), and 14872–14894. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the rank of a position of the target -/
theorem quantile_rank {S : RankData} (hS : S.Valid) (b : ℝ) : S.p.meas.real (Iic b) ∈ Ioo (0 : ℝ) 1 ∧ S.p.meas.quantile (S.p.meas.real (Iic b)) = b := by
  have mono : StrictMono (cdf S.p.meas) := fun x y hxy => by
    have := HasPotential.strictMono_rankOf hS.target.potential (EReal.coe_lt_coe_iff.2 hxy)
    simp only [rankOf, EReal.coe_le_coe_iff] at this
    rw [cdf_eq_real, cdf_eq_real]; exact this
  have k1 := mono (sub_one_lt b)
  have k2 := mono (lt_add_one b)
  rw [cdf_eq_real, cdf_eq_real] at k1 k2
  have m : S.p.meas.real (Iic b) ∈ Ioo (0 : ℝ) 1 := ⟨measureReal_nonneg.trans_lt k1, k2.trans_le measureReal_le_one⟩
  refine ⟨m, ?_⟩
  rw [← cdf_eq_real]
  exact Measure.quantile_cdf _ (mono.strictMonoOn _) (by rw [cdf_eq_real]; exact m)

theorem real_P_Iic {S : RankData} (hS : S.Valid) (t : ℝ) : S.P.meas.real (Iic t) = S.p.meas.real (Iic (S.τ * t)) := by
  have t0 := hS.tau_pos
  have e := hS.rescaled
  rw [IsRescaled] at e
  rw [e, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1; ext x
  simp only [mem_preimage, mem_Iic]; rw [div_le_iff₀ t0, mul_comm]

/-- a logarithmic bound for the density near a clipped position -/
theorem log_density_le {S : RankData} (hS : S.Valid) {G : ℝ} (hc : S.CellScales G) {s₀ z D : ℝ} (h : |z - S.pos s₀| ≤ D) :
    |Real.log (lineDensity S.U z / lineDensity S.U (S.pos s₀))| ≤ G * (S.len s₀)⁻¹ * D + D ^ 2 := by
  have hT := hS.target
  have d0 := hT.density_pos (S.pos s₀)
  have D0 : 0 ≤ D := (abs_nonneg _).trans h
  rw [hT.density_eq (S.pos s₀) z, mul_div_cancel_left₀ _ d0.ne', Real.log_exp, abs_neg]
  obtain ⟨k1, k2⟩ := hT.taylor (S.pos s₀) z
  have k3 : |deriv S.U (S.pos s₀)| ≤ G * (S.len s₀)⁻¹ := by
    have := hc.slope s₀
    rw [len, inv_inv]; linarith
  have k4 : |deriv S.U (S.pos s₀) * (z - S.pos s₀)| ≤ G * (S.len s₀)⁻¹ * D := by rw [abs_mul]; exact mul_le_mul k3 h (abs_nonneg _) ((abs_nonneg _).trans k3)
  have k5 : (z - S.pos s₀) ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have k6 := abs_le.1 k4
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z - S.pos s₀)]

/-- **l. 14777–14791, (sc:scoret), (sc:stats)**: the density at a position `t` in terms of the scales at a rank `s₀`, if `c'` is within `R L(s₀)` of the clipped
position of `s₀` -/
theorem target_stats {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ c' : ℝ, |S.τ * c' - S.pos s₀| ≤ R * S.len s₀ → ∀ t : ℝ,
    S.τ * |deriv S.U (S.τ * t)| ≤ C / S.L s₀ + 2 * S.τ ^ 2 * |t - c'| ∧
    |Real.log (S.τ * lineDensity S.U (S.τ * t) / (S.mu s₀ / S.L s₀))| + |Real.log (S.mu (S.P.meas.real (Iic t)) / S.mu s₀)| ≤
      C * (1 + |t - c'| / S.L s₀ + S.τ ^ 2 * (t - c') ^ 2) := by
  have G1 := one_le_cellConst
  set G := cellConst
  have G0 : 0 < G := by linarith
  set C := 2 * G + 4 * R * G ^ 2 + 2 * (G * R + G + 2 * R ^ 2 * G ^ 2 + 2) with hC
  have C1 : G + 2 * R * G ^ 2 ≤ C := by
    have : 0 ≤ 2 * R * G ^ 2 + (G + 2 * (G * R + G + 2 * R ^ 2 * G ^ 2 + 2)) := by positivity
    linarith
  have C2 : 2 * (G * R + G + 2 * R ^ 2 * G ^ 2 + 2) ≤ C := by
    have : 0 ≤ 2 * G + 4 * R * G ^ 2 := by positivity
    linarith
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [big_cells] with S hc s₀ _ c' hc' t
  obtain ⟨hS, hc⟩ := hc
  have hT := hS.target
  have t0 := hS.tau_pos
  have L0 := hS.L_pos s₀
  have e0 := hc.len_pos hS s₀
  have eL : S.len s₀ = S.τ * S.L s₀ := by rw [hS.tau_mul_L, len]
  have e1 : S.len s₀ ≤ G := by
    have := hc.one_le_nq hS s₀
    rw [len, inv_le_iff_one_le_mul₀ (hc.nq_pos hS s₀)]; exact this
  set e := S.len s₀ with he
  set T := |t - c'| with hTT
  have T0 : 0 ≤ T := abs_nonneg _
  have eT : |S.τ * t - S.τ * c'| = S.τ * T := by rw [← mul_sub, abs_mul, abs_of_pos t0]
  have iL : S.τ * e⁻¹ = (S.L s₀)⁻¹ := by rw [eL]; field_simp
  constructor
  · have k1 : |deriv S.U (S.τ * t)| ≤ G * e⁻¹ + 2 * (R * e) + 2 * (S.τ * T) := by
      have a1 := hT.abs_deriv_sub_le (S.pos s₀) (S.τ * c')
      have a2 := hT.abs_deriv_sub_le (S.τ * c') (S.τ * t)
      rw [eT] at a2
      have a3 : |deriv S.U (S.pos s₀)| ≤ G * e⁻¹ := by
        have := hc.slope s₀
        rw [he, len, inv_inv]; linarith
      have e : deriv S.U (S.τ * t) = (deriv S.U (S.τ * t) - deriv S.U (S.τ * c')) + (deriv S.U (S.τ * c') - deriv S.U (S.pos s₀)) + deriv S.U (S.pos s₀) := by ring
      rw [e]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      linarith
    have k2 : S.τ * e ≤ G ^ 2 * (S.L s₀)⁻¹ := by
      calc _ = e ^ 2 * (S.L s₀)⁻¹ := by rw [← iL]; field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ S.τ * (G * e⁻¹ + 2 * (R * e) + 2 * (S.τ * T)) := by gcongr
      _ = G * (S.τ * e⁻¹) + 2 * R * (S.τ * e) + 2 * S.τ ^ 2 * T := by ring
      _ ≤ G * (S.L s₀)⁻¹ + 2 * R * (G ^ 2 * (S.L s₀)⁻¹) + 2 * S.τ ^ 2 * T := by rw [iL]; gcongr
      _ = (G + 2 * R * G ^ 2) * (S.L s₀)⁻¹ + 2 * S.τ ^ 2 * T := by ring
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
  · set D := R * e + S.τ * T with hD
    have D0 : 0 ≤ D := by positivity
    have hd : |S.τ * t - S.pos s₀| ≤ D := by
      have : S.τ * t - S.pos s₀ = (S.τ * c' - S.pos s₀) + (S.τ * t - S.τ * c') := by ring
      rw [this]; exact (abs_add_le _ _).trans (add_le_add hc' eT.le)
    have k1 := log_density_le hS hc hd
    obtain ⟨m, hq⟩ := quantile_rank hS (S.τ * t)
    have k2 := log_density_le hS hc (((hS.pos_sub_le (u := s₀) m).trans (by rw [hq])).trans hd)
    have p0 := hT.density_pos (S.pos s₀)
    have a1 : S.τ * lineDensity S.U (S.τ * t) / (S.mu s₀ / S.L s₀) = lineDensity S.U (S.τ * t) / lineDensity S.U (S.pos s₀) := by
      have : S.mu s₀ / S.L s₀ = S.τ * lineDensity S.U (S.pos s₀) := by rw [RankData.mu, mul_div_cancel_right₀ _ L0.ne', hS.density_eq, hS.third_cube]
      rw [this, mul_div_mul_left _ _ t0.ne']
    set s' := S.P.meas.real (Iic t) with hs'
    have hs2 : s' = S.p.meas.real (Iic (S.τ * t)) := real_P_Iic hS t
    rw [← hs2] at k2
    have a2 : |Real.log (S.mu s' / S.mu s₀)| ≤ |Real.log (lineDensity S.U (S.pos s') / lineDensity S.U (S.pos s₀))| := by
      have q1 := hS.third_pos s'
      have q0 := hS.third_pos s₀
      rw [CellScales.mu_div hS, ← hS.third_cube, ← hS.third_cube, ← div_pow, Real.log_pow, Real.log_pow, abs_mul, abs_mul]
      gcongr <;> norm_num
    have a3 : G * e⁻¹ * D + D ^ 2 ≤ (G * R + G + 2 * R ^ 2 * G ^ 2 + 2) * (1 + T / S.L s₀ + S.τ ^ 2 * T ^ 2) := by
      have b1 : G * e⁻¹ * D = G * R + G * (T / S.L s₀) := by rw [hD, div_eq_mul_inv, ← iL]; field_simp
      have b2 : D ^ 2 ≤ 2 * R ^ 2 * G ^ 2 + 2 * (S.τ ^ 2 * T ^ 2) := by
        have : R ^ 2 * e ^ 2 ≤ R ^ 2 * G ^ 2 := by gcongr
        nlinarith [sq_nonneg (R * e - S.τ * T)]
      have x0 : 0 ≤ T / S.L s₀ := by positivity
      have y0 : 0 ≤ S.τ ^ 2 * T ^ 2 := by positivity
      have r0 : 0 ≤ G * R := by positivity
      have r1 : 0 ≤ 2 * R ^ 2 * G ^ 2 := by positivity
      rw [b1]
      have := mul_nonneg (by linarith : 0 ≤ G * R + 2 * R ^ 2 * G ^ 2 + 2) x0
      have := mul_nonneg (by linarith : 0 ≤ G * R + 2 * R ^ 2 * G ^ 2 + G) y0
      linarith
    have sT : S.τ ^ 2 * (t - c') ^ 2 = S.τ ^ 2 * T ^ 2 := by rw [hTT, sq_abs]
    rw [a1, sT]
    calc _ ≤ 2 * ((G * R + G + 2 * R ^ 2 * G ^ 2 + 2) * (1 + T / S.L s₀ + S.τ ^ 2 * T ^ 2)) := by linarith
      _ = 2 * (G * R + G + 2 * R ^ 2 * G ^ 2 + 2) * (1 + T / S.L s₀ + S.τ ^ 2 * T ^ 2) := by ring
      _ ≤ _ := by gcongr

/-- the cross mean is Lipschitz with constant `2/τ²` -/
theorem cross_mean_lipschitz {S : RankData} (hS : S.Valid) (q : PTwo ℝ) (x y : ℝ) :
    |condMean unitCoeff q S.P y - condMean unitCoeff q S.P x| ≤ 2 / S.τ ^ 2 * |y - x| := by
  have t0 := hS.tau_pos
  have hm : 0 < S.τ ^ 2 / 2 := by positivity
  have hP := hS.target.isStronglyLogConcave hS.tau_pos hS.rescaled
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q S.P
  have hG : HasGaussianMoment S.P.meas ∨ S.P = q := .inl hS.hasGaussianMoment
  have hd (z : ℝ) := (h.hasDerivAt_row hG z).2.1
  have b (z : ℝ) : ‖deriv (condMean unitCoeff q S.P) z‖ ≤ 2 / S.τ ^ 2 := by
    rw [(hd z).deriv, Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]
    have k := h.variance_inner_rowLaw_cross_le hP hm z 1
    have e : (fun y : ℝ => inner ℝ (1 : ℝ) y) = id := by ext y; simp
    rw [e, norm_one, one_pow] at k
    exact k.trans (le_of_eq (by field_simp))
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := condMean unitCoeff q S.P) (s := univ) (fun z _ => (hd z).differentiableAt) (fun z _ => b z) convex_univ (mem_univ x) (mem_univ y)
  simpa only [Real.norm_eq_abs] using this

/-- the second moment of the target, and of the cross mean -/
theorem cross_mean_sq_le {S : RankData} (hS : S.Valid) (q : PTwo ℝ) :
    Integrable (fun x => condMean unitCoeff q S.P x ^ 2) q.meas ∧ ∫ x, condMean unitCoeff q S.P x ^ 2 ∂q.meas ≤ (14 / S.τ) ^ 2 := by
  have t0 := hS.tau_pos
  have i := (memLp_condMean unitCoeff q S.P).integrable_sq
  refine ⟨i, ?_⟩
  have iP := integrable_sq_PTwo S.P 0
  simp only [sub_zero] at iP
  have k := lintegral_enorm_condMean_sq_le unitCoeff q S.P
  have e (z : ℝ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (z ^ 2) := by rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [e] at k
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _), ← ofReal_integral_eq_lintegral_ofReal iP (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)] at k
  refine k.trans ?_
  have hr := hS.rescaled
  rw [IsRescaled] at hr
  rw [hr, integral_map (by fun_prop) (by fun_prop : Measurable fun x : ℝ => x ^ 2).aestronglyMeasurable]
  have i1 := integrable_sq_PTwo S.p (mode S.U)
  have e2 : ∫ x, (x / S.τ) ^ 2 ∂S.p.meas ≤ ∫ x, (2 * (x - mode S.U) ^ 2 + 98) / S.τ ^ 2 ∂S.p.meas := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (((i1.const_mul 2).add (integrable_const 98)).div_const _) (ae_of_all _ fun x => ?_)
    simp only [div_pow]
    gcongr
    have := sq_le_sq' (by linarith [(abs_le.1 hS.target.abs_mode_le).1]) (abs_le.1 hS.target.abs_mode_le).2
    nlinarith [sq_nonneg (x - 2 * mode S.U)]
  refine e2.trans ?_
  rw [integral_div, integral_add (i1.const_mul 2) (integrable_const 98), integral_const_mul, div_pow]
  gcongr
  simp only [integral_const, probReal_univ, smul_eq_mul]
  linarith [hS.target.second_moment]

/-- a lower bound for the tail of the target -/
theorem tail_ge {S : RankData} (hS : S.Valid) (z : ℝ) : Real.exp (-(103 + 4 * z ^ 2 + 100)) ≤ S.p.meas.real (Ioi z) := by
  have hT := hS.target
  have hm := abs_le.1 hT.abs_mode_le
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have e5 : (32 : ℝ) ≤ Real.exp 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rcases le_total z (mode S.U) with h | h
  · refine le_trans ?_ (hT.mass_mode.1.trans (measureReal_mono (Ioi_subset_Ioi h)))
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (e5.trans (Real.exp_le_exp.2 (by nlinarith [sq_nonneg z])))
  · refine le_trans ?_ (hT.tail_mass h).1
    set w := z - mode S.U with hw
    have w0 : 0 ≤ w := by linarith
    have d1 := hT.le_density z
    have d2 : deriv S.U z ≤ 2 * w := by
      have := hT.abs_deriv_sub_le (mode S.U) z
      rw [hT.deriv_mode, sub_zero, abs_of_nonneg w0] at this
      exact (le_abs_self _).trans this
    have d3 := hT.deriv_nonneg h
    have d4 : 1 + deriv S.U z ≤ 2 * Real.exp (w ^ 2) := by nlinarith [Real.add_one_le_exp (w ^ 2), sq_nonneg (w - 1)]
    have d5 : Real.exp (-3) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have d6 : w ^ 2 ≤ 2 * z ^ 2 + 98 := by
      have := sq_le_sq' (by linarith) hm.2
      nlinarith [sq_nonneg (z + mode S.U)]
    have d7 : 1 / 8 * (Real.exp (-w ^ 2) * Real.exp (-w ^ 2)) ≤ lineDensity S.U z / (1 + deriv S.U z) := by
      have p : 0 < 1 + deriv S.U z := by linarith
      rw [le_div_iff₀ p]
      have q : Real.exp (-w ^ 2) * Real.exp (w ^ 2) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc _ ≤ 1 / 8 * (Real.exp (-w ^ 2) * Real.exp (-w ^ 2)) * (2 * Real.exp (w ^ 2)) := by gcongr
        _ = 1 / 4 * Real.exp (-w ^ 2) * (Real.exp (-w ^ 2) * Real.exp (w ^ 2)) := by ring
        _ ≤ _ := by rw [q, mul_one]; exact d1
    calc _ ≤ Real.exp (-2 + (-3 + (-w ^ 2 + -w ^ 2))) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-2) * (Real.exp (-3) * (Real.exp (-w ^ 2) * Real.exp (-w ^ 2))) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-2) * (1 / 8 * (Real.exp (-w ^ 2) * Real.exp (-w ^ 2))) := by gcongr
      _ ≤ _ := by gcongr

/-- **l. 14872–14894**: for `|y| ≤ R_τ` the cross mean is at most `C τ^{-12}`, and a rank whose target position is near it is not extreme. `M` bounds the second
moment of the source in the original units -/
theorem tail_rank (M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ q : PTwo ℝ, ∫ x, (S.τ * x) ^ 2 ∂q.meas ≤ M → ∀ y, |y| ≤ 1 / S.τ ^ 10 →
    |condMean unitCoeff q S.P y| ≤ C / S.τ ^ 12 ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, |S.P.meas.quantile s - condMean unitCoeff q S.P y| ≤ 1 → Real.exp (-(1 / S.τ ^ 30)) ≤ 1 - s := by
  set N := √(|M| + 200) with hN
  have N0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have N2 : N ^ 2 = |M| + 200 := Real.sq_sqrt (by positivity)
  set C := 3 * N + 2 with hC
  have C0 : 0 < C := by positivity
  refine ⟨C, C0, ?_⟩
  filter_upwards [big_valid, tendsto_inv_tau.eventually_ge_atTop (203 + 4 * (C + 1) ^ 2)] with S hS hu q hq y hy
  have t0 := hS.tau_pos
  set u := S.τ⁻¹ with hu'
  have eu : S.τ = u⁻¹ := (inv_inv _).symm
  have u1 : 1 ≤ u := by nlinarith [sq_nonneg (C + 1)]
  have u0 : 0 < u := by linarith
  obtain ⟨i1, k1⟩ := cross_mean_sq_le hS q
  have i2 := integrable_sq_PTwo q 0
  simp only [sub_zero] at i2
  have k2 : ∫ x, x ^ 2 ∂q.meas ≤ M * u ^ 2 := by
    simp only [mul_pow] at hq
    rw [integral_const_mul] at hq
    rw [eu] at hq
    have : ∫ x, x ^ 2 ∂q.meas = u ^ 2 * (u⁻¹ ^ 2 * ∫ x, x ^ 2 ∂q.meas) := by field_simp
    rw [this, mul_comm M]; gcongr
  have i3 : Integrable (fun x => x ^ 2 + condMean unitCoeff q S.P x ^ 2) q.meas := i2.add i1
  obtain ⟨x, hx⟩ := exists_le_integral i3
  rw [integral_add i2 i1] at hx
  have hb : x ^ 2 + condMean unitCoeff q S.P x ^ 2 ≤ (N * u) ^ 2 := by
    rw [mul_pow, N2]
    have : (14 / S.τ) ^ 2 = 196 * u ^ 2 := by rw [div_eq_mul_inv, mul_pow]; norm_num [hu']
    rw [this] at k1
    nlinarith [le_abs_self M, sq_nonneg u]
  have b1 : |x| ≤ N * u := abs_le_of_sq_le_sq (by linarith [sq_nonneg (condMean unitCoeff q S.P x)]) (by positivity)
  have b2 : |condMean unitCoeff q S.P x| ≤ N * u := abs_le_of_sq_le_sq (by linarith [sq_nonneg x]) (by positivity)
  have first : |condMean unitCoeff q S.P y| ≤ C / S.τ ^ 12 := by
    have k := cross_mean_lipschitz hS q x y
    have e : condMean unitCoeff q S.P y = (condMean unitCoeff q S.P y - condMean unitCoeff q S.P x) + condMean unitCoeff q S.P x := by ring
    have hy' : |y| ≤ u ^ 10 := by rwa [one_div, ← inv_pow] at hy
    have d : |y - x| ≤ u ^ 10 + N * u := (abs_sub _ _).trans (add_le_add hy' b1)
    have p1 : u ≤ u ^ 12 := le_self_pow₀ u1 (by norm_num)
    have p2 : u ^ 3 ≤ u ^ 12 := pow_le_pow_right₀ u1 (by norm_num)
    rw [e]
    calc _ ≤ 2 / S.τ ^ 2 * |y - x| + N * u := (abs_add_le _ _).trans (add_le_add k b2)
      _ = 2 * u ^ 2 * |y - x| + N * u := by rw [div_eq_mul_inv, ← inv_pow]
      _ ≤ 2 * u ^ 2 * (u ^ 10 + N * u) + N * u := by gcongr
      _ = 2 * u ^ 12 + 2 * N * u ^ 3 + N * u := by ring
      _ ≤ 2 * u ^ 12 + 2 * N * u ^ 12 + N * u ^ 12 := by gcongr
      _ = C * u ^ 12 := by rw [hC]; ring
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow]
  refine ⟨first, fun s hs hY => ?_⟩
  set z := S.p.meas.quantile s with hz
  have ez : S.P.meas.quantile s = u * z := by rw [hS.quantile_P hs.1 hs.2, div_eq_mul_inv, mul_comm]
  have z1 : u * |z| ≤ (C + 1) * u ^ 12 := by
    have a1 : |u * z| ≤ 1 + C * u ^ 12 := by
      have e : u * z = (S.P.meas.quantile s - condMean unitCoeff q S.P y) + condMean unitCoeff q S.P y := by rw [ez]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add hY (first.trans (le_of_eq ?_)))
      rw [div_eq_mul_inv, ← inv_pow]
    rw [abs_mul, abs_of_pos u0] at a1
    have := one_le_pow₀ (n := 12) u1
    linarith
  have z2 : |z| ≤ (C + 1) * u ^ 11 := by
    refine le_of_mul_le_mul_left (z1.trans (le_of_eq ?_)) u0; ring
  have z3 : z ^ 2 ≤ (C + 1) ^ 2 * u ^ 22 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) z2 2).trans (le_of_eq (by ring))
  rw [← hS.target.real_Ioi_quantile hs]
  refine le_trans (Real.exp_le_exp.2 ?_) (tail_ge hS z)
  rw [one_div, ← inv_pow, neg_le_neg_iff]
  have w1 := one_le_pow₀ (n := 22) u1
  calc _ ≤ (203 + 4 * (C + 1) ^ 2) * u ^ 22 := by linarith
    _ ≤ u * u ^ 22 := by gcongr
    _ = u ^ 23 := by ring
    _ ≤ _ := pow_le_pow_right₀ u1 (by norm_num)

end RankData
end SGF
