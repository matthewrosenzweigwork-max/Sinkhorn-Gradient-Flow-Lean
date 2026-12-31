module
public import SinkhornGradientFlow.Admissible.Reflect
public import SinkhornGradientFlow.Scales.QuantileOrders
public import SinkhornGradientFlow.Scales.LocalScales
public import SinkhornGradientFlow.Flow.ScalarDelay

/-! # The quantile of the initial Gaussian law

Manuscript, Appendix B, lines 13441–13453: the displayed estimates for the rescaled Gaussian law, from (sc:gausslip) and (sc:moving). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

namespace RankData

theorem gaussian_neg {τ : ℝ} {Γ : PTwo ℝ} (h : Γ.meas = (gaussianReal 0 1).map (fun x => x / τ)) : (negLaw Γ).meas = Γ.meas := by
  rw [negLaw_meas, h, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by rw [gaussianReal_map_neg, neg_zero]
  conv_rhs => rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp]; ring

/-- the increments of the Gaussian quantile dominate those of the target -/
theorem gaussian_increment : ∃ c : ℝ, 0 < c ∧ ∀ S : RankData, S.Valid → ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) →
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≤ t →
    c * (S.P.meas.quantile t - S.P.meas.quantile s) ≤ Γ.meas.quantile t - Γ.meas.quantile s := by
  obtain ⟨c, C, hc, h⟩ := quantile_derivatives
  refine ⟨c, hc, fun S hS Γ hΓ s hs t ht hst => ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : PTwo ℝ, γ.meas = gaussianReal 0 1 := exists_standard_line
  have ht0 := hS.tau_pos
  have e {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Γ.meas.quantile u = S.τ⁻¹ * γ.meas.quantile u := by
    rw [hΓ, ← hγ, Measure.quantile_map_of_monotone (g := fun x => x / S.τ) (fun x y hxy => by simp only; gcongr) (by fun_prop) hu.1 hu.2, div_eq_inv_mul]
  have hd := h S.U S.p S.P γ S.τ hS.target ht0 hS.rescaled hγ
  have hm : MonotoneOn (fun u => S.τ⁻¹ * γ.meas.quantile u - c * S.P.meas.quantile u) (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨d1, a, d2, -⟩ := hd u hu
      exact (d2.sub (d1.const_mul c)).continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hu
      obtain ⟨d1, a, d2, -⟩ := hd u hu
      exact (d2.sub (d1.const_mul c)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hu
      obtain ⟨d1, a, d2, d3, -⟩ := hd u hu
      have := (d2.sub (d1.const_mul c)).deriv
      simp only [Pi.sub_def] at this
      rw [this]; linarith
  have := hm hs ht hst
  rw [e hs, e ht]
  simp only at this
  linarith

theorem Valid.F_lt_one {S : RankData} (hS : S.Valid) {s : ℝ} (h0 : 0 ≤ s) (h : s < S.cut (S.n - 1)) : S.F s < 1 := by
  have h3 := hS.three_le
  have h1 : s ∈ Icc (0 : ℝ) 1 := ⟨h0, h.le.trans (hS.cut_mem (by omega)).2⟩
  have h2 := hS.g_F h1
  have k1 := hS.coordinate.strictMonoOn h1 (hS.cut_mem (by omega)) h
  rw [hS.g_cut (by omega), Nat.cast_sub (by omega)] at k1
  push_cast at k1
  refine (h2.1.2).lt_of_ne fun e => ?_
  have k2 := h2.2
  rw [e, hS.coordinate.one, min_eq_right (by linarith)] at k2
  linarith

/-- the increment of the target's quantile inside the last cell, lines 13447–13453 -/
theorem last_cell_increment : ∃ c : ℝ, 0 < c ∧ ∀ᶠ S in big, c * S.L 1 ≤
    S.P.meas.quantile (S.cut (S.n - 1) + 3 / 4 * (1 - S.cut (S.n - 1))) - S.P.meas.quantile (S.cut (S.n - 1) + 1 / 4 * (1 - S.cut (S.n - 1))) := by
  have c1 := one_le_cellConst
  refine ⟨(2 * cellConst)⁻¹, by positivity, ?_⟩
  filter_upwards [big_cells] with S hc
  obtain ⟨hS, hc⟩ := hc
  have h3 := hS.three_le
  set e := S.cut (S.n - 1)
  have he : e ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos (by omega) (by omega), hS.cut_lt_one (by omega)⟩
  have m1 : cellConst⁻¹ * S.mu 1 ≤ 1 - e := by
    have := (hc.mass (S.n - 1) (by omega) 1 ⟨he.2.le, by rw [Nat.sub_add_cancel (by omega), hS.cut_n]⟩).1
    rwa [Nat.sub_add_cancel (by omega), hS.cut_n] at this
  have q0 := hS.third_pos 1
  have ht := hS.tau_pos
  have n0 := hS.n_pos
  have key : ∀ s ∈ Icc e (1 - (1 - e) / 4), HasDerivAt (fun u => S.P.meas.quantile u) (S.τ * lineDensity S.U (S.p.meas.quantile s))⁻¹ s ∧
      (S.τ * S.third 1 ^ 3)⁻¹ ≤ (S.τ * lineDensity S.U (S.p.meas.quantile s))⁻¹ := by
    intro s hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨he.1.trans_le hs.1, by linarith [hs.2, he.2]⟩
    refine ⟨?_, ?_⟩
    · have k : HasDerivAt (fun u => S.p.meas.quantile u / S.τ) ((lineDensity S.U (S.p.meas.quantile s))⁻¹ / S.τ) s := (hS.target.hasDerivAt_quantile hs1).div_const _
      rw [mul_inv, mul_comm, ← div_eq_mul_inv]
      refine k.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs1] with u hu
      exact hS.quantile_P hu.1 hu.2
    · have d := hS.target.density_pos (S.p.meas.quantile s)
      gcongr
      rw [hS.third_cube, hS.pos_high he.2.le, ← hS.quantile_cut (by omega : 0 < S.n - 1) (by omega)]
      refine hS.target.density_antitone ?_ (hS.quantile_mono he hs1 hs.1)
      rw [hS.quantile_cut (by omega : 0 < S.n - 1) (by omega)]; linarith [hc.last]
  have hm : MonotoneOn (fun u => S.P.meas.quantile u - (S.τ * S.third 1 ^ 3)⁻¹ * u) (Icc e (1 - (1 - e) / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
    · exact ((key u hu).1.sub ((hasDerivAt_id u).const_mul _)).continuousAt.continuousWithinAt
    · exact ((key u (interior_subset hu)).1.sub ((hasDerivAt_id u).const_mul _)).differentiableAt.differentiableWithinAt
    · obtain ⟨d1, d2⟩ := key u (interior_subset hu)
      have := (d1.sub ((hasDerivAt_id u).const_mul (S.τ * S.third 1 ^ 3)⁻¹)).deriv
      simp only [Pi.sub_def, id] at this
      rw [this]; linarith
  have k := hm (a := e + 1 / 4 * (1 - e)) ⟨by linarith [he.2], by linarith [he.2]⟩ (b := e + 3 / 4 * (1 - e)) ⟨by linarith [he.2], by linarith [he.2]⟩ (by linarith [he.2])
  simp only at k
  have k2 : (2 * cellConst)⁻¹ * S.L 1 ≤ (S.τ * S.third 1 ^ 3)⁻¹ * (1 / 2 * (1 - e)) := by
    have l : S.L 1 = (S.τ * S.third 1 ^ 3)⁻¹ * S.mu 1 := by
      have := hS.tau_mul_L 1
      rw [hS.mu_eq]
      have : S.L 1 = (S.n * S.third 1)⁻¹ / S.τ := by rw [← this]; field_simp
      rw [this]; field_simp
    calc _ = (S.τ * S.third 1 ^ 3)⁻¹ * (1 / 2 * (cellConst⁻¹ * S.mu 1)) := by rw [l, mul_inv]; ring
      _ ≤ _ := by gcongr
  linarith

theorem le_ediam_image {f : ℝ → ℝ} {I : Set ℝ} {s t a : ℝ} (hs : s ∈ I) (ht : t ∈ I) (h : a ≤ f t - f s) : ENNReal.ofReal a ≤ Metric.ediam (f '' I) := by
  refine le_trans ?_ (Metric.edist_le_ediam_of_mem (mem_image_of_mem f ht) (mem_image_of_mem f hs))
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self _))

/-- lines 13441–13453: the displayed estimates for the rescaled Gaussian law, with the reflected ones -/
theorem gaussian_widths : ∃ c : ℝ, 0 < c ∧ ∀ H₁ : ℕ, 1 ≤ H₁ → ∀ᶠ S in big, ∀ Γ : PTwo ℝ, Γ.meas = (gaussianReal 0 1).map (fun x => x / S.τ) →
    (∀ u ∈ Ioo 0 (S.cut (S.n - 1)), c * S.L u ≤ Γ.meas.quantile (S.F u) - Γ.meas.quantile u) ∧
    (∀ u ∈ Ioo (S.cut 1) 1, c * S.L u ≤ Γ.meas.quantile u - Γ.meas.quantile (S.Fm u)) ∧
    ENNReal.ofReal (c * S.L 1) ≤
      Metric.ediam (Γ.meas.quantile '' Ioo (S.cut (S.n - 1)) (1 - 4 * ((1 - S.cut (S.n - 1)) * S.L 1 ^ (-(H₁ : ℤ))))) ∧
    ENNReal.ofReal (c * S.L 0) ≤ Metric.ediam (Γ.meas.quantile '' Ioo (4 * (S.cut 1 * S.L 0 ^ (-(H₁ : ℤ)))) (S.cut 1)) := by
  obtain ⟨c, hc, h1⟩ := gaussian_increment
  obtain ⟨C, hC, N, h2⟩ := rank_shift_orders
  obtain ⟨c', hc', h3⟩ := last_cell_increment
  set M := min (C⁻¹) c'
  have hM : 0 < M := by positivity
  refine ⟨c * M, by positivity, fun H₁ hH => ?_⟩
  have fwd : ∀ᶠ S in big, ∀ u ∈ Ioo 0 (S.cut (S.n - 1)), M * S.L u ≤ S.P.meas.quantile (S.F u) - S.P.meas.quantile u := by
    filter_upwards [big_valid, eventually_of_large ⟨N, h2⟩] with S hS h2 u hu
    obtain ⟨-, -, a, b⟩ := h2 u hu.1.le hu.2.le
    have l := hS.L_pos u
    have := a hu.1
    have := b (hS.F_lt_one hu.1.le hu.2)
    calc M * S.L u ≤ C⁻¹ * S.L u := by gcongr; exact min_le_left _ _
      _ ≤ _ := by have : 0 < C⁻¹ * S.L u := by positivity
                  linarith
  have pw : ∀ᶠ S in big, ∀ s, 4 * S.L s ^ (-(H₁ : ℤ)) < 1 / 4 := by
    filter_upwards [eventually_L (eventually_ge_atTop 17), big_valid] with S hL hS s
    have l := hL s
    have : S.L s ^ (-(H₁ : ℤ)) ≤ 17⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      refine inv_anti₀ (by norm_num) (l.trans (le_self_pow₀ (by linarith) (by omega)))
    linarith
  filter_upwards [big_valid, fwd, big_reflect fwd, h3, big_reflect h3, pw] with S hS f1 f2 g1 g2 pw Γ hΓ
  obtain ⟨S', hS', h'⟩ := hS.exists_reflection
  have h3 := hS.three_le
  have en := h'.1
  have c1 : S.cut 1 ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos (by omega) (by omega), hS.cut_lt_one (by omega)⟩
  have ce : S.cut (S.n - 1) ∈ Ioo (0 : ℝ) 1 := ⟨hS.cut_pos (by omega) (by omega), hS.cut_lt_one (by omega)⟩
  have ec : S'.cut (S'.n - 1) = 1 - S.cut 1 := by
    rw [en, hS.cut_neg hS' h' (by omega)]; congr 2; omega
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · have hu1 := hu.2.trans ce.2
    have := h1 S hS Γ hΓ u ⟨hu.1, hu1⟩ (S.F u) ⟨hu.1.trans (hS.lt_F ⟨hu.1.le, hu1⟩), hS.F_lt_one hu.1.le hu.2⟩ (hS.lt_F ⟨hu.1.le, hu1⟩).le
    refine le_trans ?_ this
    rw [mul_assoc]; gcongr; exact f1 u hu
  · have hu0 := c1.1.trans hu.1
    have a := f2 S' hS' h' (1 - u) ⟨by linarith [hu.2], by rw [ec]; linarith [hu.1]⟩
    have b := hS'.F_lt_one (s := 1 - u) (by linarith [hu.2]) (by rw [ec]; linarith [hu.1])
    have fe := hS.F_neg hS' h' (s := 1 - u) ⟨by linarith [hu.2], by linarith⟩
    rw [sub_sub_cancel] at fe
    rw [fe] at b
    have d := hS.Fm_lt ⟨hu0, hu.2.le⟩
    rw [fe, hS.quantile_P_neg hS' h' ⟨by linarith [hu.2], by linarith⟩, hS.quantile_P_neg hS' h' ⟨by linarith [hu.2], by linarith⟩, sub_sub_cancel, sub_sub_cancel,
      hS.L_neg hS' h', sub_sub_cancel] at a
    refine le_trans ?_ (h1 S hS Γ hΓ (S.Fm u) ⟨by linarith, by linarith [hu.2]⟩ u ⟨hu0, hu.2⟩ d.le)
    rw [mul_assoc]; gcongr; linarith
  · set e := S.cut (S.n - 1)
    have p := pw 1
    have m : 0 < 1 - e := by linarith [ce.2]
    have p' : 4 * ((1 - e) * S.L 1 ^ (-(H₁ : ℤ))) < 1 / 4 * (1 - e) := by nlinarith
    refine le_ediam_image (s := e + 1 / 4 * (1 - e)) (t := e + 3 / 4 * (1 - e)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
    refine le_trans ?_ (h1 S hS Γ hΓ _ ⟨by linarith [ce.1], by linarith⟩ _ ⟨by linarith [ce.1], by linarith⟩ (by linarith))
    rw [mul_assoc]; gcongr
    refine le_trans ?_ g1
    have l := hS.L_pos 1
    gcongr; exact min_le_right _ _
  · have p := pw 0
    have p' : 4 * (S.cut 1 * S.L 0 ^ (-(H₁ : ℤ))) < 1 / 4 * S.cut 1 := by nlinarith [c1.1]
    refine le_ediam_image (s := 1 / 4 * S.cut 1) (t := 3 / 4 * S.cut 1) ⟨by linarith, by linarith [c1.1]⟩ ⟨by linarith [c1.1], by linarith [c1.1]⟩ ?_
    refine le_trans ?_ (h1 S hS Γ hΓ _ ⟨by linarith [c1.1], by linarith [c1.2, c1.1]⟩ _ ⟨by linarith [c1.1], by linarith [c1.2, c1.1]⟩ (by linarith [c1.1]))
    rw [mul_assoc]; gcongr
    have a := g2 S' hS' h'
    rw [ec, hS.L_neg hS' h', sub_self, hS.quantile_P_neg hS' h' ⟨by linarith [c1.1, c1.2], by linarith [c1.1, c1.2]⟩,
      hS.quantile_P_neg hS' h' ⟨by linarith [c1.1, c1.2], by linarith [c1.1, c1.2]⟩] at a
    have e1 : 1 - (1 - S.cut 1 + 3 / 4 * (1 - (1 - S.cut 1))) = 1 / 4 * S.cut 1 := by ring
    have e2 : 1 - (1 - S.cut 1 + 1 / 4 * (1 - (1 - S.cut 1))) = 3 / 4 * S.cut 1 := by ring
    rw [e1, e2] at a
    have l := hS.L_pos 0
    have : M * S.L 0 ≤ c' * S.L 0 := by gcongr; exact min_le_right _ _
    linarith

end RankData
end SGF
