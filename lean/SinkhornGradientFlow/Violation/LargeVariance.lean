module
public import SinkhornGradientFlow.Violation.Packet
public import SinkhornGradientFlow.Scales.LocalDensity

/-! # A short image forces a large variance

Manuscript, Appendix B, lines 13984–14007: (sc:largevariance). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- (sc:localp): the target mass of an interval at distance `O(L(s))` from the clipped position of `s` -/
theorem window_mass {R : ℝ} (hR : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ S in big, ∀ s a b : ℝ, a ≤ b →
    S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))) - R * S.L s ≤ a →
    b ≤ S.P.meas.quantile (max (S.cut 1) (min s (S.cut (S.n - 1)))) + R * S.L s → S.P.meas.real (Icc a b) ≤ C * (S.mu s / S.L s) * (b - a) := by
  obtain ⟨C, hC, N, h⟩ := local_density hR
  refine ⟨C, hC, ?_⟩
  filter_upwards [big_valid, eventually_big.2 ⟨max N 1, fun S hS hn hK => h S hS (by exact_mod_cast (le_max_left _ _).trans hn) ((le_max_right _ _).trans hK)⟩]
    with S hS h s a b hab ha hb
  have ht := hS.tau_pos
  have l0 := hS.L_pos s
  have hd : S.mu s / S.L s = S.density s := by rw [RankData.mu, mul_div_cancel_right₀ _ l0.ne']
  have e1 : S.P.meas.real (Icc a b) = S.p.meas.real (Icc (S.τ * a) (S.τ * b)) := by
    rw [show S.P.meas = _ from hS.rescaled, map_measureReal_apply (by fun_prop) measurableSet_Icc]
    congr 1; ext x; simp only [mem_preimage, mem_Icc, le_div_iff₀ ht, div_le_iff₀ ht, mul_comm]
  have hb' : ∀ x ∈ Icc (S.τ * a) (S.τ * b), S.τ * lineDensity S.U x ≤ C * S.density s := fun x hx => by
    have := (h s (x / S.τ) (by
      rw [abs_le]
      constructor
      · have : a ≤ x / S.τ := by rw [le_div_iff₀ ht]; linarith [hx.1]
        linarith
      · have : x / S.τ ≤ b := by rw [div_le_iff₀ ht]; linarith [hx.2]
        linarith)).1
    rwa [mul_div_cancel₀ _ ht.ne'] at this
  rw [e1, hS.target.potential.real_density measurableSet_Icc, hd]
  have k := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun y => lineDensity S.U y) (C := C * S.density s / S.τ)
    (s := Icc (S.τ * a) (S.τ * b)) measure_Icc_lt_top fun x hx => by
      rw [Real.norm_of_nonneg (hS.target.density_pos x).le, le_div_iff₀ ht]; linarith [hb' x hx]
  refine (le_abs_self _).trans (k.trans (le_of_eq ?_))
  rw [Real.volume_real_Icc_of_le (by gcongr), ← mul_sub]; field_simp

/-- Chebyshev's inequality for one row of the plan with the true target -/
theorem row_window {S : RankData} (hS : S.Valid) {q : PTwo ℝ} {f g : ℝ → ℝ} (h : IsDualPair unitCoeff q S.P f g) {x c r : ℝ} (hr : 0 < r)
    (h1 : |condMean unitCoeff q S.P x - c| ≤ 2 * r) (h2 : rowSd q S.P x ≤ r) :
    ENNReal.ofReal (3 / 4) ≤ rowLaw unitCoeff S.P g x (Icc (c - 4 * r) (c + 4 * r)) := by
  have hν : HasGaussianMoment S.P.meas ∨ S.P = q := .inl hS.hasGaussianMoment
  have hp := h.isProbabilityMeasure_rowLaw hν x
  have hm := (h.hasDerivAt_row hν x).1
  have hv : variance id (rowLaw unitCoeff S.P g x) ≤ r ^ 2 := by
    rw [h.rowSd_eq hν x] at h2
    exact (Real.sqrt_le_left hr.le).1 h2
  have k := meas_ge_le_variance_div_sq hm (c := 2 * r) (by positivity)
  have e : ∫ y, id y ∂rowLaw unitCoeff S.P g x = condMean unitCoeff q S.P x := (h.condMean_eq x).symm
  rw [e] at k
  have k2 : (rowLaw unitCoeff S.P g x).real (Icc (c - 4 * r) (c + 4 * r))ᶜ ≤ 1 / 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (le_trans (measure_mono fun y hy => ?_) (k.trans (ENNReal.ofReal_le_ofReal ?_)))
    · by_contra hne
      refine hy ?_
      simp only [mem_setOf_eq, id, not_le] at hne
      obtain ⟨a1, a2⟩ := abs_lt.1 hne
      obtain ⟨a3, a4⟩ := abs_le.1 h1
      exact ⟨by linarith, by linarith⟩
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [probReal_compl_eq_one_sub measurableSet_Icc] at k2
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **lines 13984–14007, (sc:largevariance)** -/
theorem large_variance : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ θ : ℝ, 0 < ϑ ∧ 0 < θ ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ u u' v' : ℝ, u ∈ Icc 0 (S.cut (S.n - 1)) → 0 ≤ u' → v' ≤ 1 → |u' - u| ≤ ϑ * S.mu u → |v' - S.F u| ≤ ϑ * S.mu u →
      (∀ s ∈ trimmed S α u u' v', ∀ t ∈ trimmed S α u u' v',
        |condMean unitCoeff q ν (q.meas.quantile s) - condMean unitCoeff q ν (q.meas.quantile t)| ≤ θ * S.L u) →
      ∃ s ∈ trimmed S α u u' v', θ * S.L u ≤ rowSd q S.P (q.meas.quantile s) := by
  obtain ⟨α₁, hα₁, H1⟩ := middle_ranks
  obtain ⟨α₂, hα₂, H2⟩ := trim_target
  obtain ⟨M, hM, N₃, h3⟩ := rank_shift_orders
  refine ⟨min α₁ α₂, by positivity, fun α hα hα' => ?_⟩
  obtain ⟨ϑ₁, C₁, hϑ₁, hC₁, hm⟩ := H1 α hα (hα'.trans (min_le_left _ _))
  obtain ⟨ϑ₂, C₂, hϑ₂, hC₂, ht⟩ := H2 α hα (hα'.trans (min_le_right _ _))
  obtain ⟨B, hB, hw⟩ := window_mass (R := C₂ + M + 4) (by linarith)
  set θ := min 1 (16 * C₁ * B)⁻¹ with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := min_le_left _ _
  refine ⟨min ϑ₁ ϑ₂, θ, by positivity, θ0, fun a₀ C₀ R₀ ha hR P₂ hP => ?_⟩
  have hαC : 0 < α / C₁ := by positivity
  filter_upwards [big_valid, hm, ht a₀ C₀ R₀ ha hR P₂ hP, eventually_of_large ⟨N₃, h3⟩, hw, interior_inRange ha C₀ hαC, cross_transfer a₀ C₀ 0,
    eventually_L (eventually_ge_atTop θ⁻¹)] with S hS hm ht h3 hw hin htr hL q ν b₀ hb hq hcl u u' v' hu hu0 hv1 hl hr hd
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have lθ : 1 ≤ θ * S.L u := by have := hL u; rwa [inv_le_iff_one_le_mul₀ θ0, mul_comm] at this
  obtain ⟨k1, -, -, hmid⟩ := hm u u' v' hu hu0 hv1 (hl.trans (by gcongr; exact min_le_left _ _)) (hr.trans (by gcongr; exact min_le_left _ _))
  have htt := ht q ν b₀ hb hq hcl u u' v' hu hu0 hv1 (hl.trans (by gcongr; exact min_le_right _ _)) (hr.trans (by gcongr; exact min_le_right _ _))
  set E := trimmed S α u u' v' with hE
  by_contra hne
  push Not at hne
  have hE0 : u' + α * S.mu u ≤ v' - α * S.mu u := by
    have : 0 < C₁⁻¹ * S.mu u := by positivity
    linarith
  have hs₀ : u' + α * S.mu u ∈ E := ⟨le_rfl, hE0⟩
  set s₀ := u' + α * S.mu u
  set c := condMean unitCoeff q ν (q.meas.quantile s₀)
  obtain ⟨f, g, hdp⟩ := exists_isDualPair unitCoeff q S.P
  set J := Icc (c - 4 * (θ * S.L u)) (c + 4 * (θ * S.L u)) with hJ
  have row : ∀ s ∈ E, ENNReal.ofReal (3 / 4) ≤ rowLaw unitCoeff S.P g (q.meas.quantile s) J := fun s hs => by
    obtain ⟨s01, hi, -⟩ := hmid s hs
    have b1 := htr q ν hcl _ (hin q ν hcl _ s (isRank_quantile s01) hi) s
    rw [pow_zero, inv_one] at b1
    refine row_window hS hdp (by positivity) ?_ (hne s hs).le
    have b2 := hd s hs s₀ hs₀
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have tot : ENNReal.ofReal (3 / 4) * volume E ≤ S.P.meas J := by
    have e1 : ∫⁻ x, rowLaw unitCoeff S.P g x J ∂q.meas = S.P.meas J := by
      have := hdp.lintegral_lintegral_rowLaw (F := J.indicator fun _ => 1) (measurable_const.indicator measurableSet_Icc)
      have i (μ : Measure ℝ) : ∫⁻ y, J.indicator (fun _ => 1) y ∂μ = μ J := lintegral_indicator_one measurableSet_Icc
      exact (lintegral_congr fun x => (i _).symm).trans (this.trans (i _))
    have hmeas : Measurable fun x => rowLaw unitCoeff S.P g x J := (Measure.measurable_coe measurableSet_Icc).comp (measurable_rowLaw unitCoeff S.P hdp.measurable_right)
    have e2 : ∫⁻ t in Ioo (0 : ℝ) 1, rowLaw unitCoeff S.P g (q.meas.quantile t) J = ∫⁻ x, rowLaw unitCoeff S.P g x J ∂q.meas :=
      (Measure.measurePreserving_quantile q.meas).lintegral_comp hmeas
    refine le_trans ?_ (e2.trans e1).le
    have sub : E ⊆ Ioo 0 1 := fun s hs => (hmid s hs).1
    calc ENNReal.ofReal (3 / 4) * volume E = ∫⁻ _ in E, ENNReal.ofReal (3 / 4) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ t in E, rowLaw unitCoeff S.P g (q.meas.quantile t) J := setLIntegral_mono' measurableSet_Icc row
      _ ≤ _ := lintegral_mono_set sub
  have vE : volume E = ENNReal.ofReal ((v' - α * S.mu u) - s₀) := Real.volume_Icc
  rw [vE, ← ENNReal.ofReal_mul (by norm_num)] at tot
  have tot' : 3 / 4 * ((v' - α * S.mu u) - s₀) ≤ S.P.meas.real J := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 tot
  obtain ⟨-, y5, -⟩ := h3 u hu.1 hu.2
  obtain ⟨p1, p2⟩ := abs_le.1 y5
  obtain ⟨p3, p4⟩ := abs_le.1 (htt s₀ hs₀)
  have q1 : θ * S.L u ≤ S.L u := mul_le_of_le_one_left l0.le θ1
  have e4 : (C₂ + M + 4) * S.L u = C₂ * S.L u + M * S.L u + 4 * S.L u := by ring
  have q0 : 0 < θ * S.L u := by positivity
  have k2 := hw u (c - 4 * (θ * S.L u)) (c + 4 * (θ * S.L u)) (by linarith) (by rw [e4]; linarith) (by rw [e4]; linarith)
  have k3 : B * (S.mu u / S.L u) * (c + 4 * (θ * S.L u) - (c - 4 * (θ * S.L u))) = 8 * B * θ * S.mu u := by field_simp; ring
  rw [k3] at k2
  have k4 : 8 * B * θ ≤ C₁⁻¹ / 2 := by
    have : θ ≤ (16 * C₁ * B)⁻¹ := min_le_right _ _
    calc 8 * B * θ ≤ 8 * B * (16 * C₁ * B)⁻¹ := by gcongr
      _ = _ := by field_simp; norm_num
  have k5 : 8 * B * θ * S.mu u ≤ C₁⁻¹ / 2 * S.mu u := by gcongr
  have k6 : 0 < C₁⁻¹ * S.mu u := by positivity
  linarith

end RankData
end SGF
