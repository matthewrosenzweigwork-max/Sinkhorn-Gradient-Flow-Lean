module
public import SinkhornGradientFlow.Violation.Span

/-! # The preimages for steps between `h₀` and one half

Manuscript, Appendix B, lines 14066–14079. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 14066–14079: for `h₀ ≤ h ≤ 1/2` the map is outside `[a, b]`, on the right side, at distance `1/5` from one position -/
theorem low_sides {h₀ : ℝ} (hh : 0 < h₀) : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ : ℝ, 0 < ϑ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Icc h₀ (1 / 2), ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ 1 → ∃ s ∈ trimmed S α u u' v', ∀ z : ℝ,
      (z < q.meas.quantile s - 1 / 5 → mapT q ν h z < a) ∧ (q.meas.quantile s + 1 / 5 < z → b < mapT q ν h z) := by
  obtain ⟨α₁, hα₁, H1⟩ := low_dense
  obtain ⟨α₂, hα₂, H2⟩ := trim
  obtain ⟨α₃, hα₃, H3⟩ := large_variance
  obtain ⟨α₄, hα₄, H4⟩ := middle_ranks
  obtain ⟨M, hM, hsec⟩ := cross_secant
  refine ⟨min (min α₁ α₂) (min α₃ α₄), by positivity, fun α hα hα' => ?_⟩
  have hα12 := hα'.trans (min_le_left _ _)
  have hα34 := hα'.trans (min_le_right _ _)
  obtain ⟨ϑ₁, R, κ, hϑ₁, hR, hκ, hd⟩ := H1 α hα (hα12.trans (min_le_left _ _))
  obtain ⟨ϑ₂, D, hϑ₂, hD, ht⟩ := H2 α hα (hα12.trans (min_le_right _ _))
  obtain ⟨ϑ₃, θ, hϑ₃, hθ, hv⟩ := H3 α hα (hα34.trans (min_le_left _ _))
  obtain ⟨ϑ₄, C₁, hϑ₄, hC₁, hm⟩ := H4 α hα (hα34.trans (min_le_right _ _))
  obtain ⟨C, hC, hb⟩ := dense_bounds hR hκ
  refine ⟨min (min ϑ₁ ϑ₂) (min ϑ₃ ϑ₄), by positivity, fun a₀ C₀ ha => ?_⟩
  set c₁ := 1 / 5 / (1 + M * (1 / 5)) with hc₁
  have c10 : 0 < c₁ := by positivity
  have hαC : 0 < α / C₁ := by positivity
  obtain ⟨-, -, -, -, -, hint⟩ := interior_tail ha C₀
  filter_upwards [big_valid, hd a₀ C₀ ha, ht a₀ C₀ 1 ha one_pos 5 le_rfl, hv a₀ C₀ 1 ha one_pos 5 le_rfl, hm, hb, hsec a₀ C₀, hint _ hαC,
    eventually_L (eventually_ge_atTop (θ⁻¹ * (1 + h₀⁻¹ * (1 + D) + c₁⁻¹ * (h₀⁻¹ * (2 + D + C) + 2 + 2 * C))))]
    with S hS hd ht hv hm hb hsec hin hL q ν b₀ hb0 hq hcl h hh' u u' v' a b hp hab
  have hν := hcl.hasGaussianMoment hS
  have h0 : 0 < h := hh.trans_le hh'.1
  have hh1 : h ∈ Ioc (0 : ℝ) 1 := ⟨h0, by linarith [hh'.2]⟩
  obtain ⟨u0, v1⟩ := hp.bounds
  have p12 := hp.mono hS (min_le_left _ _)
  have p34 := hp.mono hS (min_le_right _ _)
  have p3 := p34.mono hS (min_le_left _ _)
  have p4 := p34.mono hS (min_le_right _ _)
  have tr := ht q ν b₀ hb0 (.inl hq) hcl h hh1 u u' v' a b (p12.mono hS (min_le_right _ _))
  obtain ⟨-, -, -, hmid⟩ := hm u u' v' hp.rank u0 v1 p4.left p4.right
  have l0 := hS.L_pos u
  have big : 1 + h₀⁻¹ * (1 + D) + c₁⁻¹ * (h₀⁻¹ * (2 + D + C) + 2 + 2 * C) ≤ θ * S.L u := by
    have := hL u; rwa [inv_mul_le_iff₀ hθ] at this
  have r1 : 0 < h₀⁻¹ * (1 + D) := by positivity
  have r2 : 0 < c₁⁻¹ * (h₀⁻¹ * (2 + D + C) + 2 + 2 * C) := by positivity
  have hinv : h⁻¹ ≤ h₀⁻¹ := inv_anti₀ hh hh'.1
  -- the cross means of the trimmed positions are close together
  have hdiam : ∀ x y, a - h * D ≤ mapH q ν h x → mapH q ν h y ≤ b + h * D → x ≤ y → condMean unitCoeff q ν y - condMean unitCoeff q ν x ≤ h₀⁻¹ * (1 + D) :=
    fun x y hx hy hxy => by
      rw [mapH] at hx hy
      have k : 0 ≤ (1 - h) * (y - x) := mul_nonneg (by linarith [hh1.2]) (by linarith)
      have k1 : h * D ≤ 1 / 2 * D := by gcongr; exact hh'.2
      have k2 : h * (condMean unitCoeff q ν y - condMean unitCoeff q ν x) ≤ 1 + D := by linarith
      calc _ ≤ h⁻¹ * (1 + D) := by rwa [← div_eq_inv_mul, le_div_iff₀ h0, mul_comm]
        _ ≤ _ := by gcongr
  obtain ⟨s, hs, hσ⟩ := hv q ν b₀ hb0 (.inl hq) hcl u u' v' hp.rank u0 v1 p3.left p3.right (fun s hs t ht => by
    refine le_trans ?_ (by linarith : h₀⁻¹ * (1 + D) ≤ θ * S.L u)
    rcases le_total (q.meas.quantile s) (q.meas.quantile t) with hst | hst
    · have := condMean_monotone q hν hst
      rw [abs_of_nonpos (by linarith)]; linarith [hdiam _ _ (tr s hs).1 (tr t ht).2 hst]
    · have := condMean_monotone q hν hst
      rw [abs_of_nonneg (by linarith)]; exact hdiam _ _ (tr t ht).1 (tr s hs).2 hst)
  obtain ⟨s01, hi, -⟩ := hmid s hs
  obtain ⟨-, hD'⟩ := hd q ν b₀ hb0 hq hcl h ⟨h0, hh'.2⟩ u u' v' a b (p12.mono hS (min_le_left _ _)) hab s hs
  have hx : ν = S.P ∨ |q.meas.quantile s| ≤ 1 / S.τ ^ 10 / 2 := by
    rcases hcl with e | ⟨-, hg, -⟩
    · exact .inl e
    · exact .inr (hin q hg _ s (isRank_quantile s01) hi).le
  obtain ⟨t1, t2⟩ := tr s hs
  refine ⟨s, hs, fun z => ?_⟩
  set x := q.meas.quantile s
  obtain ⟨b1, -⟩ := hb q (spread_low S hS q.meas hb0 hq) x s (isRank_quantile s01) hD'
  have bx := b1 x
  rw [sub_self, abs_zero, zero_add] at bx
  obtain ⟨bx1, bx2⟩ := abs_le.1 bx
  -- the secant bound at distance `1/5`
  have sec (hz : 1 / 5 ≤ |z - x|) : h₀⁻¹ * (2 + D + C) + 2 * C < |condMean unitCoeff q ν z - condMean unitCoeff q ν x| := by
    have k := (hsec q ν hcl x hx z).1 (1 / 5) (by norm_num) (by norm_num) hz
    have k1 := secant_lower (d := 1 / 5) hM (by norm_num) (by linarith) hσ
    have k2 : c₁ * (1 + c₁⁻¹ * (h₀⁻¹ * (2 + D + C) + 2 + 2 * C)) ≤ c₁ * (θ * S.L u) := by gcongr; linarith
    rw [mul_add, mul_one, mul_inv_cancel_left₀ c10.ne'] at k2
    have k3 : Real.exp (-(1 / S.τ ^ 40)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := hS.tau_pos
      have : 0 < 1 / S.τ ^ 40 := by positivity
      linarith)
    linarith
  have fin {w : ℝ} (hw : h₀⁻¹ * (2 + D + C) + 2 * C < w) : 2 + D + C < h * (w - 2 * C) := by
    have k : h * (h⁻¹ * (2 + D + C)) ≤ h * (h₀⁻¹ * (2 + D + C)) := by gcongr
    rw [mul_inv_cancel_left₀ h0.ne'] at k
    have : h * (h₀⁻¹ * (2 + D + C)) < h * (w - 2 * C) := by gcongr; linarith
    linarith
  have hhD : h * D ≤ D := mul_le_of_le_one_left hD.le hh1.2
  have hhC : h * C ≤ C := mul_le_of_le_one_left hC.le hh1.2
  have hhC0 : 0 ≤ h * C := by positivity
  have bz := b1 z
  constructor
  · intro hz
    have az : |z - x| = x - z := by rw [abs_of_nonpos (by linarith)]; ring
    have k := sec (by rw [az]; linarith)
    have mono := condMean_monotone q hν (by linarith : z ≤ x)
    rw [abs_of_nonpos (by linarith)] at k
    have k1 := fin k
    rw [az] at bz
    have k2 : h * selfDisp q z ≤ h * (x - z + C) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans bz) h0.le
    have k3 : 0 ≤ (1 - 2 * h) * (x - z) := mul_nonneg (by linarith [hh'.2]) (by linarith)
    rw [mapH] at t2
    rw [mapT, mapH]
    linarith
  · intro hz
    have az : |z - x| = z - x := abs_of_nonneg (by linarith)
    have k := sec (by rw [az]; linarith)
    have mono := condMean_monotone q hν (by linarith : x ≤ z)
    rw [abs_of_nonneg (by linarith)] at k
    have k1 := fin k
    rw [az] at bz
    have k2 : h * -(z - x + C) ≤ h * selfDisp q z := mul_le_mul_of_nonneg_left (abs_le.1 bz).1 h0.le
    have k3 : 0 ≤ (1 - 2 * h) * (z - x) := mul_nonneg (by linarith [hh'.2]) (by linarith)
    rw [mapH] at t1
    rw [mapT, mapH]
    linarith

/-- **lines 14066–14079**: for `h₀ ≤ h ≤ 1/2` all preimages of the interval lie within `1/5` of one position -/
theorem low_preimages {h₀ : ℝ} (hh : 0 < h₀) : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ : ℝ, 0 < ϑ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Icc h₀ (1 / 2), ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ 1 → ∃ s ∈ trimmed S α u u' v', ∀ z : ℝ,
      mapT q ν h z ∈ Icc a b → |z - q.meas.quantile s| ≤ 1 / 5 := by
  obtain ⟨α₀, hα₀, H⟩ := low_sides hh
  refine ⟨α₀, hα₀, fun α hα hα' => ?_⟩
  obtain ⟨ϑ, hϑ, h⟩ := H α hα hα'
  refine ⟨ϑ, hϑ, fun a₀ C₀ ha => ?_⟩
  filter_upwards [h a₀ C₀ ha] with S H q ν b₀ hb hq hcl h hh' u u' v' a b hp hab
  obtain ⟨s, hs, hz⟩ := H q ν b₀ hb hq hcl h hh' u u' v' a b hp hab
  refine ⟨s, hs, fun z hT => abs_le.2 ⟨?_, ?_⟩⟩
  · by_contra hne
    exact absurd ((hz z).1 (by linarith [not_le.1 hne])) (not_lt.2 hT.1)
  · by_contra hne
    exact absurd ((hz z).2 (by linarith [not_le.1 hne])) (not_lt.2 hT.2)

end RankData
end SGF
