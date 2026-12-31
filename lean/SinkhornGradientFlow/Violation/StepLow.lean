module
public import SinkhornGradientFlow.Violation.LowPreimages
public import SinkhornGradientFlow.Violation.First

/-! # One step of size at most one half

Manuscript, Appendix B, lines 14019–14080: a step with `h ≤ 1/2` preserves the first line of (sc:test). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 14040–14080: there is no violation as in (sc:first) of the first line of (sc:test) after a step with `0 < h ≤ 1/2` -/
theorem no_first_low {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) : ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → b₀ ≤ 1 → S.TestLow b₀ q.meas →
    CloseCross S a₀ C₀ q ν → ∀ h ∈ Ioc (0 : ℝ) (1 / 2), ∀ a b u v : ℝ, a ≤ b → b - a ≤ b₀ → (out q ν h).real (Iio a) ≤ u → v ≤ (out q ν h).real (Iic b) →
      0 ≤ u → u < S.cut (S.n - 1) → 0 < v - S.F u → v - S.F u ≤ S.mu u * S.L u ^ (-10 : ℤ) → False := by
  obtain ⟨α₁, hα₁, H1⟩ := low_dense
  obtain ⟨α₂, hα₂, H2⟩ := coarse
  obtain ⟨α₃, hα₃, H3⟩ := large_variance
  obtain ⟨α₄, hα₄, H4⟩ := middle_ranks
  obtain ⟨M, hM, hsec⟩ := cross_secant
  set α := min (min α₁ α₂) (min α₃ α₄) with hα
  have α0 : 0 < α := by positivity
  have hα12 : α ≤ min α₁ α₂ := min_le_left _ _
  have hα34 : α ≤ min α₃ α₄ := min_le_right _ _
  obtain ⟨ϑ₁, R, κ, hϑ₁, hR, hκ, hd⟩ := H1 α α0 (hα12.trans (min_le_left _ _))
  obtain ⟨ϑ₂, h₀, hϑ₂, hh₀, hh₀2, hco⟩ := H2 α α0 (hα12.trans (min_le_right _ _))
  obtain ⟨ϑ₃, θ, hϑ₃, hθ, hv⟩ := H3 α α0 (hα34.trans (min_le_left _ _))
  obtain ⟨ϑ₄, C₁, hϑ₄, hC₁, hm⟩ := H4 α α0 (hα34.trans (min_le_right _ _))
  obtain ⟨C, hC, hb⟩ := dense_bounds hR hκ
  obtain ⟨α₅, hα₅, H5⟩ := low_sides hh₀
  obtain ⟨ϑ₅, hϑ₅, hs5⟩ := H5 α₅ hα₅ le_rfl
  set ϑ := min ϑ₅ (min (min ϑ₁ ϑ₂) (min ϑ₃ ϑ₄)) with hϑ
  have ϑ0 : 0 < ϑ := by positivity
  set c₁ := 1 / 4 / (1 + M * (1 / 4)) with hc₁
  have c10 : 0 < c₁ := by positivity
  have hαC : 0 < α / C₁ := by positivity
  obtain ⟨-, -, -, -, -, hint⟩ := interior_tail ha C₀
  filter_upwards [big_valid, hd a₀ C₀ ha, hco a₀ C₀ ha, hv a₀ C₀ 1 ha one_pos 5 le_rfl, hm, hb, hsec a₀ C₀, hint _ hαC, hs5 a₀ C₀ ha,
    eventually_L (eventually_ge_atTop (θ⁻¹ * (1 + 2 * C + c₁⁻¹ * (2 * C + 3)))), eventually_L (eventually_ge_atTop (max 1 ϑ⁻¹))]
    with S hS hd hco hv hm hb hsec hin hs5 hL hL1 q ν b₀ hb0 hb1 hq hcl h hh a b u v hab hw hu hvb hu0 hucut h1 h2
  have hν := hcl.hasGaussianMoment hS
  have n3 := hS.three_le
  have cut1 : S.cut (S.n - 1) ≤ 1 := (hS.cut_mem (by omega)).2
  have m0 := hS.mu_pos u
  have l0 := hS.L_pos u
  have huv : u < v := by linarith [hS.lt_F ⟨hu0, hucut.trans_le cut1⟩]
  -- the ranks of a hull of the preimages give a contradiction if it is short
  have short : ∀ l r : ℝ, l ≤ r → q.meas.real (Iio l) ≤ (out q ν h).real (Iio a) → (out q ν h).real (Iic b) ≤ q.meas.real (Iic r) → r - l ≤ b₀ → False :=
    fun l r hlr h3 h4 h5 => by linarith [(hq l r u v (h3.trans hu) huv (hvb.trans h4) hlr h5).1]
  have hp : S.Packet ϑ (out q ν h) u u v a b := by
    refine ⟨⟨hu0, hucut.le⟩, by rw [sub_self, abs_zero]; positivity, ?_, hab, hu, hvb⟩
    rw [abs_of_pos h1]
    refine h2.trans ?_
    rw [mul_comm]
    gcongr
    have k := hL1 u
    have k1 : 1 ≤ S.L u := (le_max_left _ _).trans k
    calc S.L u ^ (-10 : ℤ) ≤ S.L u ^ (-1 : ℤ) := zpow_le_zpow_right₀ k1 (by norm_num)
      _ = (S.L u)⁻¹ := zpow_neg_one _
      _ ≤ ϑ := inv_le_of_inv_le₀ ϑ0 ((le_max_right _ _).trans k)
  have hp' := hp.mono hS (min_le_right _ _)
  rcases le_total h₀ h with hh0 | hh0
  · obtain ⟨s, -, hz⟩ := hs5 q ν b₀ hb0 hq hcl h ⟨hh0, hh.2⟩ u u v a b (hp.mono hS (min_le_left _ _)) (hw.trans hb1)
    obtain ⟨l, r, hlr, hl, hr, -, -, h3, h4⟩ := span_of_sides q ν hν hab (fun z hz' => (hz z).1 hz') fun z hz' => (hz z).2 hz'
    refine short l r hlr h3 h4 ?_
    have k1 : q.meas.quantile s - 1 / 5 ≤ l := not_lt.1 fun hlt => absurd ((hz l).1 hlt) (not_lt.2 hl.1)
    have k2 : r ≤ q.meas.quantile s + 1 / 5 := not_lt.1 fun hlt => absurd ((hz r).2 hlt) (not_lt.2 hr.2)
    linarith
  have p12 := hp'.mono hS (min_le_left _ _)
  have p34 := hp'.mono hS (min_le_right _ _)
  have p3 := p34.mono hS (min_le_left _ _)
  have p4 := p34.mono hS (min_le_right _ _)
  have v1 := hp.bounds.2
  obtain ⟨len, -, -, hmid⟩ := hm u u v hp.rank hu0 v1 p4.left p4.right
  have hE : (u + α * S.mu u) ∈ trimmed S α u u v := by
    have : 0 < C₁⁻¹ * S.mu u := by positivity
    exact ⟨le_rfl, by linarith⟩
  have co := hco q ν b₀ hb0 hq hcl h ⟨hh.1, hh0⟩ u u v a b (p12.mono hS (min_le_right _ _)) (hw.trans hb1)
  obtain ⟨l, r, hlr, hl, hr, -, -, h3, h4⟩ := span_of_sides q ν hν hab
    (w₁ := q.meas.quantile (u + α * S.mu u) - 2 * |mapT q ν h (q.meas.quantile (u + α * S.mu u)) - a|)
    (w₂ := q.meas.quantile (u + α * S.mu u) + 2 * |b - mapT q ν h (q.meas.quantile (u + α * S.mu u))|)
    (fun z hz => by
      have k := abs_nonneg (mapT q ν h (q.meas.quantile (u + α * S.mu u)) - a)
      linarith [(co _ hE z).2 (by linarith), le_abs_self (mapT q ν h (q.meas.quantile (u + α * S.mu u)) - a)])
    (fun z hz => by
      have k := abs_nonneg (b - mapT q ν h (q.meas.quantile (u + α * S.mu u)))
      linarith [(co _ hE z).1 (by linarith), le_abs_self (b - mapT q ν h (q.meas.quantile (u + α * S.mu u)))])
  have long : b₀ < r - l := not_le.1 fun h5 => short l r hlr h3 h4 h5
  have αm : 0 < α * S.mu u := mul_pos α0 m0
  -- the trimmed positions lie in `[l, r]`
  have mem : ∀ s ∈ trimmed S α u u v, q.meas.quantile s ∈ Icc l r := fun s hs => by
    have s01 := (hmid s hs).1
    refine ⟨(isRank_Iio l).le_quantile (by linarith [hs.1]) s01.2, (isRank_Iic r).quantile_le (by linarith [hs.2]) s01.1 s01.2⟩
  have two : r - l ≤ 2 := by
    have m1 := mem _ hE
    have k1 := (co _ hE r).1 m1.2
    have k2 := (co _ hE l).2 m1.1
    linarith [hl.1, hr.2]
  have dens (s : ℝ) (hs : s ∈ trimmed S α u u v) := (hd q ν b₀ hb0 hq hcl h hh u u v a b (p12.mono hS (min_le_left _ _)) (hw.trans hb1) s hs).2
  have hcr : condMean unitCoeff q ν r - condMean unitCoeff q ν l ≤ 2 * C := by
    obtain ⟨-, b2⟩ := hb q (spread_low S hS q.meas hb0 hq) _ _ (isRank_quantile (hmid _ hE).1) (dens _ hE)
    have m1 := mem _ hE
    have k := self_mean_slope q (C := C) (fun w hw => by linarith [(b2 w hw).1, abs_nonneg (selfDisp q w)])
      (y := l) (z := r) (by rw [abs_of_nonpos (by linarith [m1.1])]; linarith [m1.2]) (by rw [abs_of_nonneg (by linarith [m1.2])]; linarith [m1.1]) hlr
    have k1 : C * (r - l) ≤ C * 2 := by gcongr
    have k2 : mapT q ν h r - mapT q ν h l ≤ b₀ := by linarith [hl.1, hr.2]
    rw [mapT_eq_self, mapT_eq_self] at k2
    have k3 : h * (condMean unitCoeff q ν r - condMean unitCoeff q ν l) ≤ h * (2 * C) := by
      have k4 : h * (condMean unitCoeff q q r - condMean unitCoeff q q l) ≤ h * (2 * C) := mul_le_mul_of_nonneg_left (by linarith) hh.1.le
      linarith
    exact le_of_mul_le_mul_left k3 hh.1
  have big : 1 + 2 * C + c₁⁻¹ * (2 * C + 3) ≤ θ * S.L u := by
    have := hL u; rwa [inv_mul_le_iff₀ hθ] at this
  have r1 : 0 < c₁⁻¹ * (2 * C + 3) := by positivity
  obtain ⟨s, hs, hσ⟩ := hv q ν b₀ hb0 (.inl hq) hcl u u v hp.rank hu0 v1 p3.left p3.right (fun s hs t ht => by
    have a1 := condMean_monotone q hν (mem s hs).1
    have a2 := condMean_monotone q hν (mem s hs).2
    have a3 := condMean_monotone q hν (mem t ht).1
    have a4 := condMean_monotone q hν (mem t ht).2
    rw [abs_le]; constructor <;> linarith)
  obtain ⟨s01, hi, -⟩ := hmid s hs
  have hx : ν = S.P ∨ |q.meas.quantile s| ≤ 1 / S.τ ^ 10 / 2 := by
    rcases hcl with e | ⟨-, hg, -⟩
    · exact .inl e
    · exact .inr (hin q hg _ s (isRank_quantile s01) hi).le
  obtain ⟨x1, x2⟩ := mem s hs
  set x := q.meas.quantile s
  have sec (z : ℝ) (hz : 1 / 4 ≤ |z - x|) : 2 * C < |condMean unitCoeff q ν z - condMean unitCoeff q ν x| := by
    have k := (hsec q ν hcl x hx z).1 (1 / 4) (by norm_num) (by norm_num) hz
    have k1 := secant_lower (d := 1 / 4) hM (by norm_num) (by linarith) hσ
    have k2 : c₁ * (c₁⁻¹ * (2 * C + 3)) ≤ c₁ * (θ * S.L u) := mul_le_mul_of_nonneg_left (by linarith) c10.le
    rw [mul_inv_cancel_left₀ c10.ne'] at k2
    have k3 : Real.exp (-(1 / S.τ ^ 40)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := hS.tau_pos
      have : 0 < 1 / S.τ ^ 40 := by positivity
      linarith)
    linarith
  have c1 := condMean_monotone q hν x1
  have c2 := condMean_monotone q hν x2
  rcases le_or_gt (1 / 4) (r - x) with h5 | h5
  · have k := sec r (h5.trans (le_abs_self _))
    rw [abs_of_nonneg (by linarith)] at k
    linarith
  · have k := sec l (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [abs_of_nonpos (by linarith)] at k
    linarith

/-- **lines 14019–14080, (sc:small-step)**: one step with `h ≤ 1/2` preserves the first line of (sc:test), with the same `b₀` -/
theorem step_low (a₀ C₀ : ℝ) (ha : 0 < a₀) : ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → b₀ ≤ 1 → S.TestLow b₀ q.meas →
    HasGaussianMoment q.meas → CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (0 : ℝ) (1 / 2), S.TestLow b₀ (out q ν h) := by
  filter_upwards [big_valid, no_first_low ha C₀, big_reflect (no_first_low ha C₀)] with S hS H H' q ν b₀ hb0 hb1 hq _ hcl h hh
  rcases hh.1.eq_or_lt with rfl | h0
  · rwa [out_zero]
  by_contra hne
  obtain ⟨S', q', hS', hq', a, b, u, v, hab, hw, hu, hv, hu0, hucut, h1, h2⟩ := first_low hS (q := step unitCoeff ν h q) hne
  rcases hq' with ⟨rfl, rfl⟩ | ⟨hr, rfl⟩
  · exact H q ν b₀ hb0 hb1 hq hcl h ⟨h0, hh.2⟩ a b u v hab hw hu hv hu0 hucut h1 h2
  · rw [← out_neg] at hu hv
    exact H' S' hS' hr (negLaw q) (negLaw ν) b₀ hb0 hb1 (hq.neg hS hS' hr) (hcl.neg hS hr) h ⟨h0, hh.2⟩ a b u v hab hw hu hv hu0 hucut h1 h2

end RankData
end SGF
