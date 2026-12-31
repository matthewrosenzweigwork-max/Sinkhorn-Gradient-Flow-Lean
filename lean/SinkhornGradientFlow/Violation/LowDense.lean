module
public import SinkhornGradientFlow.Violation.Packet
public import SinkhornGradientFlow.Admissible.Dense

/-! # Steps at most one half: the trimmed positions and the expansion of the map

Manuscript, Appendix B, lines 14019–14040: the positions of the trimmed ranks have bounded diameter, and (sc:coarse). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- ranks whose positions lie in a set count for its mass -/
theorem rank_mass_le (q : PTwo ℝ) {c d : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (h0 : 0 < c) (h1 : d < 1) (h : ∀ t ∈ Icc c d, q.meas.quantile t ∈ A) :
    d - c ≤ q.meas.real A := by
  have k := (Measure.measurePreserving_quantile q.meas).measure_preimage hA.nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ioo] at k
  have k1 : volume (Icc c d) ≤ q.meas A := by
    rw [← k]; exact measure_mono fun t ht => ⟨h t ht, h0.trans_le ht.1, ht.2.trans_lt h1⟩
  rw [Real.volume_Icc] at k1
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 k1

theorem mapT_eq_self (q ν : PTwo ℝ) (h x : ℝ) : mapT q ν h x = x + h * (condMean unitCoeff q ν x - condMean unitCoeff q q x) := by
  rw [mapT, mapH, selfDisp]; ring

/-- the self mean of a dense interval has bounded slope -/
theorem self_mean_slope (q : PTwo ℝ) {C A x : ℝ} (h : ∀ z, |z - x| ≤ A → deriv (condMean unitCoeff q q) z ≤ C) {y z : ℝ} (hy : |y - x| ≤ A) (hz : |z - x| ≤ A)
    (hyz : y ≤ z) : condMean unitCoeff q q z - condMean unitCoeff q q y ≤ C * (z - y) := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff q q
  have d (z : ℝ) := (hd.hasDerivAt_row (.inr rfl) z).2.1
  have k := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc y z) (f := condMean unitCoeff q q) (C := C)
    (fun z _ => (d z).continuousAt.continuousWithinAt) (fun z _ => (d z).differentiableAt.differentiableWithinAt) (fun w hw => by
      have hw := interior_subset hw
      obtain ⟨a1, a2⟩ := abs_le.1 hy
      obtain ⟨b1, b2⟩ := abs_le.1 hz
      exact h w (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩))
  exact k y (left_mem_Icc.2 hyz) z (right_mem_Icc.2 hyz) hyz

namespace RankData

/-- **lines 14021–14026**: the positions of the trimmed ranks lie in an interval of bounded length, and (sc:dense) holds at each of them -/
theorem low_dense : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ R κ : ℝ, 0 < ϑ ∧ 1 ≤ R ∧ 0 < κ ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Ioc (0 : ℝ) (1 / 2), ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ 1 → ∀ s ∈ trimmed S α u u' v',
      (∀ t ∈ trimmed S α u u' v', |q.meas.quantile s - q.meas.quantile t| ≤ R) ∧ S.DenseAt q R κ (q.meas.quantile s) s := by
  obtain ⟨α₁, hα₁, H1⟩ := middle_ranks
  obtain ⟨α₂, hα₂, H2⟩ := trim
  refine ⟨min α₁ α₂, by positivity, fun α hα hα' => ?_⟩
  obtain ⟨ϑ₁, C, hϑ₁, hC, hm⟩ := H1 α hα (hα'.trans (min_le_left _ _))
  obtain ⟨ϑ₂, D, hϑ₂, hD, ht⟩ := H2 α hα (hα'.trans (min_le_right _ _))
  have C0 : 0 < C := by linarith
  refine ⟨min ϑ₁ ϑ₂, 2 * (1 + D), C⁻¹ * C⁻¹, by positivity, by linarith, by positivity, fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, hm, ht a₀ C₀ 1 ha one_pos 5 le_rfl] with S hS hm ht q ν b₀ hb hq hcl h hh u u' v' a b hp hab
  have hν := hcl.hasGaussianMoment hS
  have hh1 : h ∈ Ioc (0 : ℝ) 1 := ⟨hh.1, by linarith [hh.2]⟩
  obtain ⟨u0, v1⟩ := hp.bounds
  have p1 := hp.mono hS (min_le_left _ _)
  have tr := ht q ν b₀ hb (.inl hq) hcl h hh1 u u' v' a b (hp.mono hS (min_le_right _ _))
  obtain ⟨len, -, -, hmid⟩ := hm u u' v' hp.rank u0 v1 p1.left p1.right
  have close : ∀ x y, a - h * D ≤ mapH q ν h x → mapH q ν h y ≤ b + h * D → x ≤ y → y - x ≤ 2 * (1 + D) := fun x y hx hy hxy => by
    have hm := condMean_monotone q hν hxy
    rw [mapH] at hx hy
    have k : h * condMean unitCoeff q ν x ≤ h * condMean unitCoeff q ν y := mul_le_mul_of_nonneg_left hm hh.1.le
    have k1 : h * D ≤ 1 / 2 * D := by gcongr; exact hh.2
    have k2 : (1 - h) * (y - x) ≤ 1 + D := by linarith
    have k3 : 1 / 2 * (y - x) ≤ (1 - h) * (y - x) := mul_le_mul_of_nonneg_right (by linarith [hh.2]) (by linarith)
    linarith
  intro s hs
  have hd : ∀ t ∈ trimmed S α u u' v', |q.meas.quantile s - q.meas.quantile t| ≤ 2 * (1 + D) := fun t ht => by
    rcases le_total (q.meas.quantile s) (q.meas.quantile t) with hst | hst
    · rw [abs_of_nonpos (by linarith)]; linarith [close _ _ (tr s hs).1 (tr t ht).2 hst]
    · rw [abs_of_nonneg (by linarith)]; exact close _ _ (tr t ht).1 (tr s hs).2 hst
  refine ⟨hd, ?_⟩
  obtain ⟨-, -, m1, -⟩ := hmid s hs
  have mE : S.mu u * C⁻¹ ≤ q.meas.real (Icc (q.meas.quantile s - 2 * (1 + D)) (q.meas.quantile s + 2 * (1 + D))) := by
    have p := mul_pos hα (hS.mu_pos u)
    have := rank_mass_le q (A := Icc (q.meas.quantile s - 2 * (1 + D)) (q.meas.quantile s + 2 * (1 + D))) (c := u' + α * S.mu u) (d := v' - α * S.mu u) measurableSet_Icc (by linarith) (by linarith) fun t ht => by
      obtain ⟨a1, a2⟩ := abs_le.1 (hd t ht)
      exact ⟨by linarith, by linarith⟩
    linarith
  rw [DenseAt]
  refine le_trans ?_ mE
  calc C⁻¹ * C⁻¹ * S.mu s ≤ C⁻¹ * C⁻¹ * (C * S.mu u) := by gcongr
    _ = _ := by field_simp

/-- **lines 14028–14040, (sc:coarse)** -/
theorem coarse : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ h₀ : ℝ, 0 < ϑ ∧ 0 < h₀ ∧ h₀ ≤ 1 / 2 ∧ ∀ a₀ C₀ : ℝ, 0 < a₀ →
    ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Ioc (0 : ℝ) h₀, ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ 1 → ∀ s ∈ trimmed S α u u' v', ∀ z : ℝ,
      (q.meas.quantile s ≤ z → (z - q.meas.quantile s) / 2 ≤ mapT q ν h z - mapT q ν h (q.meas.quantile s)) ∧
      (z ≤ q.meas.quantile s → (q.meas.quantile s - z) / 2 ≤ mapT q ν h (q.meas.quantile s) - mapT q ν h z) := by
  obtain ⟨α₀, hα₀, H⟩ := low_dense
  refine ⟨α₀, hα₀, fun α hα hα' => ?_⟩
  obtain ⟨α₁, hα₁, H1⟩ := middle_ranks
  obtain ⟨ϑ, R, κ, hϑ, hR, hκ, hd⟩ := H α hα hα'
  obtain ⟨C, hC, hb⟩ := dense_bounds hR hκ
  refine ⟨min ϑ α, (4 + 4 * C)⁻¹, by positivity, by positivity, by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith), fun a₀ C₀ ha => ?_⟩
  filter_upwards [big_valid, hd a₀ C₀ ha, hb] with S hS hd hb q ν b₀ hb0 hq hcl h hh u u' v' a b hp hab s hs z
  have hν := hcl.hasGaussianMoment hS
  have hh2 : (4 + 4 * C)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have h0 := hh.1
  have hk : h * (4 + 4 * C) ≤ 1 := by
    have := hh.2
    rwa [← one_div, le_div_iff₀ (by positivity)] at this
  obtain ⟨u0, v1⟩ := hp.bounds
  have p := mul_pos hα (hS.mu_pos u)
  have s01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨-, hD⟩ := hd q ν b₀ hb0 hq hcl h ⟨h0, hh.2.trans hh2⟩ u u' v' a b (hp.mono hS (min_le_left _ _)) hab s hs
  set x := q.meas.quantile s
  obtain ⟨b1, b2⟩ := hb q (spread_low S hS q.meas hb0 hq) x s (isRank_quantile s01) hD
  have slope {y z : ℝ} (hy : |y - x| ≤ 2 * R + 10) (hz : |z - x| ≤ 2 * R + 10) (hyz : y ≤ z) := self_mean_slope q (fun w hw => by
    linarith [(b2 w hw).1, abs_nonneg (selfDisp q w)]) hy hz hyz (C := C)
  have xx : |x - x| ≤ 2 * R + 10 := by rw [sub_self, abs_zero]; linarith
  -- the increment of the self mean
  have inc {y z : ℝ} (hyz : y ≤ z) (hx : y = x ∨ z = x) : h * (condMean unitCoeff q q z - condMean unitCoeff q q y) ≤ (z - y) / 2 := by
    rcases le_or_gt (z - y) 5 with h5 | h5
    · have ay : |y - x| ≤ 2 * R + 10 := by
        rcases hx with rfl | rfl
        · exact xx
        · rw [abs_of_nonpos (by linarith)]; linarith
      have az : |z - x| ≤ 2 * R + 10 := by
        rcases hx with rfl | rfl
        · rw [abs_of_nonneg (by linarith)]; linarith
        · exact xx
      have k := slope ay az hyz
      have k1 := mul_le_mul_of_nonneg_left k h0.le
      have k2 : h * (C * (z - y)) = h * C * (z - y) := by ring
      have k3 : h * C ≤ 1 / 2 := by nlinarith
      have k4 := mul_le_mul_of_nonneg_right k3 (sub_nonneg.2 hyz)
      linarith
    · have e : condMean unitCoeff q q z - condMean unitCoeff q q y = (z - y) - selfDisp q z + selfDisp q y := by rw [selfDisp, selfDisp]; ring
      have k : condMean unitCoeff q q z - condMean unitCoeff q q y ≤ 2 * (z - y) + 2 * C := by
        have m1 := b1 x
        rw [sub_self, abs_zero, zero_add] at m1
        rcases hx with rfl | rfl
        · have m2 := b1 z
          rw [abs_of_nonneg (by linarith : 0 ≤ z - x)] at m2
          rw [e]; linarith [neg_abs_le (selfDisp q z), le_abs_self (selfDisp q x)]
        · have m2 := b1 y
          rw [abs_of_nonpos (by linarith : y - x ≤ 0)] at m2
          rw [e]; linarith [neg_abs_le (selfDisp q x), le_abs_self (selfDisp q y)]
      have k1 := mul_le_mul_of_nonneg_left k h0.le
      have k2 : h * (2 * (z - y) + 2 * C) ≤ h * (4 + 4 * C) * ((z - y) / 2) := by
        have : h * (4 + 4 * C) * ((z - y) / 2) - h * (2 * (z - y) + 2 * C) = h * (2 * C * ((z - y) - 1)) := by ring
        have : 0 ≤ h * (2 * C * ((z - y) - 1)) := mul_nonneg h0.le (mul_nonneg (by positivity) (by linarith))
        linarith
      have k3 := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ (z - y) / 2)
      linarith
  have cm {y z : ℝ} (hyz : y ≤ z) : 0 ≤ h * (condMean unitCoeff q ν z - condMean unitCoeff q ν y) := mul_nonneg h0.le (sub_nonneg.2 (condMean_monotone q hν hyz))
  rw [mapT_eq_self, mapT_eq_self]
  constructor
  · intro hxz
    linarith [inc hxz (.inl rfl), cm hxz]
  · intro hxz
    linarith [inc hxz (.inr rfl), cm hxz]

end RankData
end SGF
