module
public import SinkhornGradientFlow.Violation.Span
public import SinkhornGradientFlow.RankEstimate.RowMoments

/-! # Steps of size at least one half: a position with a large variance

Manuscript, Appendix B, lines 14082–14118: (sc:trimcompressed), (sc:dense) at `x_*`, and (sc:mainbranch). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the lower bound of (sc:secant) increases with the standard deviation -/
theorem secant_mono_sd {σ l C d : ℝ} (hC : 0 < C) (hd : 0 < d) (hl : 0 < l) (h : l ≤ σ) : l ^ 2 * d / (1 + C * l * d) ≤ σ ^ 2 * d / (1 + C * σ * d) := by
  have hσ := hl.trans_le h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k1 : l ^ 2 ≤ σ ^ 2 := by gcongr
  have k2 : l ^ 2 * σ ≤ σ ^ 2 * l := by nlinarith [mul_pos hl hσ]
  have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ C * d)
  have k4 : l ^ 2 * (1 + C * σ * d) ≤ σ ^ 2 * (1 + C * l * d) := by linarith
  calc l ^ 2 * d * (1 + C * σ * d) = d * (l ^ 2 * (1 + C * σ * d)) := by ring
    _ ≤ d * (σ ^ 2 * (1 + C * l * d)) := by gcongr
    _ = _ := by ring

/-- solving (sc:secant) for the distance -/
theorem secant_solve {σ C d w : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hd : 0 ≤ d) (hw : 2 * (w * C) ≤ σ) (h : σ ^ 2 * d / (1 + C * σ * d) ≤ w) : σ ^ 2 * d ≤ 2 * w := by
  rw [div_le_iff₀ (by positivity)] at h
  have k := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ σ * d)
  have e : σ * (σ * d) = σ ^ 2 * d := by ring
  linarith

theorem hasDerivAt_mapT (q : PTwo ℝ) {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) (h x : ℝ) :
    HasDerivAt (mapT q ν h) (1 + h * (deriv (condMean unitCoeff q ν) x - deriv (condMean unitCoeff q q) x)) x := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff q ν
  obtain ⟨f', g', hd'⟩ := exists_isDualPair unitCoeff q q
  have c1 := (hd.hasDerivAt_row (.inl hν) x).2.1.differentiableAt.hasDerivAt
  have c2 := (hd'.hasDerivAt_row (.inr rfl) x).2.1.differentiableAt.hasDerivAt
  have e : mapT q ν h = fun x => x + h * (condMean unitCoeff q ν x - condMean unitCoeff q q x) := funext fun x => mapT_eq_self q ν h x
  rw [e]
  exact (hasDerivAt_id x).add ((c1.sub c2).const_mul h)

namespace RankData

/-- **lines 14082–14103**: a position `x = X(s₀)` with `σ(x) ≥ θ L`, (sc:trimcompressed), and (sc:dense) at `x` -/
theorem branch_point : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ θ B κ ρ₀ : ℝ, 0 < ϑ ∧ 0 < θ ∧ 0 < B ∧ 0 < κ ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
    ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas →
      CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ R₀ * S.L u →
        ∃ s₀ ∈ trimmed S α u u' v', let x := q.meas.quantile s₀
          θ * S.L u ≤ rowSd q S.P x ∧ (∀ s ∈ trimmed S α u u' v', |q.meas.quantile s - x| ≤ B * (R₀ + (S.L u)⁻¹) / S.L u) ∧
          (∀ s, IsRank q.meas x s → S.DenseAt q 1 κ x s) ∧ (ν = S.P ∨ |x| ≤ 1 / S.τ ^ 10 / 2) ∧
          a - B ≤ mapH q ν h x ∧ mapH q ν h x ≤ b + B ∧
          ∀ y t, IsRank q.meas y t → |y - x| ≤ 1 → S.mu t ≤ B * S.mu u ∧ S.mu u ≤ B * S.mu t := by
  obtain ⟨α₂, hα₂, H2⟩ := trim
  obtain ⟨α₃, hα₃, H3⟩ := large_variance
  obtain ⟨α₄, hα₄, H4⟩ := middle_ranks
  obtain ⟨M, hM, hsec⟩ := cross_secant
  refine ⟨min α₂ (min α₃ α₄), by positivity, fun α hα hα' => ?_⟩
  have hα34 := hα'.trans (min_le_right _ _)
  obtain ⟨ϑ₂, D, hϑ₂, hD, ht⟩ := H2 α hα (hα'.trans (min_le_left _ _))
  obtain ⟨ϑ₃, θ, hϑ₃, hθ, hv⟩ := H3 α hα (hα34.trans (min_le_left _ _))
  obtain ⟨ϑ₄, C, hϑ₄, hC, hm⟩ := H4 α hα (hα34.trans (min_le_right _ _))
  have C0 : 0 < C := by linarith
  have c1 := one_le_cellConst
  set G := (cellConst ^ (3 + 1)) ^ 2 with hG
  have G0 : 0 < G := by positivity
  refine ⟨min ϑ₂ (min ϑ₃ ϑ₄), θ, D + (4 * D + 4) / θ ^ 2 + G * C, C⁻¹ * (G * C)⁻¹, min 1 (min (θ / 4) (θ / (8 * M))), by positivity, hθ, by positivity, by positivity,
    by positivity, min_le_left _ _, fun R₀ hR₀ hR P₂ hP a₀ C₀ ha => ?_⟩
  have hαC : 0 < α / C := by positivity
  obtain ⟨-, -, -, -, -, hint⟩ := interior_tail ha C₀
  have hR1 := hR.trans (min_le_left _ _)
  have hR2 : R₀ ≤ θ / 4 := (hR.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hR3 : R₀ ≤ θ / (8 * M) := (hR.trans (min_le_right _ _)).trans (min_le_right _ _)
  filter_upwards [big_cells, ht a₀ C₀ R₀ ha hR₀ P₂ hP, hv a₀ C₀ R₀ ha hR₀ P₂ hP, hm, hsec a₀ C₀, hint _ hαC, spread_high hR₀ (by omega : 2 ≤ P₂),
    eventually_L (eventually_ge_atTop (1 + 4 * D / θ + 8 * M * (D + 1) / θ + 2 * ((4 * D + 4) / θ ^ 2)))]
    with S hS ht hv hm hsec hin hsp hL q ν hq hcl h hh u u' v' a b hp hab
  obtain ⟨hS, hc⟩ := hS
  have hν := hcl.hasGaussianMoment hS
  have h0 : 0 < h := by linarith [hh.1]
  have hh1 : h ∈ Ioc (0 : ℝ) 1 := ⟨h0, hh.2⟩
  obtain ⟨u0, v1⟩ := hp.bounds
  have p34 := hp.mono hS (min_le_right _ _)
  have p3 := p34.mono hS (min_le_left _ _)
  have p4 := p34.mono hS (min_le_right _ _)
  have tr := ht q ν 1 (by norm_num) (.inr hq) hcl h hh1 u u' v' a b (hp.mono hS (min_le_left _ _))
  obtain ⟨len, -, -, hmid⟩ := hm u u' v' hp.rank u0 v1 p4.left p4.right
  have l0 := hS.L_pos u
  have m0 := hS.mu_pos u
  have big := hL u
  have r1 : 0 < 4 * D / θ := by positivity
  have r2 : 0 < 8 * M * (D + 1) / θ := by positivity
  have r3 : 0 < (4 * D + 4) / θ ^ 2 := by positivity
  have b1 : 4 * D ≤ θ * S.L u := by
    have : 4 * D / θ ≤ S.L u := by linarith
    rw [div_le_iff₀ hθ] at this; linarith
  have b2 : 8 * M * (D + 1) ≤ θ * S.L u := by
    have : 8 * M * (D + 1) / θ ≤ S.L u := by linarith
    rw [div_le_iff₀ hθ] at this; linarith
  have b3 : R₀ * S.L u ≤ θ / 4 * S.L u := by gcongr
  have b4 : 8 * M * (R₀ * S.L u) ≤ θ * S.L u := by
    rw [le_div_iff₀ (by positivity)] at hR3
    have := mul_le_mul_of_nonneg_right hR3 l0.le
    linarith
  -- the cross means of the trimmed positions
  have hdiam : ∀ x y, a - h * D ≤ mapH q ν h x → mapH q ν h y ≤ b + h * D → x ≤ y → condMean unitCoeff q ν y - condMean unitCoeff q ν x ≤ 2 * (R₀ * S.L u) + 2 * D :=
    fun x y hx hy hxy => by
      rw [mapH] at hx hy
      have k : 0 ≤ (1 - h) * (y - x) := mul_nonneg (by linarith [hh1.2]) (by linarith)
      have k0 : 0 ≤ R₀ * S.L u := by positivity
      have k1 : R₀ * S.L u ≤ h * (2 * (R₀ * S.L u)) := by nlinarith [hh.1]
      exact le_of_mul_le_mul_left (by linarith : h * (condMean unitCoeff q ν y - condMean unitCoeff q ν x) ≤ h * (2 * (R₀ * S.L u) + 2 * D)) h0
  have hdiam' : ∀ s ∈ trimmed S α u u' v', ∀ t ∈ trimmed S α u u' v',
      |condMean unitCoeff q ν (q.meas.quantile s) - condMean unitCoeff q ν (q.meas.quantile t)| ≤ 2 * (R₀ * S.L u) + 2 * D := fun s hs t ht => by
    rcases le_total (q.meas.quantile s) (q.meas.quantile t) with hst | hst
    · have := condMean_monotone q hν hst
      rw [abs_of_nonpos (by linarith)]; linarith [hdiam _ _ (tr s hs).1 (tr t ht).2 hst]
    · have := condMean_monotone q hν hst
      rw [abs_of_nonneg (by linarith)]; exact hdiam _ _ (tr t ht).1 (tr s hs).2 hst
  obtain ⟨s₀, hs, hσ⟩ := hv q ν 1 (by norm_num) (.inr hq) hcl u u' v' hp.rank u0 v1 p3.left p3.right
    fun s hs t ht => (hdiam' s hs t ht).trans (by linarith)
  obtain ⟨s01, hi, m1, m2, -⟩ := hmid s₀ hs
  have hx : ν = S.P ∨ |q.meas.quantile s₀| ≤ 1 / S.τ ^ 10 / 2 := by
    rcases hcl with e | ⟨-, hg, -⟩
    · exact .inl e
    · exact .inr (hin q hg _ s₀ (isRank_quantile s01) hi).le
  -- (sc:trimcompressed)
  have near : ∀ s ∈ trimmed S α u u' v', |q.meas.quantile s - q.meas.quantile s₀| ≤ (4 * D + 4) / θ ^ 2 * (R₀ + (S.L u)⁻¹) / S.L u ∧
      |q.meas.quantile s - q.meas.quantile s₀| ≤ 1 := fun s hs' => by
    set σ := rowSd q S.P (q.meas.quantile s₀) with hσ'
    have σ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
    set w := 2 * (R₀ * S.L u) + 2 * D + 2 with hw
    have hwM : 2 * (w * M) ≤ σ := by
      refine le_trans ?_ hσ
      linarith
    have solve (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) (hd : d ≤ |q.meas.quantile s - q.meas.quantile s₀|) : d ≤ (4 * D + 4) / θ ^ 2 * (R₀ + (S.L u)⁻¹) / S.L u := by
      have k := (hsec q ν hcl _ hx (q.meas.quantile s)).1 d hd0 hd1 hd
      have k3 : Real.exp (-(1 / S.τ ^ 40)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := hS.tau_pos
        have : 0 < 1 / S.τ ^ 40 := by positivity
        linarith)
      have k1 := secant_solve hM σ0 hd0.le hwM (by linarith [hdiam' s hs' s₀ hs])
      have k2 : (θ * S.L u) ^ 2 * d ≤ 2 * w := le_trans (by gcongr) k1
      have k4 : d ≤ 2 * w / (θ * S.L u) ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
      refine k4.trans ?_
      have k5 : 2 * w = 4 * (R₀ * S.L u) + (4 * D + 4) := by rw [hw]; ring
      have k6 : 2 * w ≤ (4 * D + 4) * (R₀ * S.L u + 1) := by
        rw [k5]
        have : 0 ≤ D * (R₀ * S.L u) := by positivity
        linarith
      calc 2 * w / (θ * S.L u) ^ 2 ≤ (4 * D + 4) * (R₀ * S.L u + 1) / (θ * S.L u) ^ 2 := by gcongr
        _ = _ := by field_simp
    have small : (4 * D + 4) / θ ^ 2 * (R₀ + (S.L u)⁻¹) / S.L u < 1 := by
      rw [div_lt_one l0]
      have k1 : (S.L u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc _ ≤ (4 * D + 4) / θ ^ 2 * (1 + 1) := by gcongr
        _ < _ := by linarith
    rcases (abs_nonneg (q.meas.quantile s - q.meas.quantile s₀)).eq_or_lt with h0 | h0
    · rw [← h0]; exact ⟨by positivity, by norm_num⟩
    rcases le_or_gt |q.meas.quantile s - q.meas.quantile s₀| 1 with h1 | h1
    · exact ⟨solve _ h0 h1 le_rfl, h1⟩
    · exact absurd (solve 1 one_pos le_rfl h1.le) (not_le.2 small)
  have scal : ∀ y t, IsRank q.meas y t → |y - q.meas.quantile s₀| ≤ 1 → S.mu t ≤ G * C * S.mu u ∧ S.mu u ≤ G * C * S.mu t := fun y t hy h1 => by
    have n := hsp q.meas hq _ _ _ _ hy (isRank_quantile s01) h1
    have n1 := hc.near_mu hS n
    have n2 := hc.near_mu hS n.symm
    constructor
    · calc _ ≤ G * S.mu s₀ := n1
        _ ≤ G * (C * S.mu u) := by gcongr
        _ = _ := by ring
    · calc _ ≤ C * S.mu s₀ := m2
        _ ≤ C * (G * S.mu t) := by gcongr
        _ = _ := by ring
  obtain ⟨t1, t2⟩ := tr s₀ hs
  have hhD : h * D ≤ D := mul_le_of_le_one_left hD.le hh1.2
  have GC : 0 < G * C := by positivity
  refine ⟨s₀, hs, hσ, fun s hs' => (near s hs').1.trans ?_, fun s hs' => ?_, hx, by linarith, by linarith, fun y t hy h1 => ?_⟩
  · gcongr; linarith
  · rw [DenseAt]
    have p := mul_pos hα m0
    have k := rank_mass_le q (A := Icc (q.meas.quantile s₀ - 1) (q.meas.quantile s₀ + 1)) (c := u' + α * S.mu u) (d := v' - α * S.mu u) measurableSet_Icc (by linarith)
      (by linarith) fun t ht => by
        obtain ⟨a1, a2⟩ := abs_le.1 (near t ht).2
        exact ⟨by linarith, by linarith⟩
    refine le_trans ?_ (len.trans k)
    have k1 := (scal _ s hs' (by simp)).1
    calc C⁻¹ * (G * C)⁻¹ * S.mu s ≤ C⁻¹ * (G * C)⁻¹ * (G * C * S.mu u) := by gcongr
      _ = _ := by field_simp
  · obtain ⟨k1, k2⟩ := scal y t hy h1
    have k3 : G * C ≤ D + (4 * D + 4) / θ ^ 2 + G * C := by linarith
    exact ⟨k1.trans (by gcongr), k2.trans (mul_le_mul_of_nonneg_right k3 (hS.mu_pos t).le)⟩

/-- **lines 14103–14118, (sc:mainbranch)**, from a large variance and (sc:dense) at `x` -/
theorem branch_slope {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.Spread q.meas 3 →
    CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ x s u : ℝ, IsRank q.meas x s → S.DenseAt q 1 κ x s → (ν = S.P ∨ |x| ≤ 1 / S.τ ^ 10 / 2) →
      θ * S.L u ≤ rowSd q S.P x →
        (∀ z, |z - x| ≤ (S.L u)⁻¹ → c * S.L u ^ 2 ≤ deriv (mapT q ν h) z ∧ c * S.L u ≤ rowSd q S.P z ∧ |selfDisp q z| ≤ C) ∧
        (∀ y, x + (S.L u)⁻¹ ≤ y → c * S.L u ≤ condMean unitCoeff q ν y - condMean unitCoeff q ν x) ∧
        ∀ y, y ≤ x - (S.L u)⁻¹ → c * S.L u ≤ condMean unitCoeff q ν x - condMean unitCoeff q ν y := by
  obtain ⟨M, hM, hsec⟩ := cross_secant
  obtain ⟨N, hN, hsd⟩ := exists_secant
  obtain ⟨C, hC, hb⟩ := dense_bounds le_rfl hκ
  set c₁ := (θ⁻¹ + N)⁻¹ with hc₁
  have c10 : 0 < c₁ := by positivity
  set c₂ := θ ^ 2 / (1 + M * θ) with hc₂
  have c20 : 0 < c₂ := by positivity
  refine ⟨min c₁ (min (c₁ ^ 2 / 4) (c₂ / 2)), C, by positivity, hC, fun a₀ C₀ => ?_⟩
  filter_upwards [big_valid, hsec a₀ C₀, hb, eventually_L (eventually_ge_atTop (1 + 2 * (1 + C) / c₁ ^ 2 + 4 / c₂))] with S hS hsec hb hL q ν hsp hcl h hh x s u hx hd hr hσ
  have hν := hcl.hasGaussianMoment hS
  have l0 := hS.L_pos u
  have big := hL u
  have r1 : 0 < 2 * (1 + C) / c₁ ^ 2 := by positivity
  have r2 : 0 < 4 / c₂ := by positivity
  have L1 : 1 ≤ S.L u := by linarith
  have b1 : 2 * (1 + C) ≤ c₁ ^ 2 * S.L u ^ 2 := by
    have k : 2 * (1 + C) / c₁ ^ 2 ≤ S.L u ^ 2 := le_trans (by linarith) (le_self_pow₀ L1 two_ne_zero)
    rw [div_le_iff₀ (by positivity)] at k; linarith
  have b2 : 4 ≤ c₂ * S.L u := by
    have k : 4 / c₂ ≤ S.L u := by linarith
    rw [div_le_iff₀ c20] at k; linarith
  have hL1 : (S.L u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have iL : 0 < (S.L u)⁻¹ := by positivity
  obtain ⟨g1, -, g3, -⟩ := hsd (q := q) (P := S.P) (by have := hS.tau_pos; positivity) (hS.target.isStronglyLogConcave hS.tau_pos hS.rescaled)
  have k3 : Real.exp (-(1 / S.τ ^ 40)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := hS.tau_pos
    have : 0 < 1 / S.τ ^ 40 := by positivity
    linarith)
  obtain ⟨-, hself⟩ := hb q hsp x s hx hd
  have sec (y : ℝ) (hy : (S.L u)⁻¹ ≤ |y - x|) : min c₁ (min (c₁ ^ 2 / 4) (c₂ / 2)) * S.L u ≤ |condMean unitCoeff q ν y - condMean unitCoeff q ν x| := by
    have k := (hsec q ν hcl x hr y).1 _ iL hL1 hy
    have k1 := secant_mono_sd hM iL (by positivity) hσ
    have e : (θ * S.L u) ^ 2 * (S.L u)⁻¹ / (1 + M * (θ * S.L u) * (S.L u)⁻¹) = c₂ * S.L u := by rw [hc₂]; field_simp
    rw [e] at k1
    have k2 : min c₁ (min (c₁ ^ 2 / 4) (c₂ / 2)) * S.L u ≤ c₂ / 2 * S.L u := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨fun z hz => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hz1 : |z - x| ≤ 1 := hz.trans hL1
    have sz := (g1 z).1
    have s1 : c₁ * S.L u ≤ rowSd q S.P z := by
      have a1 := (abs_le.1 (g3 x z)).2
      have a2 : (rowSd q S.P x)⁻¹ ≤ (θ * S.L u)⁻¹ := inv_anti₀ (by positivity) hσ
      have a3 : N * |z - x| ≤ N * (S.L u)⁻¹ := by gcongr
      have a4 : (rowSd q S.P z)⁻¹ ≤ (c₁ * S.L u)⁻¹ := by
        have e : (c₁ * S.L u)⁻¹ = (θ * S.L u)⁻¹ + N * (S.L u)⁻¹ := by rw [mul_inv, hc₁, inv_inv, mul_inv]; ring
        linarith
      exact (inv_le_inv₀ sz (by positivity)).1 a4
    obtain ⟨d1, d2⟩ := hself z (by linarith)
    have d3 := abs_nonneg (selfDisp q z)
    refine ⟨?_, le_trans (by gcongr; exact min_le_left _ _) s1, by linarith⟩
    rw [(hasDerivAt_mapT q hν h z).deriv]
    have k := (abs_le.1 ((hsec q ν hcl x hr z).2 hz1)).1
    have s2 : c₁ ^ 2 * S.L u ^ 2 ≤ rowSd q S.P z ^ 2 := by rw [← mul_pow]; gcongr
    have s3 : c₁ ^ 2 * S.L u ^ 2 / 2 ≤ deriv (condMean unitCoeff q ν) z - deriv (condMean unitCoeff q q) z := by linarith
    have s4 : min c₁ (min (c₁ ^ 2 / 4) (c₂ / 2)) * S.L u ^ 2 ≤ c₁ ^ 2 / 4 * S.L u ^ 2 := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
    have s5 : 1 / 2 * (c₁ ^ 2 * S.L u ^ 2 / 2) ≤ h * (deriv (condMean unitCoeff q ν) z - deriv (condMean unitCoeff q q) z) :=
      mul_le_mul hh.1 s3 (by positivity) (by linarith [hh.1])
    linarith
  · have k := sec y (by rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [abs_of_nonneg (by linarith [condMean_monotone q hν (by linarith : x ≤ y)])] at k
  · have k := sec y (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [abs_of_nonpos (by linarith [condMean_monotone q hν (by linarith : y ≤ x)])] at k
    linarith

end RankData
end SGF
