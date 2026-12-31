module
public import SinkhornGradientFlow.Violation.CrossTail
import SinkhornGradientFlow.Violation.ChainBasic

/-! # A return from the right tail forces a gap

Manuscript, Appendix B, lines 12524–12543. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

theorem moment_neg {a C : ℝ} {q : PTwo ℝ} (h : GaussianMomentLE a C q.meas) : GaussianMomentLE a C (negLaw q).meas := by
  rw [GaussianMomentLE, negLaw_meas, lintegral_map (by fun_prop) measurable_neg]
  simp only [norm_neg]
  exact h

/-- half of the mass of `q_j` lies within `C/τ` of the origin, l. 12537 -/
theorem half_mass {c : ℝ} (hc : 0 < c) (C : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ q₀ ν : PTwo ℝ, GaussianMomentLE (c * τ ^ 2) C q₀.meas →
    GaussianMomentLE (c * τ ^ 2) C ν.meas → ∀ h ∈ Icc (0 : ℝ) 1, ∀ j : ℕ, 1 / 2 ≤ (orbit ν q₀ h j).meas.real (Icc (-(R / τ)) (R / τ)) := by
  obtain ⟨C₁, c₁, C₁0, c₁0, I⟩ := iter_tail hc C
  have lim : Tendsto (fun R : ℝ => C₁ * Real.exp (-(c₁ * R ^ 2))) atTop (𝓝 (C₁ * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop c₁0)).const_mul _
  rw [mul_zero] at lim
  obtain ⟨R, R1, hR⟩ := ((eventually_ge_atTop 1).and (lim.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  refine ⟨R, R1, fun τ τ0 τ1 q₀ ν hq hν h hh j => ?_⟩
  have e : τ * (R / τ) = R := by field_simp
  have k1 := I τ τ0 τ1 q₀ ν hq hν h hh j (R / τ) (by rw [e]; exact R1)
  have k2 := I τ τ0 τ1 (negLaw q₀) (negLaw ν) (moment_neg hq) (moment_neg hν) h hh j (R / τ) (by rw [e]; exact R1)
  have e2 : (negLaw (orbit ν q₀ h j)).meas.real (Ici (R / τ)) = (orbit ν q₀ h j).meas.real (Iic (-(R / τ))) := by
    rw [negLaw_meas, map_measureReal_apply measurable_neg measurableSet_Ici]
    congr 1; ext x; exact le_neg
  rw [orbit_neg, e2] at k2
  rw [e] at k1 k2
  have k3 : (univ : Set ℝ) ⊆ Icc (-(R / τ)) (R / τ) ∪ (Ici (R / τ) ∪ Iic (-(R / τ))) := fun x _ => by
    rcases le_total x (R / τ) with h1 | h1
    · rcases le_total (-(R / τ)) x with h2 | h2
      · exact .inl ⟨h2, h1⟩
      · exact .inr (.inr h2)
    · exact .inr (.inl h1)
  have k4 := (measureReal_mono (μ := (orbit ν q₀ h j).meas) k3).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_univ] at k4
  linarith

/-- the bounds of l. 12528–12543 from the lower bound of `-B(y)` -/
theorem gap_bounds (q : PTwo ℝ) {y l R τ : ℝ} (τ0 : 0 < τ) (τ1 : τ ≤ 1) (hR : 1 ≤ R) (y0 : 0 < y) (l0 : 0 ≤ l) (h : l ≤ -selfDisp q y)
    (hm : 1 / 2 ≤ q.meas.real (Icc (-(R / τ)) (R / τ))) :
    factorSum q y ≤ Real.exp (-l ^ 2 / 2) ∧ l ≤ y + (R + 2) / τ ∧ q.meas.real (Icc (y - l / 2) (y + l / 2)) ≤ Real.exp (-(3 * l ^ 2 / 8)) := by
  have g1 : factorSum q y ≤ Real.exp (-l ^ 2 / 2) := by
    refine (factorSum_le_selfDisp q y).trans (Real.exp_le_exp.2 ?_)
    have := pow_le_pow_left₀ l0 h 2
    rw [neg_sq] at this; linarith
  refine ⟨g1, ?_, ?_⟩
  · by_contra! hcon
    have r0 : 0 < R / τ := by positivity
    have t2 : 2 ≤ 2 / τ := by rw [le_div_iff₀ τ0]; linarith
    rw [add_div] at hcon
    have k := factor_lower q (measurableSet_Icc (a := -(R / τ)) (b := R / τ)) (y := y) (d := y + R / τ) fun z hz => by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    have k1 : 1 / 2 ≤ Real.exp ((y + R / τ) ^ 2 / 2 + -l ^ 2 / 2) := by
      rw [Real.exp_add]; exact hm.trans (k.trans (mul_le_mul_of_nonneg_left g1 (Real.exp_pos _).le))
    have k2 : (y + R / τ) ^ 2 / 2 + -l ^ 2 / 2 ≤ -1 := by
      have : (y + R / τ + 2) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith
    have k3 := k1.trans (Real.exp_le_exp.2 k2)
    rw [Real.exp_neg, one_div, inv_le_inv₀ two_pos (Real.exp_pos _)] at k3
    linarith [Real.exp_one_gt_two]
  · have k := factor_lower q (measurableSet_Icc (a := y - l / 2) (b := y + l / 2)) (y := y) (d := l / 2) fun z hz => by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    refine (k.trans (mul_le_mul_of_nonneg_left g1 (Real.exp_pos _).le)).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring

/-- `H₀/τ³` is small relative to `R_τ` -/
theorem level_small {H₀ τ y A₀ : ℝ} (τ0 : 0 < τ) (τ1 : τ ≤ 1) (h : 1000 * H₀ * τ < 1) (hy : 1 / τ ^ 10 ≤ y) (hA : |A₀| ≤ H₀ / τ ^ 3) : |A₀| ≤ y / 1000 := by
  refine hA.trans ?_
  have k1 : 1 / τ ^ 4 ≤ y := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one τ0.le τ1 (by norm_num))).trans hy
  calc H₀ / τ ^ 3 = 1000 * H₀ * τ * (1 / τ ^ 4) / 1000 := by field_simp
    _ ≤ 1 * y / 1000 := by gcongr
    _ = _ := by rw [one_mul]

/-- **l. 12524–12543** with `C'` before `H₀`: it comes from the moment bound alone -/
theorem tail_gap_abs {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) : ∃ C' : ℝ, 0 < C' ∧ ∀ H₀ : ℝ, 0 < H₀ → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ →
    τ ≤ τ₀ → ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1,
      ∀ j : ℕ, firstTime τ ≤ j → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → y ≤ 4 * b → ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 → mapT (orbit ν q₀ h j) ν h y ≤ A₀ →
        let q := orbit ν q₀ h j; let l := condMean unitCoeff q ν y - A₀
        y / 10 ≤ l ∧ l ≤ -selfDisp q y ∧ factorSum q y ≤ Real.exp (-l ^ 2 / 2) ∧ l ≤ y + C' / τ ∧
        q.meas.real (Icc (y - l / 2) (y + l / 2)) ≤ Real.exp (-(3 * l ^ 2 / 8)) := by
  obtain ⟨R, R1, HR⟩ := half_mass hc C
  obtain ⟨t₁, t10, H⟩ := cross_tail (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz hξ hξ1
  refine ⟨R + 2, by linarith, fun H₀ hH => ?_⟩
  obtain ⟨τ₀, τ₀0, ev⟩ := exists_threshold ((ev_small 1 one_pos).and (ev_small (1000 * H₀) one_pos))
  refine ⟨min t₁ τ₀, by positivity, fun τ τ0 hτ U p P q₀ ν M b hU hP T h hh j hj y hy hyb A₀ hA hT => ?_⟩
  simp only [le_min_iff] at hτ
  obtain ⟨p1, p2⟩ := ev τ τ0 hτ.2
  have τ1 : τ ≤ 1 := by linarith
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have A1 := abs_le.1 (level_small τ0 τ1 p2 hy hA)
  have ct := (H τ τ0 hτ.1 U p P q₀ ν M b hU hP T h hh j hj y hy hyb).2
  have hm := HR τ τ0 τ1 q₀ ν T.source T.target h ⟨by linarith [hh.1], hh.2⟩ j
  intro q l
  have l1 : y / 10 ≤ l := by simp only [l, q]; linarith
  have l2 : l ≤ -selfDisp q y := by
    rw [mapT, mapH] at hT
    have h0 : 0 < h := by linarith [hh.1]
    have k1 : 0 ≤ (1 - h) * (y - A₀) := mul_nonneg (by linarith [hh.2]) (by linarith)
    have k2 : h * (l + selfDisp q y) ≤ 0 := by simp only [l, q]; linarith
    linarith [nonpos_of_mul_nonpos_right k2 h0]
  obtain ⟨g1, g2, g3⟩ := gap_bounds q τ0 τ1 R1 y0 (by linarith) l2 hm
  exact ⟨l1, l2, g1, g2, g3⟩

/-- **l. 12524–12543**: if `T(y) ≤ A₀`, then the self mean lies far to the right of `y`, and there is a gap around `y`. `l = 𝖢(y) - A₀` -/
theorem tail_gap {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) (hH : 0 < H₀) : ∃ C' τ₀ : ℝ, 0 < C' ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ →
    τ ≤ τ₀ → ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1,
      ∀ j : ℕ, firstTime τ ≤ j → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → y ≤ 4 * b → ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 → mapT (orbit ν q₀ h j) ν h y ≤ A₀ →
        let q := orbit ν q₀ h j; let l := condMean unitCoeff q ν y - A₀
        y / 10 ≤ l ∧ l ≤ -selfDisp q y ∧ factorSum q y ≤ Real.exp (-l ^ 2 / 2) ∧ l ≤ y + C' / τ ∧
        q.meas.real (Icc (y - l / 2) (y + l / 2)) ≤ Real.exp (-(3 * l ^ 2 / 8)) := by
  obtain ⟨C', C'0, H⟩ := tail_gap_abs (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz hξ hξ1
  obtain ⟨τ₀, τ₀0, H⟩ := H H₀ hH
  exact ⟨C', τ₀, C'0, τ₀0, H⟩

end RankData
end SGF
