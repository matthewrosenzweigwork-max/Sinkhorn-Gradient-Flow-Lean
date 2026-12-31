module
public import SinkhornGradientFlow.Violation.TailEvent
import SinkhornGradientFlow.Violation.MassBeyond
import SinkhornGradientFlow.Violation.BarrierFar
import SinkhornGradientFlow.Violation.CrossFar
import SinkhornGradientFlow.Violation.ChainBasic
import SinkhornGradientFlow.Scales.Orders

/-! # No return from the tails

Manuscript, Appendix B, lines 12377–12391 and 12475–12575: (sc:barrierS). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the right tail -/
theorem barrier_right {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) (hH : 0 < H₀) (P₀ : ℕ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
      ∀ A₀ : ℝ, |A₀| ≤ H₀ / τ ^ 3 → τ ^ P₀ ≤ (orbit ν q₀ h j).meas.real (Ici A₀) → ∀ y : ℝ, 1 / τ ^ 10 ≤ y → A₀ < mapT (orbit ν q₀ h j) ν h y := by
  obtain ⟨t₁, t10, H1⟩ := cross_far (z₀ := z₀) (ξ₀ := ξ₀) hc hC
  obtain ⟨t₂, t20, H2⟩ := barrier_far (z₀ := z₀) (ξ₀ := ξ₀) hc hC hH P₀
  obtain ⟨t₃, t30, H3⟩ := cross_tail (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz hξ hξ1
  obtain ⟨t₄, t40, H4⟩ := mass_beyond (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz hξ hξ1 hH
  obtain ⟨t₅, t50, H5⟩ := level_le (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz (δ := 1 / 100) (κ := 1 / 9) (by norm_num) (by norm_num)
  obtain ⟨C', t₆, C'0, t60, H6⟩ := tail_gap (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz hξ hξ1 hH
  obtain ⟨τ₀, τ₀0, ev⟩ := exists_threshold ((ev_small 1 one_pos).and ((ev_small (1000 * H₀) one_pos).and (ev_small (1000 * C' + 9 * z₀) one_pos)))
  refine ⟨min (min t₁ (min t₂ t₃)) (min (min t₄ t₅) (min t₆ τ₀)), by positivity, fun τ τ0 hτ U p P q₀ ν M b hU hP T h hh j hj A₀ hA hq y hy => ?_⟩
  simp only [le_min_iff] at hτ
  obtain ⟨⟨u1, u2, u3⟩, ⟨u4, u5⟩, u6, u7⟩ := hτ
  obtain ⟨p1, p2, p3⟩ := ev τ τ0 u7
  have τ1 : τ ≤ 1 := by linarith
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) T.size.1
  by_cases hf : b / 2 ≤ y ∧ b - b ^ 2 / (32 * y) ≤ condMean unitCoeff (orbit ν q₀ h j) ν y
  · exact H2 τ τ0 u2 P q₀ ν M b T h hh j hj A₀ hA hq y hf.1 hf.2
  have hyb : y ≤ 4 * b := by
    by_contra! h4
    exact hf ⟨by linarith, (H1 τ τ0 u1 P q₀ ν M b T h hh j hj).2 y h4.le⟩
  have hf' : y < b / 2 ∨ condMean unitCoeff (orbit ν q₀ h j) ν y < b - b ^ 2 / (32 * y) := by
    by_contra! hn
    exact hf hn
  by_contra! hcon
  have k1 := (H3 τ τ0 u3 U p P q₀ ν M b hU hP T h hh j hj y hy hyb).2
  obtain ⟨k2, k3⟩ := H4 τ τ0 u4 U p P q₀ ν M b hU hP T h hh j hj y hy hyb hf' A₀ hA hcon
  obtain ⟨-, -, -, k4, -⟩ := H6 τ τ0 u6 U p P q₀ ν M b hU hP T h hh j hj y hy hyb A₀ hA hcon
  have A1 := abs_le.1 (level_small τ0 τ1 p2 hy hA)
  have y2 : 1 / τ ^ 2 ≤ y := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one τ0.le τ1 (by norm_num))) hy
  have big : (1000 * C' + 9 * z₀) / τ ≤ y := by
    refine le_trans ?_ y2
    rw [div_le_div_iff₀ τ0 (by positivity)]
    nlinarith
  have s1 : 1000 * (C' / τ) + 9 * (z₀ / τ) ≤ y := le_trans (le_of_eq (by ring)) big
  have q1 : 0 < C' / τ := by positivity
  have q2 : 0 < z₀ / τ := by positivity
  set t := condMean unitCoeff (orbit ν q₀ h j) ν y
  have k5 := H5 τ τ0 u5 U p P q₀ ν M b hU hP T h hh j hj (t + y / 1000) (by rw [← div_le_iff₀' τ0]; linarith) k2 (by rw [div_right_comm, div_le_iff₀ (by norm_num)]; linarith)
    _ k3
  linarith

/-- reflection of a rescaled law -/
theorem rescaled_neg {τ : ℝ} {p P : PTwo ℝ} (h : IsRescaled τ p P) : IsRescaled τ (negLaw p) (negLaw P) := by
  have hm : P.meas = p.meas.map fun x => x / τ := h
  rw [IsRescaled, negLaw_meas, negLaw_meas, hm, Measure.map_map measurable_neg (by fun_prop), Measure.map_map (by fun_prop) measurable_neg]
  congr 1; funext x; exact (neg_div τ x).symm

/-- **l. 12377–12391 and 12475–12575, (sc:barrierS)**: the event is assumed for the laws and for their reflections. The bound `τ₀` depends on `P₀` and `H₀`, neither on the
target nor on the sample sizes -/
theorem barrier {c C z₀ ξ₀ H₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 < z₀) (hξ : 0 < ξ₀) (hξ1 : ξ₀ ≤ 1 / 1000) (hH : 0 < H₀) (P₀ : ℕ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ (U : ℝ → ℝ) (p P q₀ ν : PTwo ℝ) (M : ℕ) (b b' : ℝ), IsRankTarget U p → IsRescaled τ p P → TailEvent c C z₀ ξ₀ τ P q₀ ν M b →
      TailEvent c C z₀ ξ₀ τ (negLaw P) (negLaw q₀) (negLaw ν) M b' → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j → Barrier τ H₀ P₀ (orbit ν q₀ h j) ν h := by
  obtain ⟨τ₀, τ₀0, H⟩ := barrier_right (z₀ := z₀) (ξ₀ := ξ₀) hc hC hz hξ hξ1 hH P₀
  refine ⟨τ₀, τ₀0, fun τ τ0 hτ U p P q₀ ν M b b' hU hP T T' h hh j hj A₀ hA => ⟨H τ τ0 hτ U p P q₀ ν M b hU hP T h hh j hj A₀ hA, fun hq y hy => ?_⟩⟩
  -- the left tail is the right tail of the reflected laws
  obtain ⟨p', hp', hU'⟩ := hU.exists_neg
  rw [negLaw_eq hp'] at hU'
  have hν : HasGaussianMoment ν.meas := hasGaussianMoment_of_le (by positivity) T.target
  have k := H τ τ0 hτ _ (negLaw p) (negLaw P) (negLaw q₀) (negLaw ν) M b' hU' (rescaled_neg hP) T' h hh j hj (-A₀) (by rwa [abs_neg]) (by
    rw [orbit_neg, negLaw_meas, map_measureReal_apply measurable_neg measurableSet_Ici]
    refine hq.trans (measureReal_mono fun x (hx : x ≤ A₀) => ?_)
    exact neg_le_neg hx) (-y) (by linarith)
  rw [orbit_neg, mapT_neg hν] at k
  linarith

end RankData
end SGF
