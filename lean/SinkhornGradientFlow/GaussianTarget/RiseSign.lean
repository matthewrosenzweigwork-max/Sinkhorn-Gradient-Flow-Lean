module
public import SinkhornGradientFlow.GaussianTarget.RiseTail
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The sign of the velocity at the outer atom

Remark 4.2 (`rise`) of the manuscript (lines 4282–4312): for a large threshold the velocity at `B` is negative when
`ε < 2` and positive when `ε ≥ 2`. The statement is about real numbers; `s` and `s'` stand for the diagonal
probabilities of the self plan at `B` and at `A`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- the number `m - (A + R s)` -/
@[expose] def outerVelocity (ε K s z : ℝ) : ℝ :=
  (∫ y, y * logit K (tailGap z / ε) y ∂gaussianReal 0 1) / tailMass z -
    (gaussianPDFReal 0 1 z / tailMass z - (1 - s) * tailGap z)

theorem outerVelocity_neg {ε : ℝ} (hε : 0 < ε) (h2 : ε < 2) : ∃ z, 8 ≤ z ∧ ∀ K s s' : ℝ, 0 < K → 0 ≤ s → s ≤ 1 →
    0 ≤ s' → s' ≤ 1 → (1 - tailMass z) * (1 - s') = tailMass z * (1 - s) →
    s * s' = (1 - s) * (1 - s') * Real.exp (tailGap z ^ 2 / ε) →
    ∫ y, logit K (tailGap z / ε) y ∂gaussianReal 0 1 = tailMass z → outerVelocity ε K s z < 0 := by
  set κ := 1 / ε - 1 / 2 with hκd
  have hκ : 0 < κ := by rw [hκd, sub_pos]; exact one_div_lt_one_div_of_lt hε h2
  set C := ε ^ 4 * ((√(2 * Real.pi))⁻¹) ^ 2 * Real.exp (-(2 * ε + 1)) with hC
  have hC0 : 0 < C := by positivity
  have hlim : Tendsto (fun x : ℝ => 256 / κ ^ 3 * ((κ * x ^ 2) ^ 3 * Real.exp (-(κ * x ^ 2)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hκ)).const_mul (256 / κ ^ 3)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hC0))
  refine ⟨max 8 (max ε x₀), le_max_left _ _, fun K s s' hK hs hs1 hs' hs1' h3 h4 h5 => ?_⟩
  set z := max 8 (max ε x₀)
  have hz8 : 8 ≤ z := le_max_left _ _
  have hzε : ε ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have hzx : x₀ ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hw, hw4, hwφ, hφe, hB, hzR, -⟩ := tail_facts hz8
  have hφ := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hR : 0 < tailGap z := by linarith
  have hlast := hx₀ _ (hzx.trans hzR)
  rw [outerVelocity]
  set w := tailMass z
  set R := tailGap z
  set φ := gaussianPDFReal 0 1 z
  set I := ∫ y, y * logit K (R / ε) y ∂gaussianReal 0 1
  have hh1 : ε / R ≤ 1 := by rw [div_le_one hR]; linarith
  have hgap := cross_gap hK (div_pos hR hε) (z := z) (h := ε / R) (by field_simp) (by linarith) h5
  by_contra hV
  rw [not_lt] at hV
  have h6 : φ - I ≤ w * (1 - s) * R := by
    have : I / w - (φ / w - (1 - s) * R) = (I - φ + w * (1 - s) * R) / w := by field_simp; ring
    rw [this, le_div_iff₀ hw] at hV
    linarith
  set P := 1 - s
  have hP : 0 ≤ P := by linarith
  have h7 : w * P ^ 2 * Real.exp (R ^ 2 / ε) ≤ 1 := by
    have h8 : w * P ^ 2 * Real.exp (R ^ 2 / ε) = (1 - w) * (s * s') := by
      rw [h4]; linear_combination -(P * Real.exp (R ^ 2 / ε)) * h3
    rw [h8]
    have : s * s' ≤ 1 := mul_le_one₀ hs1 hs' hs1'
    nlinarith [mul_nonneg hs hs']
  have h9 : ((ε / R) ^ 2 / 16 * gaussianPDFReal 0 1 (z + ε / R)) ^ 2 ≤ (w * P * R) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)) (hgap.trans h6) 2
  have h10 : (w * P * R) ^ 2 ≤ Real.exp (-(z ^ 2 / 2)) * R ^ 2 * Real.exp (-(R ^ 2 / ε)) := by
    have h11 : w * P ^ 2 ≤ Real.exp (-(R ^ 2 / ε)) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]; exact h7
    have h12 : w ≤ Real.exp (-(z ^ 2 / 2)) :=
      hwφ.trans ((div_le_self hφ.le (by linarith)).trans hφe)
    calc (w * P * R) ^ 2 = w * R ^ 2 * (w * P ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h13 : (gaussianPDFReal 0 1 (z + ε / R)) ^ 2 ≥
      ((√(2 * Real.pi))⁻¹) ^ 2 * Real.exp (-(2 * ε + 1)) * Real.exp (-z ^ 2) := by
    rw [gaussianPDFReal_zero_one', mul_pow, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
    gcongr
    have h14 : z * (ε / R) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hR]; nlinarith
    have h15 : (ε / R) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hh1
    push_cast
    nlinarith
  have h16 : C * Real.exp (-z ^ 2) ≤ 256 * R ^ 6 * (Real.exp (-(z ^ 2 / 2)) * Real.exp (-(R ^ 2 / ε))) := by
    calc C * Real.exp (-z ^ 2) = ε ^ 4 * (((√(2 * Real.pi))⁻¹) ^ 2 * Real.exp (-(2 * ε + 1)) * Real.exp (-z ^ 2)) := by
          rw [hC]; ring
      _ ≤ ε ^ 4 * gaussianPDFReal 0 1 (z + ε / R) ^ 2 := by gcongr
      _ = 256 * R ^ 4 * ((ε / R) ^ 2 / 16 * gaussianPDFReal 0 1 (z + ε / R)) ^ 2 := by field_simp; ring
      _ ≤ 256 * R ^ 4 * (Real.exp (-(z ^ 2 / 2)) * R ^ 2 * Real.exp (-(R ^ 2 / ε))) := by
          gcongr; exact h9.trans h10
      _ = _ := by ring
  have h17 : C ≤ 256 * R ^ 6 * Real.exp (-(κ * R ^ 2)) := by
    have h18 : Real.exp (-(z ^ 2 / 2)) * Real.exp (-(R ^ 2 / ε)) ≤ Real.exp (-(κ * R ^ 2)) * Real.exp (-z ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : z ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hzR 2
      have h19 : κ * R ^ 2 = R ^ 2 / ε - R ^ 2 / 2 := by rw [hκd]; ring
      rw [h19]
      linarith
    have h20 := h16.trans (mul_le_mul_of_nonneg_left h18 (by positivity))
    rw [← mul_assoc] at h20
    exact le_of_mul_le_mul_right h20 (Real.exp_pos _)
  refine absurd (h17.trans (le_of_eq ?_)) (not_le.2 hlast)
  field_simp

theorem outerVelocity_pos {ε : ℝ} (h2 : 2 ≤ ε) : ∃ z, 8 ≤ z ∧ ∀ K s s' : ℝ, 0 < K → 0 ≤ s → s ≤ 1 →
    0 ≤ s' → s' ≤ 1 → (1 - tailMass z) * (1 - s') = tailMass z * (1 - s) →
    s * s' = (1 - s) * (1 - s') * Real.exp (tailGap z ^ 2 / ε) →
    ∫ y, logit K (tailGap z / ε) y ∂gaussianReal 0 1 = tailMass z → 0 < outerVelocity ε K s z := by
  have hε : 0 < ε := by linarith
  have he : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hz8 : 8 ≤ 8 * ε * Real.exp 4 := by nlinarith
  refine ⟨8 * ε * Real.exp 4, hz8, fun K s s' hK hs hs1 hs' hs1' h3 h4 h5 => ?_⟩
  set z := 8 * ε * Real.exp 4 with hz
  obtain ⟨hw, hw4, hwφ, hφe, hB, hzR, hR2⟩ := tail_facts hz8
  have hφ := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hR : 0 < tailGap z := by linarith
  have hgap : tailGap z = gaussianPDFReal 0 1 z / tailMass z + gaussianPDFReal 0 1 z / (1 - tailMass z) := rfl
  rw [outerVelocity]
  set w := tailMass z
  set R := tailGap z
  set φ := gaussianPDFReal 0 1 z
  have h6 : w * Real.exp (R ^ 2 / 2) ≤ 1 / (8 * ε) := by
    calc w * Real.exp (R ^ 2 / 2) ≤ Real.exp (-(z ^ 2 / 2)) / z * Real.exp (z ^ 2 / 2 + 4) := by
          have : w ≤ Real.exp (-(z ^ 2 / 2)) / z := hwφ.trans (by gcongr)
          gcongr
          linarith
      _ = Real.exp 4 / z := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      _ = 1 / (8 * ε) := by rw [hz]; field_simp
  have h7 : 1 / (8 * ε) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h8 : Real.exp (R ^ 2 / ε) ≤ Real.exp (R ^ 2 / 2) := by gcongr
  have h9 : Real.exp ((R / ε) ^ 2) ≤ Real.exp (R ^ 2 / 2) := by
    rw [div_pow]
    gcongr
    nlinarith
  have hsq := integral_logit_sq_le hK hw h5 (by nlinarith)
  have hs2 : s ≤ 1 / (4 * ε) := by
    have h10 : s * ((1 - w) * s') = w * (1 - s) ^ 2 * Real.exp (R ^ 2 / ε) := by
      linear_combination (1 - w) * h4 + (1 - s) * Real.exp (R ^ 2 / ε) * h3
    have h11 : 1 / 2 ≤ (1 - w) * s' := by nlinarith
    have h12 : w * (1 - s) ^ 2 * Real.exp (R ^ 2 / ε) ≤ 1 / (8 * ε) := by
      refine le_trans ?_ h6
      have : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      calc _ ≤ w * 1 * Real.exp (R ^ 2 / 2) := by gcongr
        _ = _ := by ring
    have h13 : s * (1 / 2) ≤ 1 / (8 * ε) := le_trans (by gcongr) (h10.le.trans h12)
    calc s = 2 * (s * (1 / 2)) := by ring
      _ ≤ 2 * (1 / (8 * ε)) := by gcongr
      _ = _ := by field_simp; norm_num
  rw [integral_id_mul_logit hK, h5]
  set J := ∫ y, logit K (R / ε) y ^ 2 ∂gaussianReal 0 1
  have h14 : R / ε / 2 ≤ R / ε * (w - J) / w := by
    rw [le_div_iff₀ hw]
    have : 0 < R / ε := by positivity
    nlinarith
  have h15 : 0 < φ / (1 - w) := div_pos hφ (by linarith)
  have h16 : s * R ≤ R / ε / 4 := by
    calc s * R ≤ 1 / (4 * ε) * R := by gcongr
      _ = _ := by field_simp
  have h17 : 0 < R / ε := by positivity
  have h18 : (1 - s) * R = R - s * R := by ring
  rw [h18]
  linarith

theorem exists_outerVelocity_ne {ε : ℝ} (hε : 0 < ε) : ∃ z, 8 ≤ z ∧ ∀ K s s' : ℝ, 0 < K → 0 ≤ s → s ≤ 1 →
    0 ≤ s' → s' ≤ 1 → (1 - tailMass z) * (1 - s') = tailMass z * (1 - s) →
    s * s' = (1 - s) * (1 - s') * Real.exp (tailGap z ^ 2 / ε) →
    ∫ y, logit K (tailGap z / ε) y ∂gaussianReal 0 1 = tailMass z → outerVelocity ε K s z ≠ 0 := by
  rcases lt_or_ge ε 2 with h | h
  · obtain ⟨z, hz, H⟩ := outerVelocity_neg hε h
    exact ⟨z, hz, fun K s s' a b c d e f g i => (H K s s' a b c d e f g i).ne⟩
  · obtain ⟨z, hz, H⟩ := outerVelocity_pos h
    exact ⟨z, hz, fun K s s' a b c d e f g i => (H K s s' a b c d e f g i).ne'⟩

end SGF
