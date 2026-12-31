module
public import SinkhornGradientFlow.Violation.Comparable
public import SinkhornGradientFlow.Violation.Shortfall
public import SinkhornGradientFlow.Violation.RemoteReflect

/-! # No second preimage

Manuscript, Appendix B, lines 14654–14663 and 14992–14993. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- lines 14992–14993: no second preimage to the right -/
theorem right_excluded {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ y, w.x + w.L⁻¹ ≤ y → w.Range y →
      w.T y ∉ Icc (w.aj (w.k + 1)) (w.bj (w.k + 1)) := by
  intro a₀ C₀ ha
  have A0 : 0 < A := by linarith
  obtain ⟨c₁, h₁, H⟩ := ell hA hc₀ hc hC
  obtain ⟨C₁, hC₁, He⟩ := H R₀ hR P₂ hP
  obtain ⟨R, hR1, Hc⟩ := comparable hA hc₀ hc hC hR h₁ hC₁ (by norm_num : (2 : ℝ) / 3 < 1) le_rfl hP
  obtain ⟨Cf, hCf, Hf⟩ := fine_plus hA hc₀ hc hC hR h₁ hC₁ hR1 hP
  obtain ⟨c₂, hc₂, Hl⟩ := signed_lower hA hc₀ hc hC hR h₁ hC₁ hR1 hP
  filter_upwards [He a₀ C₀ ha, Hc a₀ C₀ ha, Hf a₀ C₀ ha, Hl a₀ C₀ ha, big_valid,
    far_large A0 h₁ ((Real.tendsto_log_atTop.eventually_gt_atTop (Cf / c₂)).and (eventually_ge_atTop 1))] with S He Hc Hf Hl hS Hlog w hwS hw y hy hr hT
  obtain ⟨-, -, hlong⟩ := He w hwS hw y hy hr
  have hlong := hlong hT
  set l := w.t y - w.cs - C₁ * w.L⁻¹
  have hlR := Hc w hwS hw y l hlong
  obtain ⟨g1, g2⟩ := Hlog (hwS ▸ hw.chain) l hlong.large
  have l0 : 0 < l := by linarith
  have m0 := Chain.m_pos (hwS ▸ hS : w.S.Valid) A0 hw.chain
  have k := (Hl w hwS hw y l hlong hlR).trans (((signed w.q y l).1 (by have := hlong.self; rwa [one_mul] at this)).trans (Hf w hwS hw y l hlong hlR))
  have s0 : 0 < √w.m := Real.sqrt_pos.2 m0
  have e0 := Real.exp_pos (-l ^ 2 / 2)
  have k2 : c₂ * Real.log l ≤ Cf := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < √w.m * Real.exp (-l ^ 2 / 2) / l)
    calc _ = c₂ * √w.m * (Real.log l / l) * Real.exp (-l ^ 2 / 2) := by ring
      _ ≤ _ := k
      _ = _ := by ring
  rw [div_lt_iff₀ hc₂] at g1
  linarith

theorem Cfg.Range.neg {w : Cfg} {S' : RankData} (hr : w.S.IsReflection S') {a₀ C₀ : ℝ} (hd : Data w.S a₀ C₀ w.Γ w.q₀ w.ν w.h) {y : ℝ} (h : w.Range y) :
    (w.neg S').Range (-y) := by
  rcases h with ⟨h1, h2⟩ | h
  · refine .inl ⟨?_, ?_⟩
    · change negLaw w.q₀ = w.Γ
      rw [h1]; exact PTwo.ext_meas (gaussian_neg hd.gauss)
    · change negLaw w.ν = S'.P
      rw [h2]; exact (IsReflection.P_eq hr).symm
  · refine .inr ?_
    change |-y| ≤ 1 / S'.τ ^ 10
    rw [abs_neg, hr.2.1]; exact h

/-- the ends of the branch are in the range -/
theorem ends_range {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → 1 ≤ w.L ∧ ∀ y, |y - w.x| ≤ w.L⁻¹ → w.Range y := by
  intro a₀ C₀ ha
  have A0 : 0 < A := by linarith
  obtain ⟨N, N0, H⟩ := late_centre (c := c) (C := C) hA hc₀ hR hP
  filter_upwards [H a₀ C₀ ha, big_valid, chain_large A0 (eventually_ge_atTop 1), tendsto_inv_tau.eventually_ge_atTop (N + 3)] with S H hS hL hu w hwS hw
  subst hwS
  have L1 := hL hw.chain
  have L0 : 0 < w.L := by linarith
  refine ⟨L1, fun y hy => ?_⟩
  rcases hw.late with h | h
  · exact .inl h
  refine .inr ?_
  have hx := x_mem A0 (hw.chain.m_pos hS A0) hw.chain w.k (by omega) (by omega)
  change w.xk ∈ _ at hx
  have h1 := hw.centre.half
  have Li : w.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have e : (2 * w.L)⁻¹ ≤ w.L⁻¹ := inv_anti₀ L0 (by linarith)
  have k := abs_le.1 (H w rfl hw h).1
  have hy := abs_le.1 hy
  set u := w.S.τ⁻¹ with hu'
  have u1 : 1 ≤ u := by linarith
  have u2 : 1 ≤ u ^ 2 := one_le_pow₀ u1
  have k3 : (N + 3) * u ^ 2 ≤ u ^ 10 := by
    calc _ ≤ u * u ^ 2 := by gcongr
      _ = u ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ u1 (by norm_num)
  rw [one_div, ← inv_pow, abs_le]
  constructor <;> linarith [hx.1, hx.2, h1.1, h1.2.2]

/-- by continuity `T` lies above `I` to the right of the branch -/
theorem right_above {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ y, w.x + w.L⁻¹ ≤ y → w.Range y → w.bj (w.k + 1) < w.T y := by
  intro a₀ C₀ ha
  have A0 : 0 < A := by linarith
  filter_upwards [right_excluded hA hc₀ hc hC hR hP a₀ C₀ ha, ends_range (c := c) (C := C) hA hc₀ hR hP a₀ C₀ ha, big_valid, chain_large A0 (eventually_gt_atTop (C / c))] with
    S H Hr hS hL w hwS hw y hy hr
  obtain ⟨L1, Hr⟩ := Hr w hwS hw
  have L0 : 0 < w.L := by linarith
  have Li : 0 < w.L⁻¹ := inv_pos.2 L0
  have big := hL (hwS ▸ hw.chain)
  rw [div_lt_iff₀ hc] at big
  by_contra hne
  push Not at hne
  set x₂ := w.x + w.L⁻¹ with hx₂
  have n2 : |x₂ - w.x| ≤ w.L⁻¹ := by rw [hx₂, add_sub_cancel_left, abs_of_pos Li]
  have k1 : w.bj (w.k + 1) < w.T x₂ := by
    have b1 := (abs_le.1 (hw.centre.slope x₂ n2).2).1
    have b2 := hw.centre.ends.1
    have hh := hw.data.step
    have b3 : -C ≤ w.h * selfDisp w.q x₂ := by nlinarith [hh.1, hh.2]
    change _ < mapT w.q w.ν w.h x₂
    rw [mapT]
    linarith
  have cont : Continuous w.T := continuous_mapT w.q (hw.data.gmoment (hwS ▸ hS)) w.h
  obtain ⟨z, hz, ez⟩ := intermediate_value_Icc' hy cont.continuousOn ⟨hne, k1.le⟩
  refine H w hwS hw z hz.1 ?_ (by rw [ez]; exact ⟨hw.chain.le (w.k + 1) le_rfl (by omega), le_rfl⟩)
  rcases hr with h | h
  · exact .inl h
  rcases Hr x₂ n2 with h' | h'
  · exact .inl h'
  · exact .inr (abs_le.2 ⟨(abs_le.1 h').1.trans hz.1, hz.2.trans (abs_le.1 h).2⟩)

/-- **l. 14654–14663 and 14992–14993**: no second preimage of `I` in the range of `y`, on either side; and by continuity `T` lies on the right side of `I` there -/
theorem no_second_preimage {A c₀ c C R₀ : ℝ} (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 1 ≤ C) (hR : 0 < R₀) {P₂ : ℕ} (hP : 43300 < P₂) :
    ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ w : Cfg, w.S = S → w.Ok A c₀ c C R₀ P₂ a₀ C₀ → ∀ y, w.Range y →
      (w.T y ∈ Icc (w.aj (w.k + 1)) (w.bj (w.k + 1)) → w.x - w.L⁻¹ < y ∧ y < w.x + w.L⁻¹) ∧
      (w.x + w.L⁻¹ ≤ y → w.bj (w.k + 1) < w.T y) ∧ (y ≤ w.x - w.L⁻¹ → w.T y < w.aj (w.k + 1)) := by
  intro a₀ C₀ ha
  filter_upwards [right_above hA hc₀ hc hC hR hP a₀ C₀ ha, big_reflect_pair (right_above hA hc₀ hc hC hR hP a₀ C₀ ha)] with S H H' w hwS hw y hr
  obtain ⟨hS, S', hS', hrf, H'⟩ := H'
  have r1 := fun hy : w.x + w.L⁻¹ ≤ y => H w hwS hw y hy hr
  have r2 : y ≤ w.x - w.L⁻¹ → w.T y < w.aj (w.k + 1) := fun hy => by
    subst hwS
    obtain ⟨o1, -, o2, -⟩ := ok_neg hS hS' hrf hw
    have := H' (w.neg S') rfl o1 (-y) (by change -w.x + w.L⁻¹ ≤ -y; linarith) (hr.neg hrf hw.data)
    rw [o2] at this
    change -w.aj (w.k + 1) < _ at this
    linarith
  refine ⟨fun hT => ⟨?_, ?_⟩, r1, r2⟩
  · by_contra hne
    linarith [r2 (not_lt.1 hne), hT.1]
  · by_contra hne
    linarith [r1 (not_lt.1 hne), hT.2]

end RankData
end SGF
