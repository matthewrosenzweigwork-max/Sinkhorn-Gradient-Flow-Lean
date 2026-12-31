module
public import SinkhornGradientFlow.Nested.MeshBasic
import SinkhornGradientFlow.Nested.CubatureOrder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # N216: the constants, the cubature and the symbols exist

Manuscript, l. 10025-10042: for `d ≥ 3` there are a cubature with interpolants of order `J = 1` and `n₀ / M_g ≤ 11/12`, and the
constants and the two cutoffs can be chosen for every `α₀` in `(√(11/12), 1)`, before `ε`, `v` and `L`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d : ℕ}

/-- radial cutoffs exist -/
theorem exists_symbol {s s' : ℝ} (hs : 0 < s) (h : s < s') : ∃ φ : E d → ℝ, IsSymbol φ s s' := by
  have hd : 0 < s' ^ 2 - s ^ 2 := by nlinarith
  refine ⟨fun ξ => Real.smoothTransition ((s' ^ 2 - ‖ξ‖ ^ 2) / (s' ^ 2 - s ^ 2)), ?_, fun ξ ξ' h => by simp only [h], fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ?_)
    have := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
    linarith
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    have := pow_le_pow_left₀ (hs.trans h).le hξ 2
    linarith

/-- **l. 10025–10042**: for `d ≥ 3` there are a cubature with `J = 1` and `n₀/M_g ≤ 11/12`, constants and symbols as in `Full`, for every `α₀` in
`(√(11/12), 1)`; they are chosen before `ε`, `v` and `L` -/
theorem exists_full (hd : 3 ≤ d) {α₀ : ℝ} (h1 : √(11 / 12) < α₀) (h2 : α₀ < 1) :
    ∃ (N : ℕ) (D : Par d N) (ϑ χ : E d → ℝ), Full D ϑ χ ∧ D.J = 1 ∧ D.n₀ / D.Mg ≤ 11 / 12 ∧ D.α₀ = α₀ := by
  obtain ⟨𝓛, h3, h4, N, w, om, hc, c, C, hc0, hC0, hev⟩ := unitCubatureOrder_of_three_le hd
  obtain ⟨δ, θ₀, θ₁, θ₂, B, L₁, b, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := exists_constants_of (n₀ := 11 / 12) (Mg := 1) (α₀ := α₀) 1 (by norm_num) (by norm_num)
    (by rwa [div_one])
  have hα : 0 < α₀ := (Real.sqrt_nonneg _).trans_lt h1
  classical
  let wt : ℝ → Fin N → E d := fun t => if h : ∃ (w' : Fin N → E d) (P : E d → ℝ), IsTrigPoly 𝓛 (11 / 12) (C * t⁻¹ ^ 1) P ∧
      ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (False → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2 then h.choose else w
  let P : ℝ → E d → ℝ := fun t => if h : ∃ (w' : Fin N → E d) (P : E d → ℝ), IsTrigPoly 𝓛 (11 / 12) (C * t⁻¹ ^ 1) P ∧
      ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (False → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2 then h.choose_spec.choose else 0
  have hq0 : 0 ≤ √(11 / 12) / α₀ := by positivity
  obtain ⟨ϑ, hϑ⟩ := exists_symbol (d := d) (s := θ₁) (s' := θ₂) (by linarith) c4
  obtain ⟨χ, hχ⟩ := exists_symbol (d := d) (s := δ / 2) (s' := δ) (by linarith) (by linarith)
  refine ⟨N, ⟨𝓛, w, om, wt, P, 1, 11 / 12, c, C, 1, α₀, δ, θ₀, θ₁, θ₂, B, L₁, b, 1⟩, ϑ, χ, ⟨⟨by omega, h3, h4, hc, by norm_num, hc0, hC0, ?_, hα, h2, c1, c2, c3, c4, c5,
    c6, c7, c8, c9, c10, one_pos⟩, hϑ, hχ⟩, rfl, by norm_num, rfl⟩
  filter_upwards [hev] with t ht
  have e1 : wt t = ht.choose := dite_eq_left ht
  have e2 : P t = ht.choose_spec.choose := dite_eq_left ht
  have hs := ht.choose_spec.choose_spec
  simp only [e1, e2]
  exact ⟨hs.1, fun i => ⟨(hs.2 i).1, (hs.2 i).2.2.1, (hs.2 i).2.2.2⟩⟩
end SGF.MeshText
