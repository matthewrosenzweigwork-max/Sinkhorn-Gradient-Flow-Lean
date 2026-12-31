module
public import SinkhornGradientFlow.Scales.Position

/-! # The two terminal cells against the local scales

Manuscript, lines 12934–12975: with `q(s) = p(τ Y_cl(s))^{1/3}`, the ordinary cell of `s` has length `≍ 1/(n q)` and mass
`≍ q²/n`, the slope of the potential is `O(n q)`, and `n q` is at least of the order of `√log n`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace SGF
namespace RankData

/-- the terminal cells: slope and mass -/
theorem end_cell_scales : ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ S : RankData, S.Valid → N₀ ≤ S.n →
    (C⁻¹ * (1 + deriv S.U (S.x (S.n - 1))) ≤ S.n * S.third 1 ∧ S.n * S.third 1 ≤ C * (1 + deriv S.U (S.x (S.n - 1))) ∧
      1 ≤ deriv S.U (S.x (S.n - 1)) ∧ C⁻¹ * S.mu 1 ≤ 1 - S.cut (S.n - 1) ∧ 1 - S.cut (S.n - 1) ≤ C * S.mu 1) ∧
    (C⁻¹ * (1 + -deriv S.U (S.x 1)) ≤ S.n * S.third 0 ∧ S.n * S.third 0 ≤ C * (1 + -deriv S.U (S.x 1)) ∧
      1 ≤ -deriv S.U (S.x 1) ∧ C⁻¹ * S.mu 0 ≤ S.cut 1 ∧ S.cut 1 ≤ C * S.mu 0) := by
  obtain ⟨C₃, hC₃, N₃, hN3, hlast⟩ := last_cut_order
  have fin {S : RankData} (hS : S.Valid) (hn3 : N₃ ≤ S.n) : C₃⁻¹ * (1 + deriv S.U (S.x (S.n - 1))) ≤ S.n * S.third 1 ∧
      S.n * S.third 1 ≤ C₃ * (1 + deriv S.U (S.x (S.n - 1))) ∧ 1 ≤ deriv S.U (S.x (S.n - 1)) ∧
      (Real.exp 2 * C₃)⁻¹ * S.mu 1 ≤ 1 - S.cut (S.n - 1) ∧ 1 - S.cut (S.n - 1) ≤ Real.exp 2 * C₃ * S.mu 1 := by
    have h := hS.target
    have h3 := hS.three_le
    have n0 := hS.n_pos
    obtain ⟨l0, l1, l2⟩ := hlast _ _ h _ hn3 _ hS.coordinate.cuts
    have e : S.pos 1 = S.x (S.n - 1) := hS.pos_high (hS.cut_lt_one (by omega)).le
    have eq : S.third 1 = lineDensity S.U (S.x (S.n - 1)) ^ (1 / 3 : ℝ) := by rw [third, e]
    have ec := hS.third_cube 1
    have hm : mode S.U ≤ S.x (S.n - 1) := by linarith [show mode S.U + 4 ≤ S.x (S.n - 1) from l0]
    have hb : 1 ≤ deriv S.U (S.x (S.n - 1)) := by
      have := (h.deriv_sub hm).1; rw [h.deriv_mode] at this; linarith [show mode S.U + 4 ≤ S.x (S.n - 1) from l0]
    change C₃⁻¹ * (1 + deriv S.U (S.x (S.n - 1))) ≤ S.n * lineDensity S.U (S.x (S.n - 1)) ^ (1 / 3 : ℝ) at l1
    change S.n * lineDensity S.U (S.x (S.n - 1)) ^ (1 / 3 : ℝ) ≤ C₃ * (1 + deriv S.U (S.x (S.n - 1))) at l2
    rw [← eq] at l1 l2
    refine ⟨l1, l2, hb, ?_⟩
    obtain ⟨t1, t2⟩ := h.tail_mass hm
    have ea := h.real_Iic_add (S.x (S.n - 1))
    rw [← hS.cut_real (by omega : 0 < S.n - 1) (by omega)] at ea
    have em : S.p.meas.real (Ioi (S.x (S.n - 1))) = 1 - S.cut (S.n - 1) := by linarith
    rw [em, ← e, ← ec] at t1 t2
    rw [← e] at l1 l2 hb
    rw [hS.mu_eq]
    set b := deriv S.U (S.pos 1)
    have hq := hS.third_pos 1
    set q := S.third 1
    have hC0 : 0 < C₃ := by linarith
    have hexp : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
    constructor
    · refine le_trans ?_ t1
      rw [mul_inv, ← Real.exp_neg, mul_assoc]
      gcongr
      rw [inv_mul_le_iff₀ hC0, mul_div_assoc', div_le_div_iff₀ n0 (by linarith)]
      rw [inv_mul_le_iff₀ hC0] at l1
      calc q ^ 2 * (1 + b) ≤ q ^ 2 * (C₃ * (S.n * q)) := by gcongr
        _ = _ := by ring
    · refine t2.trans ?_
      calc _ ≤ Real.exp 2 * (q ^ 3 / (1 + b)) := by gcongr
        _ ≤ Real.exp 2 * (C₃ * (q ^ 2 / S.n)) := by
            gcongr
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith) n0]
            calc q ^ 3 * S.n = q ^ 2 * (S.n * q) := by ring
              _ ≤ q ^ 2 * (C₃ * (1 + b)) := by gcongr
              _ = _ := by ring
        _ = _ := by ring
  have e2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hC30 : 0 < C₃ := by linarith
  have b : C₃ ≤ Real.exp 2 * C₃ := le_mul_of_one_le_left hC30.le e2
  have weak (S : RankData) (hS : S.Valid) (hn : N₃ ≤ S.n) : (Real.exp 2 * C₃)⁻¹ * (1 + deriv S.U (S.x (S.n - 1))) ≤ S.n * S.third 1 ∧
      S.n * S.third 1 ≤ Real.exp 2 * C₃ * (1 + deriv S.U (S.x (S.n - 1))) ∧ 1 ≤ deriv S.U (S.x (S.n - 1)) ∧
      (Real.exp 2 * C₃)⁻¹ * S.mu 1 ≤ 1 - S.cut (S.n - 1) ∧ 1 - S.cut (S.n - 1) ≤ Real.exp 2 * C₃ * S.mu 1 := by
    obtain ⟨k1, k2, k3, k4, k5⟩ := fin hS hn
    exact ⟨le_trans (by gcongr) k1, k2.trans (by gcongr), k3, k4, k5⟩
  refine ⟨Real.exp 2 * C₃, one_le_mul_of_one_le_of_one_le e2 hC₃, N₃, hN3, fun S hS hn => ⟨weak S hS hn, ?_⟩⟩
  have h3 := hS.three_le
  obtain ⟨S', hS', hr⟩ := hS.exists_reflection
  have hrn : S'.n = S.n := hr.1
  have f2 := weak S' hS' (by rw [hrn]; exact hn)
  have ex : S'.x (S'.n - 1) = -S.x 1 := by rw [hrn, hS.x_neg hS' hr (by omega), show S.n - (S.n - 1) = 1 by omega]
  rw [ex, hS.deriv_neg hS' hr, hS.third_neg hS' hr, hS.mu_neg hS' hr, sub_self, hrn, hS.cut_neg hS' hr (by omega), sub_sub_cancel,
    show S.n - (S.n - 1) = 1 by omega] at f2
  exact f2

end RankData
end SGF
