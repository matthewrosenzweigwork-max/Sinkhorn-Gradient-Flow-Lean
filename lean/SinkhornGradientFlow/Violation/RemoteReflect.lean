module
public import SinkhornGradientFlow.Violation.CentreBranch
public import SinkhornGradientFlow.Violation.TargetRank
public import SinkhornGradientFlow.Independent.CoarseSamples
public import SinkhornGradientFlow.Violation.ChainBasic
public import SinkhornGradientFlow.Admissible.Gaussian

/-! # Reflection of the setting

Manuscript, Appendix B, lines 14664–14691. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- **l. 14664–14691**: all assumptions are preserved by reflection -/
theorem ok_neg {w : Cfg} {S' : RankData} (hS : w.S.Valid) (hS' : S'.Valid) (hr : w.S.IsReflection S') {A c₀ c C R₀ a₀ C₀ : ℝ} {P₂ : ℕ}
    (hw : w.Ok A c₀ c C R₀ P₂ a₀ C₀) : (w.neg S').Ok A c₀ c C R₀ P₂ a₀ C₀ ∧ (w.neg S').q = negLaw w.q ∧ (∀ y, (w.neg S').T (-y) = -w.T y) ∧
      |(w.neg S').xk + w.xk| ≤ w.bj w.k - w.aj w.k := by
  have hν := hw.data.gmoment hS
  obtain ⟨eo, hch⟩ := chain_neg hS hS' hr hν hw.chain
  have e : (w.neg S').q = negLaw w.q := eo w.k
  have hd : Data S' a₀ C₀ w.Γ (negLaw w.q₀) (negLaw w.ν) w.h := QuantileText.data_neg hS hS' hr hw.data
  have A0 : 0 < A := by
    have L0 : 0 ≤ w.L := by
      have k := hw.centre.half
      have : 0 ≤ (2 * w.L)⁻¹ := by linarith [k.1, k.2.1, k.2.2]
      linarith [inv_nonneg.1 this]
    have k2 := (hS.L_pos (w.uj w.k)).trans_le (hw.chain.scales w.k (by omega) (by omega) _ (.inl rfl)).2.2.2
    exact pos_of_mul_pos_left k2 L0
  have m0 := hw.chain.m_pos hS A0
  have x1 := x_mem A0 m0 hw.chain w.k (by omega) (by omega)
  have x2 := x_mem A0 m0 hch w.k (by omega) (by omega)
  refine ⟨⟨hd, fun j hj => ?_, hch, hw.enough, ?_, ?_⟩, e, fun y => ?_, ?_⟩
  · change S'.TestHigh R₀ P₂ (orbit (negLaw w.ν) (negLaw w.q₀) w.h j).meas
    rw [eo]; exact TestHigh.neg hS hS' hr (hw.test j hj)
  · rcases hw.late with ⟨h1, h2⟩ | h
    · refine .inl ⟨?_, ?_⟩
      · change negLaw w.q₀ = w.Γ
        rw [h1]; exact PTwo.ext_meas (gaussian_neg hw.data.gauss)
      · change negLaw w.ν = S'.P
        rw [h2]; exact (IsReflection.P_eq hr).symm
    · refine .inr ?_
      change ⌈1 / S'.τ ^ 2⌉₊ ≤ w.k
      rw [hr.2.1]; exact h
  · change Centre c C (w.neg S').q (negLaw w.ν) w.h w.m w.L (-w.bj (w.k + 1)) (-w.aj (w.k + 1)) (-w.bj w.k) (-w.aj w.k) (-w.x)
    rw [e]; exact hw.centre.neg hν
  · change mapT (w.neg S').q (negLaw w.ν) w.h (-y) = -mapT w.q w.ν w.h y
    rw [e]; exact mapT_neg hν y
  · change |(orbit (negLaw w.ν) (negLaw w.q₀) w.h w.k).meas.quantile (1 - w.ss) + (orbit w.ν w.q₀ w.h w.k).meas.quantile w.ss| ≤ _
    rw [abs_le]; constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]

end RankData
end SGF
