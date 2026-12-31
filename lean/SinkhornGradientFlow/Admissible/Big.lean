module
public import SinkhornGradientFlow.Scales.LocalScales
public import SinkhornGradientFlow.Modulus.RankIncrement

/-! # The regime of many cells and large `K`

Manuscript, Appendix B, lines 12229–12242: all estimates below hold for `n ≥ K₀` and `K ≥ K₀` with an absolute threshold `K₀`, uniformly in the
target and the step. "Eventually along `RankData.big`" is short for this. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
noncomputable section
namespace SGF
namespace RankData

/-- the filter of valid data with `n` and `K` large -/
@[expose] def big : Filter RankData := ⨅ K₀ : ℝ, 𝓟 {S | S.Valid ∧ K₀ ≤ S.n ∧ K₀ ≤ S.K}

theorem eventually_big {P : RankData → Prop} : (∀ᶠ S in big, P S) ↔ ∃ K₀ : ℝ, ∀ S : RankData, S.Valid → K₀ ≤ S.n → K₀ ≤ S.K → P S := by
  have h : Directed (· ≥ ·) fun K₀ : ℝ => {S : RankData | S.Valid ∧ K₀ ≤ S.n ∧ K₀ ≤ S.K} := fun a b =>
    ⟨max a b, fun S hS => ⟨hS.1, (le_max_left _ _).trans hS.2.1, (le_max_left _ _).trans hS.2.2⟩,
      fun S hS => ⟨hS.1, (le_max_right _ _).trans hS.2.1, (le_max_right _ _).trans hS.2.2⟩⟩
  rw [big, (hasBasis_iInf_principal h).eventually_iff]
  simp only [true_and, mem_setOf_eq, and_imp]

theorem eventually_of_large {P : RankData → Prop} (h : ∃ N₀ : ℕ, ∀ S : RankData, S.Valid → N₀ ≤ S.n → P S) : ∀ᶠ S in big, P S := by
  obtain ⟨N, h⟩ := h
  exact eventually_big.2 ⟨N, fun S hS hn _ => h S hS (by exact_mod_cast hn)⟩

theorem big_valid : ∀ᶠ S in big, S.Valid := eventually_big.2 ⟨0, fun _ hS _ _ => hS⟩

/-- the constant of the cell scales -/
@[expose] def cellConst : ℝ := exists_cellScales.choose

theorem one_le_cellConst : 1 ≤ cellConst := exists_cellScales.choose_spec.1

theorem big_cells : ∀ᶠ S in big, S.Valid ∧ S.CellScales cellConst := by
  obtain ⟨N, -, h⟩ := exists_cellScales.choose_spec.2
  exact eventually_of_large ⟨N, fun S hS hn => ⟨hS, h S hS hn⟩⟩

theorem tendsto_K : Tendsto K big atTop := tendsto_atTop.2 fun a => eventually_big.2 ⟨a, fun _ _ _ h => h⟩

theorem tendsto_n : Tendsto (fun S : RankData => (S.n : ℝ)) big atTop := tendsto_atTop.2 fun a => eventually_big.2 ⟨a, fun _ _ h _ => h⟩

/-- `L ≥ K`, so what holds for large numbers holds for all the local lengths -/
theorem eventually_L {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) : ∀ᶠ S in big, ∀ s, P (S.L s) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  filter_upwards [big_valid, tendsto_K.eventually_ge_atTop a] with S hS hK s
  exact ha _ (hK.trans (hS.mu_mul_L_sq s).2.1)

/-- `1/τ = n K` is large -/
theorem tendsto_inv_tau : Tendsto (fun S : RankData => S.τ⁻¹) big atTop := by
  refine tendsto_atTop_mono' big ?_ tendsto_n
  filter_upwards [big_valid, tendsto_K.eventually_ge_atTop 1] with S hS hK
  have h1 := hS.K_eq
  have h2 := hS.tau_pos
  have h3 := hS.n_pos
  rw [← one_div, le_div_iff₀ h2]
  nlinarith [mul_pos h3 h2]

end RankData
end SGF
