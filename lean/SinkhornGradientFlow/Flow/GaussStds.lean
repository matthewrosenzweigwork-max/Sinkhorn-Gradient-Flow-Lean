module
public import SinkhornGradientFlow.Flow.GaussStep

/-! # The standard deviations of the iteration for a Gaussian target

Manuscript, l. 8559–8571 (`sc:gauss-iteration`): the recursion stays between `1` and `b`, is monotone and tends to `b`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the standard deviations of the iteration -/
def gaussStds (ε : Coeff) (b h : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => gaussNext ε b h (gaussStds ε b h k)

section
variable {ε : Coeff} {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1)
include hb hh hh1

theorem gaussStds_pos (k : ℕ) : 0 < gaussStds ε b h k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact gaussNext_pos ih hb hh hh1

theorem gaussNext_between {s : ℝ} (hs : 0 < s) : (s ≤ b → s ≤ gaussNext ε b h s ∧ gaussNext ε b h s ≤ b) ∧ (b ≤ s → b ≤ gaussNext ε b h s ∧ gaussNext ε b h s ≤ s) := by
  obtain ⟨x, -, hx, h1⟩ := exists_convex (ε := ε) (h := h) hs hb
  obtain ⟨h2, h3, h4⟩ := hasDerivAt_gaussCov (ε := ε) hx
  rw [h1, h2.deriv]
  set θ := h * (2 * x / √(ε.1 ^ 2 + 4 * x ^ 2))
  have h5 : θ ≤ 1 := by nlinarith
  have h6 : 0 ≤ θ := by positivity
  exact ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => ⟨by nlinarith, by nlinarith⟩⟩

/-- the standard deviations move monotonically towards `b` -/
theorem gaussStds_monotone : (Monotone (gaussStds ε b h) ∧ ∀ k, gaussStds ε b h k ≤ b) ∨ (Antitone (gaussStds ε b h) ∧ ∀ k, b ≤ gaussStds ε b h k) := by
  rcases le_total 1 b with h1 | h1
  · have h2 : ∀ k, gaussStds ε b h k ≤ b := fun k => by
      induction k with
      | zero => exact h1
      | succ k ih => exact ((gaussNext_between hb hh hh1 (gaussStds_pos hb hh hh1 k)).1 ih).2
    exact .inl ⟨monotone_nat_of_le_succ fun k => ((gaussNext_between hb hh hh1 (gaussStds_pos hb hh hh1 k)).1 (h2 k)).1, h2⟩
  · have h2 : ∀ k, b ≤ gaussStds ε b h k := fun k => by
      induction k with
      | zero => exact h1
      | succ k ih => exact ((gaussNext_between hb hh hh1 (gaussStds_pos hb hh hh1 k)).2 ih).1
    exact .inr ⟨antitone_nat_of_succ_le fun k => ((gaussNext_between hb hh hh1 (gaussStds_pos hb hh hh1 k)).2 (h2 k)).2, h2⟩

/-- a positive limit of the standard deviations equals `b`, l. 8565–8571 -/
theorem eq_of_tendsto_gaussStds {l : ℝ} (hl : 0 < l) (ht : Tendsto (gaussStds ε b h) atTop (𝓝 l)) : l = b := by
  have h1 : Tendsto (fun k => gaussNext ε b h (gaussStds ε b h k)) atTop (𝓝 (gaussNext ε b h l)) := by
    have hc : ContinuousAt (gaussNext ε b h) l := by
      have := (continuous_gaussCov (ε := ε)).comp (continuous_id.mul_const b)
      have := (continuous_gaussCov (ε := ε)).comp (continuous_pow 2)
      exact continuousAt_id.add ((continuousAt_const.div continuousAt_id hl.ne').mul (by fun_prop))
    exact hc.tendsto.comp ht
  have h2 := tendsto_nhds_unique h1 (ht.comp (tendsto_add_atTop_nat 1))
  have h3 : gaussCov ε (l * b) = gaussCov ε (l ^ 2) := by
    rw [gaussNext, add_eq_left, mul_eq_zero, sub_eq_zero] at h2
    exact h2.resolve_left (div_pos hh hl).ne'
  have h4 := gaussCov_eq (ε := ε) (l * b)
  rw [h3, gaussCov_eq] at h4
  have h5 : l ^ 2 = l * b := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h4
  exact mul_left_cancel₀ hl.ne' (by rw [← h5]; ring)

theorem tendsto_gaussStds : Tendsto (gaussStds ε b h) atTop (𝓝 b) := by
  rcases gaussStds_monotone (ε := ε) hb hh hh1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := tendsto_atTop_ciSup h1 ⟨b, by rintro _ ⟨k, rfl⟩; exact h2 k⟩
    have h4 : (1 : ℝ) ≤ ⨆ k, gaussStds ε b h k := ge_of_tendsto' h3 fun k => h1 (Nat.zero_le k)
    rwa [eq_of_tendsto_gaussStds hb hh hh1 (one_pos.trans_le h4) h3] at h3
  · have h3 := tendsto_atTop_ciInf h1 ⟨b, by rintro _ ⟨k, rfl⟩; exact h2 k⟩
    have h4 : b ≤ ⨅ k, gaussStds ε b h k := ge_of_tendsto' h3 h2
    rwa [eq_of_tendsto_gaussStds hb hh hh1 (hb.trans_le h4) h3] at h3

end

end SGF
