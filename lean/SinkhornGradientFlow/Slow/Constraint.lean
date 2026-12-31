module

public import SinkhornGradientFlow.Slow.Chain
public import SinkhornGradientFlow.Slow.Pairing

/-! # Proposition C.11: the rate of the constraints along the evolution (l. 18052) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the unit vector of the last coordinate -/
theorem exists_unit (J e e' : ℕ) : ∃ x₀ : Jt J e e', blocks x₀ = 0 ∧ lastCoord x₀ = 1 :=
  ⟨WithLp.toLp 2 (Sum.elim 0 fun _ => 1), rfl, rfl⟩

theorem jt_ext {x y : Jt J e e'} (h1 : blocks x = blocks y) (h2 : lastCoord x = lastCoord y) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ((norm_le_blocks_add _).trans (le_of_eq ?_)) (norm_nonneg _)
  rw [blocks_sub, lastCoord_sub, h1, h2, sub_self, sub_self, norm_zero, abs_zero, add_zero]

section run

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T)

theorem Run.last_eqn {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) : ∀ᵐ w ∂Λ.P, IntervalIntegrable (fun u => lastCoord ((R.st u).V w)) volume b c ∧
    ∀ u ∈ Icc b c, (R.st u).H w = (R.st b).H w + ∫ v in b..u, lastCoord ((R.st v).V w) := by
  let L : Jt J e e' →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := lastCoord, map_add' := lastCoord_add, map_smul' := lastCoord_smul }
  have hL : ∀ x, L x = lastCoord x := fun _ => rfl
  filter_upwards [R.eqn' hb hbc hc] with w hw
  refine ⟨⟨L.integrable_comp hw.1.1, L.integrable_comp hw.1.2⟩, fun u hu => ?_⟩
  have iu : IntervalIntegrable (fun u => (R.st u).V w) volume b u := hw.1.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)
  have h1 := L.intervalIntegral_comp_comm iu
  simp only [hL] at h1
  rw [State.H, State.H, hw.2 u hu, lastCoord_add, h1]

/-- the chain rule for the means of a smooth function at `(z_*, H)` -/
theorem Run.chain_pos {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) {f : Jt J e e' → ℝ} (hf : ContDiff ℝ 1 f) :
    IntervalIntegrable (fun u => ∫ w, lastCoord (gradient f (Λ.pos (R.st u).H w)) * lastCoord ((R.st u).V w) ∂Λ.P) volume b c ∧
      ∫ w, f (Λ.pos (R.st c).H w) ∂Λ.P - ∫ w, f (Λ.pos (R.st b).H w) ∂Λ.P = ∫ u in b..c, (∫ w, lastCoord (gradient f (Λ.pos (R.st u).H w)) * lastCoord ((R.st u).V w) ∂Λ.P) := by
  obtain ⟨x₀, b0, l0⟩ := exists_unit J e e'
  obtain ⟨l, ml, el⟩ := Λ.law.aemeasurable
  have mH : Measurable fun p : ℝ × Λ.Ω => (R.st p.1).H p.2 := continuous_lastCoord.measurable.comp R.measX
  have mX : Measurable (Function.uncurry fun u w => D.at' (l w).1 ((R.st u).H w)) :=
    measurable_at'.comp ((measurable_fst.comp (ml.comp measurable_snd)).prodMk mH)
  have mV : Measurable (Function.uncurry fun u w => lastCoord ((R.st u).V w) • x₀) := (continuous_lastCoord.measurable.comp R.measV).smul_const x₀
  obtain ⟨R₀, -, hR⟩ := bounded_uniform D Ccut t
  have bX : ∀ u ∈ Icc b c, ∀ᵐ w ∂Λ.P, ‖D.at' (l w).1 ((R.st u).H w)‖ ≤ D.Kz + R₀ := fun u _ => (hR s cs Λ (R.st u)).mono fun w hw =>
    (norm_le_blocks_add _).trans (add_le_add (norm_site_le _) ((abs_lastCoord_le ((R.st u).X w)).trans hw))
  have iV : Integrable (Function.uncurry fun u w => lastCoord ((R.st u).V w) • x₀) ((volume.restrict (Ioc b c)).prod Λ.P) :=
    ((R.integrable_V b c).norm.mono' (continuous_lastCoord.measurable.comp R.measV).aestronglyMeasurable (.of_forall fun p => abs_lastCoord_le _)).smul_const x₀
  have eqn : ∀ᵐ w ∂Λ.P, IntervalIntegrable (fun u => lastCoord ((R.st u).V w) • x₀) volume b c ∧
      ∀ u ∈ Icc b c, D.at' (l w).1 ((R.st u).H w) = D.at' (l w).1 ((R.st b).H w) + ∫ v in b..u, lastCoord ((R.st v).V w) • x₀ := by
    filter_upwards [R.last_eqn hb hbc hc] with w hw
    refine ⟨⟨Integrable.smul_const hw.1.1 x₀, Integrable.smul_const hw.1.2 x₀⟩, fun u hu => ?_⟩
    rw [intervalIntegral.integral_smul_const]
    refine jt_ext ?_ ?_
    · rw [blocks_add, blocks_smul, b0, smul_zero, add_zero]; rfl
    · rw [lastCoord_add, lastCoord_smul, l0, mul_one]
      exact hw.2 u hu
  have key := mean_chain (P := Λ.P) hbc mX mV bX iV eqn hf
  have e1 : ∀ u, ∫ w, ⟪gradient f (D.at' (l w).1 ((R.st u).H w)), lastCoord ((R.st u).V w) • x₀⟫ ∂Λ.P = ∫ w, lastCoord (gradient f (Λ.pos (R.st u).H w)) * lastCoord ((R.st u).V w) ∂Λ.P := fun u =>
    integral_congr_ae (el.mono fun w hw => by
      dsimp only
      rw [← hw, inner_eq, blocks_smul, b0, smul_zero, inner_zero_right, zero_add, lastCoord_smul, l0, mul_one]; rfl)
  have e2 : ∀ u, ∫ w, f (D.at' (l w).1 ((R.st u).H w)) ∂Λ.P = ∫ w, f (Λ.pos (R.st u).H w) ∂Λ.P := fun u => integral_congr_ae (el.mono fun w hw => by dsimp only; rw [← hw]; rfl)
  simp only [e1, e2] at key
  exact key

end run

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

omit hcs in
theorem Run.constraint {s : D.Selection} {Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (γ : s.idxR) :
    IntervalIntegrable (fun u => Λ.colAdj s (R.st u).H (fun w => lastCoord ((R.st u).V w)) γ) volume b c ∧
      Λ.m s (R.st c).H γ - Λ.m s (R.st b).H γ = ∫ u in b..c, Λ.colAdj s (R.st u).H (fun w => lastCoord ((R.st u).V w)) γ := by
  have h := R.chain_pos hb hbc hc (contDiff_monomialAt (γ : Ix J e e'))
  simp only [lastCoord_gradient_monomialAt] at h
  refine ⟨h.1, ?_⟩
  rw [Space.m, Space.m, Space.dAt, Space.dAt, sub_sub_sub_cancel_right]
  exact h.2

omit hcs in
/-- **l. 18052**: `ṁ = C(H)^* Ḣ`, integrated in time -/
theorem constraint_rate {Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ T) (γ : s.idxR) : Λ.m s (R.st c).H γ - Λ.m s (R.st b).H γ =
      ∫ u in b..c, Λ.colAdj s (R.st u).H (fun w => lastCoord ((R.st u).V w)) γ := by
  exact (R.constraint hb hbc hc γ).2

end SGF.SlowText.Data
