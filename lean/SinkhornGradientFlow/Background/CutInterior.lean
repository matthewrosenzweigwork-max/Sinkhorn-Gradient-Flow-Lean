module
public import SinkhornGradientFlow.Background.CutRowConcave
public import SinkhornGradientFlow.Background.CutRowGradient
import SinkhornGradientFlow.Background.CutRowInverse

/-! # A motion with interior critical sites

Manuscript, l. 6605-6611 (N142). The gradient at the moved sites is continuous in the motion and points inward on the spheres, so it has a common zero.
At a zero the projection inequality holds; conversely the inequality excludes the boundary and forces the gradient to vanish. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- **l. 6605–6611, (N142)**: the map to the projections has a fixed point, written as the projection inequality, and at every fixed point all
coordinates are interior and critical -/
theorem interior_critical_points (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ),
    (∃ X, D.IsMotion a X ∧ ∃ e, D.IsInverse χ a X e ∧ ∀ j ∈ D.ret a, ∀ y, ‖y - D.pos0 a j‖ ≤ D.r a →
        ⟪gradient (D.fX ϑ a X e) (D.pos a X j), y - D.pos a X j⟫ ≤ 0) ∧
      ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → (∀ j ∈ D.ret a, ∀ y, ‖y - D.pos0 a j‖ ≤ D.r a →
        ⟪gradient (D.fX ϑ a X e) (D.pos a X j), y - D.pos a X j⟫ ≤ 0) → ∀ j ∈ D.ret a, ‖X j‖ < D.r a ∧ gradient (D.fX ϑ a X e) (D.pos a X j) = 0 := by
  classical
  have hD := hF.ok
  have := hD.discrete
  have : Countable D.𝓛 := countable_of_Lindelof_of_discrete
  obtain ⟨c₁, hc₁, h⟩ := log_ratio_concave hF hR
  obtain ⟨_, hinv⟩ := inverse_heat hD hF.dim hF.symχ
  filter_upwards [gradient_continuous hF, h 1 one_pos, hinv, self_mem_nhdsWithin] with a h1 h2 h3 (ha : 0 < a)
  have hr := D.r_pos a
  -- the gradient points inward on the spheres
  have inward {X : Fin N × D.𝓛 → E d} (hX : D.IsMotion a X) {e : E d → ℝ} (he : D.IsInverse χ a X e) {j : Fin N × D.𝓛} (hj : j ∈ D.ret a) (hn : ‖X j‖ = D.r a) :
      ⟪X j, gradient (D.fX ϑ a X e) (D.pos a X j)⟫ < 0 := by
    have h4 := (h2 X hX e he j hj).2.2 (D.pos a X j) (by rw [Data.pos, add_sub_cancel_left, hn])
    have h5 : D.pos a X j - D.pos0 a j = X j := by rw [Data.pos, add_sub_cancel_left]
    rw [h5] at h4
    exact h4.1.trans_lt h4.2
  refine ⟨?_, fun X hX e he hproj j hj => ?_⟩
  · choose! e he using fun X hX => (h3 X hX).2.exists
    set F : Finset (Fin N × D.𝓛) := (hD.finite_ret ha).toFinset with hFdef
    have hmem (j : Fin N × D.𝓛) : j ∈ F ↔ j ∈ D.ret a := (hD.finite_ret ha).mem_toFinset
    have hS {X : Fin N × D.𝓛 → E d} (h5 : ∀ j, ‖X j‖ ≤ D.r a) (h6 : ∀ j ∉ F, X j = 0) : D.IsMotion a X := ⟨h5, fun j hj => h6 j fun h7 => hj ((hmem j).1 h7)⟩
    have hcont : ContinuousOn (fun X j => gradient (D.fX ϑ a X (e X)) (D.pos a X j)) {X : Fin N × D.𝓛 → E d | (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ F, X j = 0} := by
      refine continuousOn_pi.2 fun j Y hY => ?_
      refine tendsto_iff_seq_tendsto.2 fun X hX => ?_
      obtain ⟨h5, h6⟩ := tendsto_nhdsWithin_iff.1 hX
      -- the motions from some index on
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h6
      have h7 : Tendsto (fun n => X (n + n₀)) atTop (𝓝 Y) := h5.comp (tendsto_add_atTop_nat n₀)
      have mX (n : ℕ) : D.IsMotion a (X (n + n₀)) := hS (hn₀ _ (Nat.le_add_left _ _)).1 (hn₀ _ (Nat.le_add_left _ _)).2
      have mY : D.IsMotion a Y := hS hY.1 hY.2
      refine (tendsto_add_atTop_iff_nat n₀).1 ?_
      exact h1 (fun n => X (n + n₀)) Y (fun n => e (X (n + n₀))) (e Y) (fun n => D.pos a (X (n + n₀)) j) (D.pos a Y j) mX mY (fun n => (he _ (mX n)).1)
        (he Y mY).1 (fun i => (tendsto_pi_nhds.1 h7) i) ((tendsto_pi_nhds.1 h7 j).const_add (D.pos0 a j))
    obtain ⟨X, h5, h6, h7⟩ := Cut.exists_common_zero F hr hcont fun X h5 h6 j hj hn => by
      rw [real_inner_comm]
      exact inward (hS h5 h6) (he X (hS h5 h6)).1 ((hmem j).1 hj) hn
    refine ⟨X, hS h5 h6, e X, (he X (hS h5 h6)).1, fun j hj y _ => ?_⟩
    have h8 := h7 j ((hmem j).2 hj)
    beta_reduce at h8
    rw [h8, inner_zero_left]
  · have h5 := hproj j hj
    set G := gradient (D.fX ϑ a X e) (D.pos a X j) with hG
    have hlt : ‖X j‖ < D.r a := by
      refine lt_of_le_of_ne (hX.1 j) fun hn => ?_
      have h6 := h5 (D.pos0 a j) (by rw [sub_self, norm_zero]; exact hr.le)
      have h7 : D.pos0 a j - D.pos a X j = -X j := by rw [Data.pos]; abel
      rw [h7, inner_neg_right, real_inner_comm] at h6
      linarith [inward hX he hj hn]
    refine ⟨hlt, ?_⟩
    set τ := (D.r a - ‖X j‖) / (‖G‖ + 1) with hτ
    have hτ0 : 0 < τ := div_pos (sub_pos.2 hlt) (by positivity)
    have h6 := h5 (D.pos a X j + τ • G) (by
      have h7 : D.pos a X j + τ • G - D.pos0 a j = X j + τ • G := by rw [Data.pos]; abel
      have h8 : τ * ‖G‖ ≤ D.r a - ‖X j‖ := by
        rw [hτ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 hlt).le
      rw [h7]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hτ0.le]; linarith)
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h6
    have h7 : ‖G‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h6 hτ0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _)))

end SGF.Arr
