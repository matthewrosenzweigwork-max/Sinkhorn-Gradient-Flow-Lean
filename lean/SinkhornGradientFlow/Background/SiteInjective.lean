module
public import SinkhornGradientFlow.Background.GoodScale

/-! # The sites are distinct

Support for Proposition 5.5 (manuscript, Section 5.4, line 6300): the nodes of the cubature are distinct modulo the lattice,
so at small scales the moved sites are distinct. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [IsZLattice ℝ 𝓛] in
/-- the nodes are separated from each other and from the lattice -/
theorem exists_site_separation {w : Fin N → V} (hw : ∀ i j, i ≠ j → w i - w j ∉ 𝓛) :
    ∃ s > 0, ∀ p q : Fin N × 𝓛, p ≠ q → s ≤ ‖(w p.1 + (p.2 : V)) - (w q.1 + (q.2 : V))‖ := by
  have hcl : IsClosed (𝓛 : Set V) := AddSubgroup.isClosed_of_discrete (U := 𝓛.toAddSubgroup)
  have h1 : ∀ i j : Fin N, ∃ s > 0, ∀ l : 𝓛, (i = j → l ≠ 0) → s ≤ ‖w i - w j + (l : V)‖ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h2 : ({0}ᶜ : Set 𝓛)ᶜ ∈ 𝓝 (0 : 𝓛) := by rw [compl_compl]; exact mem_nhds_discrete.2 rfl
      obtain ⟨s, hs, h3⟩ := Metric.mem_nhds_iff.1 h2
      refine ⟨s, hs, fun l hl => ?_⟩
      by_contra hlt
      have h4 : l ∈ Metric.ball (0 : 𝓛) s := by
        rw [mem_ball_zero_iff]; simpa using hlt
      have h5 := h3 h4
      rw [compl_compl] at h5
      exact hl rfl h5
    · have h2 : (𝓛 : Set V)ᶜ ∈ 𝓝 (w j - w i) := hcl.isOpen_compl.mem_nhds (hw j i (Ne.symm hij))
      obtain ⟨s, hs, h3⟩ := Metric.mem_nhds_iff.1 h2
      refine ⟨s, hs, fun l _ => ?_⟩
      by_contra hlt
      have h4 : (l : V) ∈ Metric.ball (w j - w i) s := by
        rw [mem_ball_iff_norm, show (l : V) - (w j - w i) = w i - w j + l by abel]; exact not_le.1 hlt
      exact h3 h4 l.2
  choose s hs h2 using h1
  rcases isEmpty_or_nonempty (Fin N × Fin N) with he | he
  · exact ⟨1, one_pos, fun p => (he.false (p.1, p.1)).elim⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty fun k : Fin N × Fin N => s k.1 k.2, ?_, fun p q hpq => ?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun k _ => hs _ _
  · refine (Finset.inf'_le _ (Finset.mem_univ (p.1, q.1))).trans ?_
    have h3 := h2 p.1 q.1 (p.2 - q.2) fun h h0 => hpq (Prod.ext h (sub_eq_zero.1 h0))
    refine h3.trans_eq (congrArg norm ?_)
    push_cast; abel

namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N}

/-- at small scales the positions of the sites are distinct for all motions -/
theorem eventually_injective (hD : D.OK) :
    ∀ᶠ a in 𝓝[>] 0, ∀ X, D.IsMotion a X → Function.Injective (D.pos a X) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hβ := hD.β_pos
  obtain ⟨s, hs, hsep⟩ := exists_site_separation (𝓛 := 𝓛) hD.cubature.distinct
  have r1 := (rate_μ (D := D) ha).eventually_small ha hβ (show 0 < s / 8 by positivity)
  have r2 : Rate (𝓝[>] (0 : ℝ)) (fun a => a) D.β fun a => a⁻¹ * D.r a :=
    ((rate_inv ha).mul rate_r).mono (by
      have : (0 : ℝ) ≤ D.J := Nat.cast_nonneg _
      nlinarith)
  filter_upwards [r1, r2.eventually_small ha hβ (show 0 < s / 8 by positivity), hD.node, near hD ha, eventually_pos ha]
    with a h1 h2 h3 h4 h5 X hX p q hpq
  by_contra hne
  have h6 := hsep p q hne
  have h7 : a⁻¹ • D.pos a X p = a⁻¹ • D.pos a X q := by rw [hpq]
  rw [inv_smul_pos h5.ne', inv_smul_pos h5.ne'] at h7
  have h8 : ∀ j, ‖a⁻¹ • X j‖ ≤ s / 8 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h5).le]
    refine le_trans ?_ ((le_abs_self _).trans h2)
    have := hX.1 j
    have := (inv_pos.2 h5).le
    gcongr
  have h9 : ∀ k, ‖D.w' a k - D.w k‖ ≤ s / 8 := fun k => (h4 k).trans ((le_abs_self _).trans h1)
  have h10 : (D.w p.1 + (p.2 : V)) - (D.w q.1 + (q.2 : V)) =
      ((D.w' a q.1 - D.w q.1) - (D.w' a p.1 - D.w p.1)) + (a⁻¹ • X q - a⁻¹ • X p) := by
    have h11 := sub_eq_zero.2 h7
    rw [← sub_eq_zero, ← h11]; abel
  rw [h10] at h6
  have h12 := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)) |> h6.trans
  linarith [h8 p, h8 q, h9 p.1, h9 q.1]
end ArraySpec
end SGF
