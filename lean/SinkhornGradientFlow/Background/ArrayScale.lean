module
public import SinkhornGradientFlow.Background.ArrayNodes
public import SinkhornGradientFlow.Background.Truncation

/-! # The retained sites

Support for Proposition 5.5 (manuscript, Section 5.4, "The finite array", from line 6480). The retained sites are the
nodes `a (w_i + λ)` in a ball. They lie in one cell of the torus, all other sites of the periodic array are outside the
ball, and every point is close to a retained site, up to its distance from the ball. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}

open Classical in
/-- the retained sites: the indices `(i, λ)` in the cell with `|a (w_i + λ)| ≤ R` -/
def retained (n : ℕ) (a R : ℝ) (w : Fin N → V) : Finset (Fin N × 𝓛) :=
  (Finset.univ.image fun p : Fin N × (κ → Fin (2 * n)) => (p.1, cellPt b n p.2)).filter
    fun j => ‖a • (w j.1 + (j.2 : V))‖ ≤ R

/-- the position of a site with motion `X` -/
def nodeSite (a : ℝ) (w : Fin N → V) (X : Fin N × 𝓛 → V) (j : Fin N × 𝓛) : V := a • (w j.1 + (j.2 : V)) + X j

variable [FiniteDimensional ℝ V] [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

omit [DecidableEq κ] in
/-- the coordinates of a lattice point are bounded by its norm -/
theorem exists_repr_le : ∃ C > 0, ∀ (x : 𝓛) (j : κ), |(b.repr x j : ℝ)| ≤ C * ‖(x : V)‖ := by
  let B := b.ofZLatticeBasis ℝ
  let f : V →L[ℝ] (κ → ℝ) := (B.equivFun : V →ₗ[ℝ] κ → ℝ).toContinuousLinearMap
  refine ⟨‖f‖ + 1, by positivity, fun x j => ?_⟩
  have h1 : f (x : V) j = (b.repr x j : ℝ) := by
    simp [f, B, Module.Basis.equivFun_apply, b.ofZLatticeBasis_repr_apply ℝ 𝓛 x j]
  rw [← h1, ← Real.norm_eq_abs]
  calc _ ≤ ‖f x‖ := norm_le_pi_norm _ j
    _ ≤ ‖f‖ * ‖(x : V)‖ := f.le_opNorm _
    _ ≤ _ := by gcongr; linarith

/-- every point is at bounded distance from the lattice -/
theorem exists_cover (𝓛 : Submodule ℤ V) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] :
    ∃ C > 0, ∀ y : V, ∃ x : 𝓛, ‖(x : V) - y‖ ≤ C := by
  let b₀ := Module.Free.chooseBasis ℤ 𝓛
  let B := b₀.ofZLatticeBasis ℝ
  refine ⟨∑ i, ‖B i‖ + 1, by positivity, fun y => ?_⟩
  have h : ((ZSpan.floor B y : Submodule.span ℤ (Set.range B)) : V) ∈ 𝓛 :=
    (Module.Basis.ofZLatticeBasis_span ℝ 𝓛 b₀).le (ZSpan.floor B y).2
  refine ⟨⟨_, h⟩, ?_⟩
  have h1 := ZSpan.norm_fract_le B y
  rw [ZSpan.fract_apply] at h1
  rw [norm_sub_rev]; linarith

/-- geometry of the retained sites, for a large cell -/
theorem exists_scale (W : ℝ) (hW : 0 ≤ W) : ∃ Cn ≥ 1, ∃ Cc > 0, ∀ (n : ℕ) (a R r : ℝ) (w : Fin N → V)
    (X : Fin N × 𝓛 → V), 0 < a → (∀ i, ‖w i‖ ≤ W) → 0 ≤ r → r ≤ R → a * Cc ≤ R → Cn * (R / a + 1) ≤ n →
      (∀ j, ‖X j‖ ≤ r) → (∀ j ∉ retained b n a R w, X j = 0) →
      (∀ j, j ∈ retained b n a R w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ R) ∧
      (∀ (p : Fin N × (κ → Fin (2 * n))) (l : 𝓛), ¬ (l = 0 ∧ (p.1, cellPt b n p.2) ∈ retained b n a R w) →
        R ≤ ‖nodePos b n a w X p + (2 * n * a) • (l : V)‖) ∧
      ∀ (i : Fin N) (y : V), ∃ x : 𝓛, (i, x) ∈ retained b n a R w ∧
        ‖nodeSite a w X (i, x) - y‖ ≤ max (‖y‖ - R) 0 + 2 * (a * Cc) + r := by
  classical
  obtain ⟨C, hC, hrepr⟩ := exists_repr_le b
  obtain ⟨C', hC', hcov⟩ := exists_cover 𝓛
  refine ⟨C * (2 + W) + 1, by nlinarith, C' + 1, by linarith, fun n a R r w X ha hw hr hrR haR hn hX hX0 => ?_⟩
  have hR : 0 ≤ R := hr.trans hrR
  have hRa : 0 ≤ R / a := by positivity
  -- points of norm at most `2R` belong to the cell
  have hsmall : ∀ (i : Fin N) (x : 𝓛), ‖a • (w i + (x : V))‖ ≤ 2 * R → ∀ j, |b.repr x j| < n := by
    intro i x hx j
    rw [norm_smul, Real.norm_of_nonneg ha.le, mul_comm, ← le_div_iff₀ ha] at hx
    have h1 : ‖(x : V)‖ ≤ 2 * R / a + W := by
      have h2 := norm_sub_le (w i + (x : V)) (w i)
      rw [add_sub_cancel_left] at h2
      linarith [hw i]
    have h3 := hrepr x j
    have h4 : (|b.repr x j| : ℝ) < n := by
      calc _ ≤ C * (2 * R / a + W) := h3.trans (by gcongr)
        _ < (C * (2 + W) + 1) * (R / a + 1) := by
          have : 2 * R / a = 2 * (R / a) := by ring
          rw [this]; nlinarith [mul_nonneg hC.le hRa, mul_nonneg (mul_nonneg hC.le hW) hRa]
        _ ≤ n := hn
    exact_mod_cast h4
  have hmem : ∀ j, j ∈ retained b n a R w ↔ ‖a • (w j.1 + (j.2 : V))‖ ≤ R := by
    intro j
    rw [retained, Finset.mem_filter, and_iff_right_iff_imp]
    intro hj
    obtain ⟨k, hk⟩ := exists_cellPt b (hsmall j.1 j.2 (by linarith))
    exact Finset.mem_image.2 ⟨(j.1, k), Finset.mem_univ _, by rw [hk]⟩
  refine ⟨hmem, fun p l hpl => ?_, fun i y => ?_⟩
  · by_cases hl : l = 0
    · have hp : (p.1, cellPt b n p.2) ∉ retained b n a R w := fun h => hpl ⟨hl, h⟩
      rw [hl, ZeroMemClass.coe_zero, smul_zero, add_zero, nodePos, hX0 _ hp, add_zero]
      rw [hmem] at hp
      exact (not_le.1 hp).le
    · obtain ⟨j, hj⟩ := repr_cellPt_add b p.2 hl
      have h1 : ¬ ‖a • (w p.1 + ((cellPt b n p.2 + (2 * n : ℤ) • l : 𝓛) : V))‖ ≤ 2 * R := fun h =>
        absurd (hsmall _ _ h j) (not_lt.2 hj)
      have h2 : nodePos b n a w X p + (2 * n * a) • (l : V) =
          a • (w p.1 + ((cellPt b n p.2 + (2 * n : ℤ) • l : 𝓛) : V)) + X (p.1, cellPt b n p.2) := by
        rw [nodePos, Submodule.coe_add, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]
        push_cast
        module
      rw [h2]
      have h3 := norm_sub_le_norm_add (a • (w p.1 + ((cellPt b n p.2 + (2 * n : ℤ) • l : 𝓛) : V)))
        (X (p.1, cellPt b n p.2))
      linarith [hX (p.1, cellPt b n p.2), not_le.1 h1]
  · -- project to the ball of radius `R - a C'`
    set ρ := R - a * (C' + 1) with hρ
    have hρ0 : 0 ≤ ρ := by linarith
    obtain ⟨y', hy', hyy⟩ : ∃ y' : V, ‖y'‖ ≤ ρ ∧ ‖y' - y‖ ≤ max (‖y‖ - R) 0 + a * (C' + 1) := by
      have h0 : 0 ≤ max (‖y‖ - R) 0 := le_max_right _ _
      rcases le_or_gt ‖y‖ ρ with h | h
      · exact ⟨y, h, by rw [sub_self, norm_zero]; positivity⟩
      · have hy0 : 0 < ‖y‖ := hρ0.trans_lt h
        refine ⟨(ρ / ‖y‖) • y, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
        · have h1 : (ρ / ‖y‖) • y - y = (-((‖y‖ - ρ) / ‖y‖)) • y := by
            rw [← sub_eq_zero]
            have : ((ρ / ‖y‖) - 1 + (‖y‖ - ρ) / ‖y‖) = 0 := by field_simp; ring
            calc _ = ((ρ / ‖y‖) - 1 + (‖y‖ - ρ) / ‖y‖) • y := by module
              _ = 0 := by rw [this, zero_smul]
          rw [h1, norm_smul, norm_neg, Real.norm_of_nonneg (by have := h.le; positivity [sub_nonneg.2 this]),
            div_mul_cancel₀ _ hy0.ne']
          linarith [le_max_left (‖y‖ - R) 0]
    obtain ⟨x, hx⟩ := hcov (a⁻¹ • y' - w i)
    have h1 : ‖a • (w i + (x : V)) - y'‖ ≤ a * C' := by
      have : a • (w i + (x : V)) - y' = a • ((x : V) - (a⁻¹ • y' - w i)) := by
        rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, smul_add]; abel
      rw [this, norm_smul, Real.norm_of_nonneg ha.le]; gcongr
    refine ⟨x, (hmem _).2 ?_, ?_⟩
    · have h2 := norm_le_norm_add_norm_sub' (a • (w i + (x : V))) y'
      simp only []
      nlinarith
    · have h2 : nodeSite a w X (i, x) - y = (a • (w i + (x : V)) - y') + (y' - y) + X (i, x) := by
        rw [nodeSite]; abel
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      have h3 := norm_add_le (a • (w i + (x : V)) - y') (y' - y)
      have h4 := hX (i, x)
      nlinarith
end SGF
