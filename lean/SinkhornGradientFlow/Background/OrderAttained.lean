module
public import SinkhornGradientFlow.Defs.Shared
import SinkhornGradientFlow.Background.FirstDisplacement
import SinkhornGradientFlow.Independent.CubatureThreeFour
import SinkhornGradientFlow.Independent.CubatureFive
import SinkhornGradientFlow.Independent.NineAssembly

/-! # The order `1/t` of the coefficients is attained

Manuscript, lines 6281–6292: the sum of the absolute values of the coefficients of an interpolant is at least `c₁/t`, and the constructions of
Lemmas 5.6, 5.7 and 5.8 (`lem:three`, `lem:dimfive`, `lem:nine`) have a coefficient sum of at most `C/t`. The parameter `t` tends to zero.

`IsTrigPoly 𝓛 n₀ S P` says that `P` has frequencies in the dual lattice of squared length at most `n₀` and coefficients of absolute sum at most `S`.
So "the coefficient sum of `P` is at least `r`" is written as `∀ S, IsTrigPoly 𝓛 n₀ S P → r ≤ S`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.TwoFactor
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- a cubature with cutoff `M` and, for all small `t > 0`, interpolants as in Proposition 5.5 whose coefficient sums lie between `c₁/t` and `C/t` -/
def HasSharpInterpolants (𝓛 : Submodule ℤ V) (M n₀ : ℝ) (Z : Prop) : Prop :=
  ∃ (N : ℕ) (w : Fin N → V) (om : Fin N → ℝ), IsCubature 𝓛 M w om ∧ ∃ c C c₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₁ ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : Fin N → V) (P : V → ℝ), IsTrigPoly 𝓛 n₀ (C * t⁻¹) P ∧ (∀ S : ℝ, IsTrigPoly 𝓛 n₀ S P → c₁ * t⁻¹ ≤ S) ∧
      ∀ i, ‖w' i - w i‖ ≤ C * t ∧ (Z → P (w' i) = 0) ∧ gradient P (w' i) = 0 ∧
        ∀ v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2

/-- **l. 6281–6291**: for given displacements `C t` and a given Hessian bound `c` the coefficient sum of every interpolant is at least `c₁/t`, with
one constant `c₁` for all `t` and all interpolants -/
theorem coefficient_lower {𝓛 : Submodule ℤ V} {M n₀ c C : ℝ} {N : ℕ} {w : Fin N → V} {om : Fin N → ℝ} (h : IsCubature 𝓛 M w om) (hM : n₀ < M)
    (hn : 0 ≤ n₀) (hd : 0 < Module.finrank ℝ V) (hc : 0 < c) (hC : 0 < C) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t : ℝ, 0 < t → ∀ (w' : Fin N → V) (P : V → ℝ), (∀ i, ‖w' i - w i‖ ≤ C * t) →
      (∀ i v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2) → ∀ S : ℝ, IsTrigPoly 𝓛 n₀ S P → c₁ * t⁻¹ ≤ S := by
  have hd' : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast hd
  have h0 : 0 ≤ n₀ ^ (3 / 2 : ℝ) := by positivity
  refine ⟨Module.finrank ℝ V * c / (C * (n₀ ^ (3 / 2 : ℝ) + 1)), by positivity, fun t ht w' P hw hneg S hS => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := coefficient_growth h hM hn hS hw hneg
  have a := (a1.trans (a2.trans_le a3)).trans a4
  have S0 : 0 ≤ S := by
    obtain ⟨F, b, -, hb, -⟩ := hS
    exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hb
  rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hC.le ht.le) S0]

/-- interpolants with coefficient sum `O(1/t)` have coefficient sum of the exact order `1/t` -/
theorem hasSharpInterpolants_of {𝓛 : Submodule ℤ V} {M n₀ : ℝ} {Z : Prop} (h : HasInterpolatedCubature 𝓛 M n₀ 1 Z) (hM : n₀ < M) (hn : 0 ≤ n₀)
    (hd : 0 < Module.finrank ℝ V) : HasSharpInterpolants 𝓛 M n₀ Z := by
  obtain ⟨N, w, om, hcub, c, C, hc, hC, H⟩ := h
  obtain ⟨c₁, h1, low⟩ := coefficient_lower hcub hM hn hd hc hC
  refine ⟨N, w, om, hcub, c, C, c₁, hc, hC, h1, ?_⟩
  filter_upwards [H, self_mem_nhdsWithin] with t ⟨w', P, hP, hi⟩ ht
  exact ⟨w', P, by simpa using hP, low t ht w' P (fun i => (hi i).1) fun i => (hi i).2.2.2, hi⟩

/-- **l. 6291–6292**: the constructions of Lemmas 5.6 (`d = 3, 4`), 5.7 (`d = 5`) and 5.8 (`d ≥ 9`) attain the order `1/t` -/
theorem order_attained :
    (∃ 𝓛 : Submodule ℤ (E 3), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E 3)) = ⊤ ∧ HasSharpInterpolants 𝓛 (3 / 4) (11 / 12 * (3 / 4)) False) ∧
    (∃ 𝓛 : Submodule ℤ (E 4), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E 4)) = ⊤ ∧ HasSharpInterpolants 𝓛 (4 / 5) (7 / 8 * (4 / 5)) False) ∧
    (∃ 𝓛 : Submodule ℤ (E 5), DiscreteTopology 𝓛 ∧ Submodule.span ℝ (𝓛 : Set (E 5)) = ⊤ ∧ HasSharpInterpolants 𝓛 (3 / 4) (11 / 16) False) ∧
    ∀ d : ℕ, 9 ≤ d → HasSharpInterpolants (standardPeriods d) 8 6 True := by
  obtain ⟨⟨L3, a3, b3, h3⟩, ⟨L4, a4, b4, h4⟩⟩ := cubature_three_four
  obtain ⟨L5, a5, b5, h5⟩ := cubature_five
  refine ⟨⟨L3, a3, b3, hasSharpInterpolants_of h3 (by norm_num) (by norm_num) (by simp)⟩,
    ⟨L4, a4, b4, hasSharpInterpolants_of h4 (by norm_num) (by norm_num) (by simp)⟩,
    ⟨L5, a5, b5, hasSharpInterpolants_of h5 (by norm_num) (by norm_num) (by simp)⟩,
    fun d hd => hasSharpInterpolants_of (cubature_nine hd) (by norm_num) (by norm_num) ?_⟩
  rw [finrank_euclideanSpace, Fintype.card_fin]; omega

end SGF.TwoFactor
