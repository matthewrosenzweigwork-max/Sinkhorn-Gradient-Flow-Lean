module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.Violation.SampleAdmissible
import SinkhornGradientFlow.Modulus.Modulus
import SinkhornGradientFlow.Quantizer.Coordinate
import SinkhornGradientFlow.Quantizer.RankShift
import SinkhornGradientFlow.Independent.Dilation

/-! # Proposition B.2, uniform in the target

Manuscript, l. 13457–13464, with l. 12243 for the uniformity: the threshold for the sample sizes depends on `τ` and on the probability only. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Proposition B.2** with one threshold for the sample sizes for all targets at the same scale `τ` -/
theorem ranks_propagate_uniform :
    (∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsRankTarget U p → ∀ n ≥ 3, ∃ z g, IsRankCoordinate p.meas n z g) ∧
    ∃ D β : ℝ, 0 < β ∧ (∃ C δ₀ K₁ : ℝ, 0 < δ₀ ∧ ∀ S : RankData, S.Valid → K₁ ≤ S.n → K₁ ≤ S.K →
      S.HasModulus D β C δ₀) ∧
    ∀ H₁ P₁ : ℕ, 100 * (D + 100) / β < H₁ → H₁ + 100 < P₁ → ∃ ρ > 0,
      ∃ κ₀ > 0, ∃ K₀ : ℝ,
      (∀ S : RankData, S.Valid → K₀ ≤ S.n → K₀ ≤ S.K → ∀ (γ : PTwo ℝ) (ε : Coeff),
        γ.meas = gaussianReal 0 1 → ε.1 = S.τ ^ 2 →
        ∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissiblePop ρ κ₀ H₁ P₁ h
          ((iterate ε S.p (fun _ => h) γ k).meas.map fun x => x / S.τ)) ∧
      ∀ τ > 0, ∀ δ > 0, ∃ n₀ : ℕ, ∀ S : RankData, S.Valid → S.τ = τ → K₀ ≤ S.n → K₀ ≤ S.K →
        ∀ (γ : PTwo ℝ) (ε : Coeff), γ.meas = gaussianReal 0 1 → ε.1 = τ ^ 2 →
        ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
          IsSampling Pr γ S.p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ∀ h, 0 < h → h ≤ 1 → ∀ k, S.AdmissibleEmp ρ κ₀ H₁ P₁ h
            ((particleLaw ε (fun _ => h) ξ ζ N M k w).meas.map fun x => x / S.τ)} ≤ ENNReal.ofReal δ := by
  refine ⟨fun U p hp n hn => hp.potential.exists_isRankCoordinate hp.strictConvexOn hn, 8, 1 / 4, by norm_num, modulus, fun H₁ P₁ hH hP => ?_⟩
  have hH' : 43200 < H₁ := by
    have : (43200 : ℝ) < H₁ := by norm_num at hH ⊢; exact_mod_cast hH
    exact_mod_cast this
  obtain ⟨κ₁, k1, h1⟩ := RankData.population_admissible H₁ P₁ hH' hP
  obtain ⟨κ₂, k2, h2⟩ := RankData.sample_admissible H₁ P₁ hH' hP
  obtain ⟨ρ₁, r1, h1⟩ := h1 (min κ₁ κ₂) (lt_min k1 k2) (min_le_left _ _)
  obtain ⟨ρ₂, r2, h2⟩ := h2 (min κ₁ κ₂) (lt_min k1 k2) (min_le_right _ _)
  obtain ⟨K₁, h1⟩ := RankData.eventually_big.1 (h1 (min ρ₁ ρ₂) (lt_min r1 r2) (min_le_left _ _))
  obtain ⟨K₂, h2⟩ := h2 (min ρ₁ ρ₂) (lt_min r1 r2) (min_le_right _ _)
  refine ⟨min ρ₁ ρ₂, lt_min r1 r2, min κ₁ κ₂, lt_min k1 k2, max K₁ K₂, ?_, ?_⟩
  · intro S hS hn hK γ ε hγ hε h h0 hh k
    obtain ⟨Γ, hΓ⟩ : ∃ Γ : PTwo ℝ, Γ.meas = γ.meas.map (fun x => x / S.τ) := by
      obtain ⟨Γ, hΓ⟩ := Dil.exists_scaled S.τ⁻¹ γ
      exact ⟨Γ, hΓ.trans (by congr 1; funext x; rw [smul_eq_mul, div_eq_inv_mul])⟩
    rw [(RankData.rescaled_iterates hS ε hε (fun _ => h) k).1 γ Γ hΓ]
    exact h1 S hS ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hK) Γ (by rw [hΓ, hγ]) h ⟨h0, hh⟩ k
  · intro τ hτ δ hδ
    obtain ⟨n₀, h2⟩ := h2 τ hτ δ hδ
    refine ⟨n₀, fun S hS hSτ hn hK γ ε hγ hε Ω _ Pr _ ξ ζ hs N M _ _ hN hM => ?_⟩
    subst hSτ
    refine le_trans (le_of_eq ?_) (h2 S hS rfl ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hK) γ hγ Ω Pr ξ ζ hs N M hN hM)
    congr 1; ext w
    simp only [mem_ofPred_eq, mem_Ioc, and_imp, RankData.orbit]
    refine not_congr (forall_congr' fun h => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun k => ?_)
    rw [(RankData.rescaled_iterates hS ε hε (fun _ => h) k).2 Ω ξ ζ N M w]

end SGF
