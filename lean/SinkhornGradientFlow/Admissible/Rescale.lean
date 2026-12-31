module
public import SinkhornGradientFlow.Admissible.Maps
public import SinkhornGradientFlow.Flow.FlowDilation
public import SinkhornGradientFlow.Flow.Empirical

/-! # The rescaled iteration

Manuscript, Appendix B, lines 12140–12172: the iteration in rescaled positions has regularization one, and one update is the image under the map `T`
of (sc:rescaledT); `H` is increasing. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the derivative of the cross mean is positive unless the target is a point mass -/
theorem condMean_strictMono (q : PTwo ℝ) {ν : PTwo ℝ} (hν : HasGaussianMoment ν.meas) (hd : ∀ y, ν.meas ≠ Measure.dirac y) : StrictMono (condMean unitCoeff q ν) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q ν
  refine strictMono_of_hasDerivAt_pos (fun x => (h.hasDerivAt_row (.inl hν) x).2.1) fun x => ?_
  have hp := h.isProbabilityMeasure_rowLaw (.inl hν) x
  have hm : MemLp (fun y : ℝ => y) 2 (rowLaw unitCoeff ν g x) := h.memLp_id_rowLaw (.inl hν) x
  refine (variance_nonneg _ _).lt_of_ne fun h0 => ?_
  have h1 : (fun y : ℝ => y) =ᵐ[rowLaw unitCoeff ν g x] fun _ => ∫ y, y ∂(rowLaw unitCoeff ν g x) := ae_eq_integral_of_variance_eq_zero hm h0.symm
  have hi : Integrable (fun y => Real.exp ((inner ℝ x y - g y) / unitCoeff.1)) ν.meas := by
    by_contra hn
    have h2 := hp.measure_univ
    rw [rowLaw, tilted_of_not_integrable hn] at h2
    simp at h2
  have h2 := (absolutelyContinuous_tilted hi).ae_le h1
  set c := ∫ y, y ∂(rowLaw unitCoeff ν g x)
  refine hd c ?_
  have h3 : ν.meas = ν.meas.map fun _ => c := by
    conv_lhs => rw [← Measure.map_id (μ := ν.meas)]
    exact Measure.map_congr h2
  rw [Measure.map_const, measure_univ, one_smul] at h3
  exact h3

/-- line 12166: `q_{j+1} = T_# q` -/
theorem step_eq_map (q ν : PTwo ℝ) (h : ℝ) : (step unitCoeff ν h q).meas = q.meas.map (mapT q ν h) := by
  rw [step_meas]
  congr 1
  funext x
  rw [mapT_eq, smul_eq_mul]

/-- **(sc:rescaledT)**, lines 12165–12171 -/
theorem rescaled_map (q ν : PTwo ℝ) (h : ℝ) :
    (step unitCoeff ν h q).meas = q.meas.map (mapT q ν h) ∧
    (HasGaussianMoment ν.meas → h ∈ Icc (0 : ℝ) 1 → Monotone (mapH q ν h) ∧ (h < 1 → StrictMono (mapH q ν h)) ∧
      ((∀ y, ν.meas ≠ Measure.dirac y) → StrictMono (mapH q ν h))) := by
  refine ⟨step_eq_map q ν h, fun hν hh => ?_⟩
  have hs : h < 1 → StrictMono (mapH q ν h) := fun h1 x y hxy => by
    have := condMean_monotone q hν hxy.le
    have h0 := hh.1
    have h2 : 0 < 1 - h := by linarith
    rw [mapH, mapH]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy h2) (mul_le_mul_of_nonneg_left this h0)
  refine ⟨mapH_monotone hν hh.1 hh.2, hs, fun hd => ?_⟩
  rcases hh.2.lt_or_eq with h1 | rfl
  · exact hs h1
  · intro x y hxy
    have := condMean_strictMono q hν hd hxy
    rw [mapH, mapH]; linarith

/-- lines 12140–12158 -/
theorem RankData.rescaled_iterates {S : RankData} (hS : S.Valid) (ε : Coeff) (hε : ε.1 = S.τ ^ 2) (h : ℕ → ℝ) (k : ℕ) :
    (∀ γ Γ : PTwo ℝ, Γ.meas = γ.meas.map (fun x => x / S.τ) →
      (iterate ε S.p h γ k).meas.map (fun x => x / S.τ) = (iterate unitCoeff S.P h Γ k).meas) ∧
    ∀ (Ω : Type) (ξ ζ : ℕ → Ω → ℝ) (N M : ℕ) [NeZero N] [NeZero M] (w : Ω),
      (particleLaw ε h ξ ζ N M k w).meas.map (fun x => x / S.τ) =
        (iterate unitCoeff (empirical fun j : Fin M => ζ j w / S.τ) h (empirical fun i : Fin N => ξ i w / S.τ) k).meas := by
  have ht := hS.tau_pos
  have e : (fun x : ℝ => x / S.τ) = fun x => S.τ⁻¹ • x := by funext x; rw [smul_eq_mul, div_eq_inv_mul]
  have hε' : unitCoeff.1 = S.τ⁻¹ ^ 2 * ε.1 := by
    rw [hε, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]; rfl
  have hr : S.P.meas = S.p.meas.map fun x => x / S.τ := hS.rescaled
  have he {K : ℕ} [NeZero K] (x : Fin K → ℝ) : (empirical fun i => x i / S.τ).meas = (empirical x).meas.map fun x => S.τ⁻¹ • x := by
    rw [empirical_meas, empirical_meas, map_empiricalMeasure x (by fun_prop)]
    congr 1; funext i; rw [smul_eq_mul, div_eq_inv_mul]
  refine ⟨fun γ Γ hΓ => ?_, fun Ω ξ ζ N M _ _ w => ?_⟩
  · rw [e] at hr hΓ ⊢
    exact (iterate_dilate (inv_pos.2 ht) hr hε' hΓ h k).symm
  · rw [e]
    exact (iterate_dilate (inv_pos.2 ht) (he _) hε' (he _) h k).symm

end SGF
