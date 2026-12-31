module
public import SinkhornGradientFlow.Flow.TrackingMain
public import SinkhornGradientFlow.Flow.GaussianMain
public import SinkhornGradientFlow.Empirical.SelfSystem

/-! # Statements of the introduction and Section 2

Row N004 (l. 531–544 and 1529–1537 of the manuscript), the discrepancy between the two observed sample averages, and the consequence of Theorems 2.2
and 2.3 for the two samples and a Gaussian target (l. 520–523 and 1081–1086). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **l. 531–544 and 1529–1537**: the discrepancy between the two observed sample averages. `H` is the last conclusion of Theorem 2.6 for one pair `q₀, p`; with that
theorem the conclusion holds for the examples near a Gaussian, with the same `φ` and the same bound on the steps -/
theorem sample_observation (ε : Coeff) {q₀ p : PTwo V} {φ : V → ℝ} (hφ : IsCutoff φ) {hs : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ ζ : ℕ → Ω → V} (hS : IsSampling P q₀ p ξ ζ)
    (H : ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      P {w | ¬ ∀ h : ℕ → ℝ, (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k, 1 / 2 ≤ gap φ (particleLaw ε h ξ ζ N M k w) p} ≤ ENNReal.ofReal δ) :
    ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      P {w | ¬ ∀ h : ℕ → ℝ, (∀ i, 0 < h i ∧ h i ≤ hs) → ∀ k,
        1 / 4 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (particles ε (empirical fun j : Fin M => ζ j w) h (fun i : Fin N => ξ i w) k i) -
          (M : ℝ)⁻¹ * ∑ j : Fin M, φ (ζ j w)} ≤ ENNReal.ofReal δ := by
  obtain ⟨⟨hc, ⟨K, hK⟩, h01⟩⟩ := (⟨hφ⟩ : Nonempty (IsCutoff φ))
  have hm : Measurable φ := hK.continuous.measurable
  have hi : Integrable (fun w => φ (ζ 0 w)) P := by
    refine Integrable.of_bound (hm.comp_aemeasurable (hS.hasLaw_target 0).aemeasurable).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]; exact (h01 _).2
  have hlaw := strong_law_ae_real (fun i w => φ (ζ i w)) hi (fun i j hij => (hS.iIndep_target.indepFun hij).comp hm hm)
    fun i => ((hS.hasLaw_target i).identDistrib (hS.hasLaw_target 0)).comp hm
  have hE : ∫ w, φ (ζ 0 w) ∂P = ∫ x, φ x ∂p.meas := (hS.hasLaw_target 0).integral_comp hm.aestronglyMeasurable
  rw [hE] at hlaw
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun w => (∑ i ∈ Finset.range n, φ (ζ i w)) / (n : ℝ)) P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ => hm.comp_aemeasurable (hS.hasLaw_target i).aemeasurable).div_const _).aestronglyMeasurable
  have hT := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae hmeas hlaw) (1 / 4) (by norm_num)
  intro δ hδ
  obtain ⟨n₁, h1⟩ := H (δ / 2) (half_pos hδ)
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 (hT.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hδ))))
  refine ⟨max n₁ n₂, fun N M _ _ hN hM => ?_⟩
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans ((add_le_add (h1 N M ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hM))
    (h2 M ((le_max_right _ _).trans hM))).trans_eq (by rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves])))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hcon
  refine hw fun h hh k => ?_
  have g1 := hcon.1 h hh k
  have g2 := hcon.2
  rw [gap, particleLaw, iterate_empirical, integral_empirical] at g1
  rw [Real.dist_eq, ← Fin.sum_univ_eq_sum_range (fun i => φ (ζ i w)) M, div_eq_inv_mul] at g2
  have g3 := (abs_lt.1 g2).2
  linarith

/-- **l. 520–523 and 1081–1086**: for a nondegenerate Gaussian target and an initial density, almost surely the particles are close to the target as soon as the two sample
sizes and the elapsed time are large, for every admissible choice of the steps and of the stopping time -/
theorem gaussian_samples {d : ℕ} [NeZero d] (ε : Coeff) (b : E d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {γ q₀ : PTwo (E d)}
    (hγ : γ.meas = multivariateGaussian b S) (hq : q₀.meas ≪ volume) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ ζ : ℕ → Ω → E d} (hs : IsSampling P q₀ γ ξ ζ) :
    ∀ᵐ w ∂P, ∀ δ > 0, ∃ (n₀ : ℕ) (T : ℝ), ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
      (∀ j, 0 < h j ∧ h j ≤ (descentConst N)⁻¹) → ∀ k, T ≤ time h k → dist (particleLaw ε h ξ ζ N M k w) γ ≤ δ := by
  obtain ⟨m, hm, hp⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  obtain ⟨q, hf, h0⟩ := exists_isFlow (ε := fun _ => ε) continuous_const hm hp q₀
  have hlim := (gaussian_convergence ε b hS hγ).1 q hf (h0 ▸ hq)
  filter_upwards [(tracking ε hm hp hf).2 hlim Ω P ξ ζ (h0 ▸ hs)] with w hw δ hδ
  obtain ⟨n₀, hn⟩ := hw (δ / 2) (half_pos hδ)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_iff_dist_tendsto_zero.1 hlim).eventually (ge_mem_nhds (half_pos hδ)))
  refine ⟨n₀, T, fun N M _ _ hN hM h hh k hk => ?_⟩
  have h1 := hn N M hN hM h hh k
  have h2 := hT _ hk
  linarith [dist_triangle (particleLaw ε h ξ ζ N M k w) (q (time h k)) γ]

end SGF
