module
public import SinkhornGradientFlow.Flow.EndMass
public import SinkhornGradientFlow.Flow.Isometry
import SinkhornGradientFlow.Flow.IsometryFlow
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Nested.TargetMinimiser
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Moments of the perturbed targets, uniformly in `t`, and the first coordinates, l. 18546 and 18565–18573 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.EndText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- l. 18546: one Gaussian moment for all centred laws of the class -/
theorem exists_moment_class (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} (hm : 0 < m)
    (hL : m ≤ L) : ∃ C : ℝ, ∀ p : PTwo V, p ∈ targetClass ⊤ m L → ∫ y, y ∂p.meas = 0 → ∀ a ≤ m / 8, ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas < C := by
  set C' := (2 * L / m) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (m * (1 + √(Module.finrank ℝ V / m)) ^ 2 / 4) with hC
  refine ⟨C' + 1, fun p hp h0 a ha => ?_⟩
  have hL0 : 0 < L := hm.trans_le hL
  have hC0 : 0 ≤ C' := by positivity
  obtain ⟨U, hU, h1, h2, h3⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := uniform_moment_bounds hm hL p (R := 1 + √(Module.finrank ℝ V / m)) (by rw [h0, norm_zero, zero_add]) (by rw [dist_self]; exact zero_le_one)
    (hU.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.2 le_top)) h1 h2 h3
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop)]
  refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal hC0 (le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) h)) (by linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem gaussianMomentLE_empirical {N : ℕ} [NeZero N] {y : Fin N → V} {a C : ℝ} (h : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C) :
    GaussianMomentLE a C (empirical y).meas := by
  have hi : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) (empirical y).meas := by
    rw [empirical_meas, empiricalMeasure]
    refine Integrable.smul_measure ?_ (by simp [NeZero.ne N])
    exact integrable_finsetSum_measure.2 fun i _ => integrable_dirac (by simp)
  rw [GaussianMomentLE, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h

theorem covarianceBilin_mapIso {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (T : V ≃ₗᵢ[ℝ] W)
    (p : PTwo V) (u v : W) : covarianceBilin (PTwo.mapIso T.toAffineIsometryEquiv p).meas u v = covarianceBilin p.meas (T.symm u) (T.symm v) := by
  have h := covarianceBilin_map (μ := p.meas) p.memLp_id T.toContinuousLinearEquiv.toContinuousLinearMap u v
  rw [PTwo.mapIso_meas]
  refine Eq.trans h ?_
  have ha : ∀ u, ContinuousLinearMap.adjoint T.toContinuousLinearEquiv.toContinuousLinearMap u = T.symm u := fun u => by
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (T.symm.inner_map_map u (T z)).symm.trans (by rw [T.symm_apply_apply])
  rw [ha, ha]

/-- a reindexing of the coordinates, with the coordinates of the first block -/
theorem exists_coordinates {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {d : ℕ} (hd : Fintype.card ι₁ + Fintype.card ι₂ + 1 = d) :
    ∃ (T : Joint ι₁ ι₂ ≃ₗᵢ[ℝ] E d) (I : Finset (Fin d)), I.card = Fintype.card ι₁ ∧ (∀ x : EuclideanSpace ℝ ι₁, ∀ j ∉ I, T (joint x 0 0) j = 0) ∧
      ∀ z, (WithLp.toLp 2 fun j => if j ∈ I then T z j else 0) = T (joint (blockOne z) 0 0) := by
  classical
  let f : (ι₁ ⊕ ι₂) ⊕ Unit ≃ Fin d := Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, hd])
  let T : Joint ι₁ ι₂ ≃ₗᵢ[ℝ] E d := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f
  have hT : ∀ z j, T z j = z (f.symm j) := fun z j => rfl
  let I : Finset (Fin d) := Finset.univ.image fun i : ι₁ => f (.inl (.inl i))
  have hI : ∀ j, j ∈ I ↔ ∃ i, f.symm j = .inl (.inl i) := fun j => by
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun i => by rw [← Equiv.eq_symm_apply, eq_comm]
  have hv : ∀ (x : EuclideanSpace ℝ ι₁) j, j ∉ I → T (joint x 0 0) j = 0 := fun x j hj => by
    rw [hT]
    rcases h : f.symm j with (i | i) | i
    · exact absurd ((hI j).2 ⟨i, h⟩) hj
    · rfl
    · rfl
  refine ⟨T, I, ?_, hv, fun z => ?_⟩
  · exact (Finset.card_image_of_injective _ (f.injective.comp (Sum.inl_injective.comp Sum.inl_injective))).trans Finset.card_univ
  · ext j
    by_cases hj : j ∈ I
    · change (if j ∈ I then T z j else 0) = _
      rw [ite_eq_left hj, hT, hT]
      obtain ⟨i, hi⟩ := (hI j).1 hj
      rw [hi]; rfl
    · change (if j ∈ I then T z j else 0) = _
      rw [ite_eq_right hj, hv _ j hj]

end SGF.EndText
