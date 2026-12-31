module
public import SinkhornGradientFlow.Linear.Clauses
public import SinkhornGradientFlow.Linear.Generator
public import SinkhornGradientFlow.Linear.HilbertSchmidt
public import SinkhornGradientFlow.Nested.LinearizedInverse

/-! # l. 5161: the operator `𝒜` exists and is unique, and `IsLinearization` is the formula of Theorem 2.5
(used in N123, N124 and N128). Also: `IsHilbertSchmidt` is the usual condition -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin

/-- `IsHilbertSchmidt` is the usual condition: finite energy in one orthonormal basis, or in every one -/
theorem isHilbertSchmidt_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) {ι : Type*} (b : HilbertBasis ι ℝ E) :
    IsHilbertSchmidt T ↔ ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ (⊤ : ℝ≥0∞) := by
  rw [← ContinuousLinearMap.hilbertSchmidtEnergy_def]
  refine ⟨fun h => h.energy_ne_top b, fun h => ?_⟩
  obtain ⟨w, b', -⟩ := exists_hilbertBasis ℝ E
  exact ⟨w, b', by rwa [ContinuousLinearMap.hilbertSchmidtEnergy_indep T b' b]⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m L : ℝ} {ε : Coeff} {p : PTwo V} {U : V → ℝ}

/-- `IsLinearization` determines the operator: the test gradients are dense and `(I - P²)⁻¹` is well defined -/
theorem IsLinearization.unique (hm : 0 < m) (hU : IsPotential m L p U) {A A' : GradientFields p →L[ℝ] GradientFields p}
    (h : IsLinearization ε p U A) (h' : IsLinearization ε p U A') : A = A' := by
  have key : ∀ (φ : V → ℝ) (hφ : IsTest φ), (A - A') (hφ.field p) = 0 := fun φ hφ => by
    obtain ⟨u, h1, h2, h3, h4⟩ := h φ hφ
    obtain ⟨u', h1', h2', h3', h4'⟩ := h' φ hφ
    have e := mean_zero_solution_unique (ε := ε) hm hU.isStronglyLogConcave h1 h1' h2 h2' (by
      filter_upwards [h3, h3'] with x x1 x2; rw [x1, x2])
    rw [avg_congr e] at h4
    rw [sub_apply, sub_eq_zero]
    exact Subtype.ext (Lp.ext (h4.trans h4'.symm))
  rw [← sub_eq_zero]
  refine ContinuousLinearMap.ext fun H => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
  obtain ⟨φ, hφ, hn⟩ := exists_test_near H (div_pos hη (by positivity : 0 < ‖A - A'‖ + 1))
  have h2 : (A - A') H = (A - A') (H - hφ.field p) := by rw [map_sub, key, sub_zero]
  rw [h2, zero_add]
  refine ((A - A').le_opNorm _).trans ?_
  have h3 := mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ ‖A - A'‖ + 1)
  rw [mul_div_cancel₀ _ (by positivity)] at h3
  nlinarith [norm_nonneg (H - hφ.field p)]

/-- **the operator `𝒜` of l. 5161 exists and is unique** -/
theorem existsUnique_isLinearization (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U) :
    ∃! A : GradientFields p →L[ℝ] GradientFields p, IsLinearization ε p U A := by
  obtain ⟨A, -, -, -, -, hlin⟩ := exists_linearized_operator (ε := ε) (stdOrthonormalBasis ℝ V) hm hmL hp hU
  refine ⟨A, fun φ hφ => ?_, fun A' hA' => hA'.unique hm hU fun φ hφ => ?_⟩ <;>
  · obtain ⟨u, h1, h2, h3, h4⟩ := hlin φ hφ
    exact ⟨u, h1, h2, h3.mono fun x hx => by rw [hx, divF_eq_score _ hU.contDiff hφ.1], h4⟩

/-- every operator for which the formula in Theorem 2.5 holds is the operator `𝒜`: the hypothesis `IsLinearization` is this formula -/
theorem isLinearization_iff {d : ℕ} {p : PTwo (E d)} {U : E d → ℝ} (hm : 0 < m) (hU : IsPotential m L p U)
    {A : GradientFields p →L[ℝ] GradientFields p} :
    IsLinearization ε p U A ↔
      ∀ (φ : E d → ℝ) (H : GradientFields p), ContDiff ℝ ∞ φ → HasCompactSupport φ → H.toLp =ᵐ[p.meas] gradient φ →
        ∀ f g (ρ : E d → ℝ), IsDualPair ε p p f g → (∀ x, 0 < ρ x) → ContDiff ℝ ∞ ρ →
          p.meas = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) →
          ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
            (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x =
              -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1)) ∧
            Differentiable ℝ (rowAverage ε p g u) ∧
            (A H).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (rowAverage ε p g u) x := by
  constructor
  · intro hA φ H h1 h2 h3 f g ρ hfg hρ hρc hρp
    refine linformula_clause hm hU (fun φ hφ => ?_) h1 h2 h3 hfg hρ hρc hρp
    obtain ⟨u, k1, k2, k3, k4⟩ := hA φ hφ
    exact ⟨u, k1, k2, k3.mono fun x hx => by rw [hx, divF_eq_score _ hU.contDiff hφ.1], k4⟩
  · intro h φ hφ
    obtain ⟨u, k1, k2, k3, -, k5⟩ := h φ (hφ.field p) hφ.1 hφ.2 (hφ.coeFn_field p) _ _ (fun x => Real.exp (-U x)) (isDualPair_selfPot ε p)
      (fun x => Real.exp_pos _) hU.contDiff.neg.exp hU.meas_eq
    simp only [rowAverage_eq_avg (isDualPair_selfPot ε p)] at k3 k5
    exact ⟨u, k1, k2, k3.mono fun x hx => by rw [hx, ← divF_eq_score (EuclideanSpace.basisFun (Fin d) ℝ) hU.contDiff hφ.1, divF_basisFun], k5⟩

end SGF.Lin
