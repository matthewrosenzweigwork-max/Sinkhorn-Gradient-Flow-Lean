module
public import SinkhornGradientFlow.Flow.GaussianDiagonal
public import SinkhornGradientFlow.Flow.GaussianConcave
public import SinkhornGradientFlow.Flow.Selection
public import SinkhornGradientFlow.Flow.StationaryDensity
public import SinkhornGradientFlow.GaussianTarget.GaussianComparison
public import SinkhornGradientFlow.GaussianTarget.CrossSquare
public import SinkhornGradientFlow.GaussianTarget.Reference

/-! # Convergence to a Gaussian target from an arbitrary initial density

Section 4.2 of the manuscript, lines 4187–4215: the comparison (s2:compare) for stationary measures and the first
part of Theorem 2.3. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {γ : PTwo (E d)}

theorem exists_isCorrelation (ε : Coeff) {β : Fin d → ℝ} (hβ : ∀ i, 0 < β i) :
    ∃ ρ : Fin d → ℝ, ∀ i, IsCorrelation ε (β i) (ρ i) :=
  ⟨fun i => (existsUnique_isCorrelation ε (hβ i)).choose, fun i => (existsUnique_isCorrelation ε (hβ i)).choose_spec.1⟩

theorem integral_norm_sq_eq_sum (q : PTwo (E d)) : ∫ x, ‖x‖ ^ 2 ∂q.meas = ∑ i, ∫ x, x i ^ 2 ∂q.meas := by
  have hi (i : Fin d) : Integrable (fun x : E d => x i ^ 2) q.meas := by
    refine q.integrable_sq.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x i) 2
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [EuclideanSpace.norm_sq_eq]

theorem totalVar_gaussian_diagonal {β : Fin d → ℝ} (hβ : ∀ i, 0 < β i)
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) : totalVar γ = ∑ i, β i := by
  have h0 : ∫ x, x ∂γ.meas = 0 := by rw [hγ]; exact integral_id_multivariateGaussian
  rw [totalVar_eq, h0, norm_zero, integral_norm_sq_eq_sum]
  simp only [integral_coord_sq hβ hγ]
  simp

theorem IsStationary.sinkhornDiv_diagonal_le [NeZero d] {β : Fin d → ℝ} (hβ : ∀ i, 0 < β i)
    (hp : HasGaussianMoment γ.meas) (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) {s : PTwo (E d)}
    (hs : IsStationary ε s γ) {βs : ℝ} (hβs : IsGreatest (range β) βs) :
    sinkhornDiv ε s γ ≤ βs / ε.1 * (totalVar γ - totalVar s) := by
  obtain ⟨ρ, hρ⟩ := exists_isCorrelation ε hβ
  obtain ⟨h1, -, h2, h3⟩ := gaussian_comparison ε hβ hρ hγ s
  refine (h2.trans (h3 βs hβs)).trans ?_
  have hβs0 : 0 < βs := by obtain ⟨i, rfl⟩ := hβs.1; exact hβ i
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hβs0.le ε.2.le)
  have hv : ∀ᵐ x ∂s.meas, velocity ε s γ x = 0 := (isStationary_iff ε hp).1 hs
  have h4 (i : Fin d) : ∫ x, x i * velocity ε s γ x i ∂s.meas = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hv.mono fun x hx => by simp [hx]), integral_zero]
  simp only [h4, mul_zero, sub_zero] at h1
  rw [defect, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← integral_norm_sq_eq_sum,
    totalVar_gaussian_diagonal hβ hγ, totalVar_eq]
  linarith [sq_nonneg ‖∫ x, x ∂s.meas‖]

/-- **(s2:compare)**: the energy of a stationary measure is at most the missing variance -/
theorem IsStationary.sinkhornDiv_gaussian_le [NeZero d] {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) {s : PTwo (E d)} (hs : IsStationary ε s γ) {β : ℝ}
    (hβ : IsGreatest (spectrum ℝ S) β) :
    0 ≤ sinkhornDiv ε s γ ∧ sinkhornDiv ε s γ ≤ β / ε.1 * (totalVar γ - totalVar s) := by
  refine ⟨sinkhornDiv_nonneg _ _ _, ?_⟩
  obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  have hp := hmγ.hasGaussianMoment hm
  obtain ⟨T, β', hβ', hr, hT⟩ := exists_mapIso_gaussian_eq_diagonal hS hγ
  have h1 := IsStationary.sinkhornDiv_diagonal_le hβ' (hasGaussianMoment_mapIso T hp) hT
    ((isStationary_mapIso_iff T hp).2 hs) (by rw [hr]; exact hβ)
  rwa [sinkhornDiv_mapIso, totalVar_mapIso, totalVar_mapIso] at h1

/-- the greatest eigenvalue exists and is positive -/
theorem exists_isGreatest_spectrum [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ β > 0, IsGreatest (spectrum ℝ S) β := by
  have h := hS.isHermitian.spectrum_real_eq_range_eigenvalues
  obtain ⟨i, hi⟩ := Finite.exists_max hS.isHermitian.eigenvalues
  exact ⟨_, hS.eigenvalues_pos i, by rw [h]; exact ⟨mem_range_self i, by rintro _ ⟨j, rfl⟩; exact hi j⟩⟩

/-- the class `𝒲_ε(γ)` of a Gaussian target contains only the target -/
theorem stationaryAbove_gaussian [NeZero d] {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) : stationaryAbove ε γ = {γ} := by
  obtain ⟨β, hβ0, hβ⟩ := exists_isGreatest_spectrum hS
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun s hs => ?_⟩
  · obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
    refine ⟨(isStationary_iff ε (hmγ.hasGaussianMoment hm)).2 (ae_of_all _ fun x => ?_), le_rfl⟩
    rw [velocity, sub_self]
  · obtain ⟨h1, h2⟩ := hs.1.sinkhornDiv_gaussian_le hS hγ hβ
    refine (sinkhornDiv_eq_zero_iff ε s γ).1 (le_antisymm (h2.trans ?_) h1)
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hβ0.le ε.2.le) (sub_nonpos.2 hs.2)

/-- **the first part of Theorem 2.3** -/
theorem IsFlow.tendsto_gaussian [NeZero d] {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q)
    (hac : (q 0).meas ≪ volume) : Tendsto q atTop (𝓝 γ) := by
  obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian hS hγ
  obtain ⟨-, τ, s, hτ, hs, hsW⟩ := stationary_selection ε hm hmγ hq hac
  rw [stationaryAbove_gaussian hS hγ, mem_singleton_iff] at hsW
  subst hsW
  exact hq.tendsto_of_limit_absolutelyContinuous hm hmγ hτ hs (gaussian_absolutelyContinuous hS hγ)

end SGF
