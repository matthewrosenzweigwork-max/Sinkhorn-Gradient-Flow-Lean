module
public import SinkhornGradientFlow.Nested.TargetScore
public import SinkhornGradientFlow.Flow.TimeIntegralFunctional
public import SinkhornGradientFlow.Flow.GaussianConvergence
public import SinkhornGradientFlow.Flow.Tracking
public import SinkhornGradientFlow.Flow.Duhamel

/-! # The consequences of (static) at a stationary measure (N115), l. 4996–5000, and N116, l. 5050–5056 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ p : PTwo (E d)} {U : E d → ℝ} {m L : ℝ}

/-- `tr Σ = ∑ β_i` is the total variance of a centred target -/
theorem totalVar_of_centred (hc : ∫ y, y ∂p.meas = 0) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) : totalVar p = ∑ i, β i := by
  rw [totalVar_eq, hc, integral_norm_sq_eq_sum]
  simp [hβ]

/-- the sum of (static) over the coordinates -/
theorem defect_target_sum (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    defect ε q p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) = ∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂q.meas -
      2⁻¹ * ∑ i, aCoeff (ρ i) * (2 * ∫ x, x i * velocity ε q p x i ∂q.meas) + ε.1 ^ 2 / 4 * relFisher β U p := by
  rw [defect, Finset.sum_congr rfl fun i _ => defect_target hm hmL hU h1 h2 hp hβ q i (hρ i), integral_norm_sq_eq_sum, relFisher,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **the consequences at a stationary measure, l. 4996–5000** -/
theorem stationary_defect (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hc : ∫ y, y ∂p.meas = 0) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i)
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {s : PTwo (E d)} (hs : IsStationary ε s p) :
    defect ε s p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) =
      totalVar p - totalVar s + ε.1 ^ 2 / 4 * relFisher β U p ∧
    (s ∈ stationaryAbove ε p ↔
      defect ε s p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) ≤ ε.1 ^ 2 / 4 * relFisher β U p) := by
  have hlc : IsStronglyLogConcave m p := ⟨U, hU, h1, hp⟩
  have hv : ∀ᵐ x ∂s.meas, velocity ε s p x = 0 := (isStationary_iff ε (hlc.hasGaussianMoment hm)).1 hs
  have h4 (i : Fin d) : ∫ x, x i * velocity ε s p x i ∂s.meas = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hv.mono fun x hx => by simp [hx]), integral_zero]
  have h5 : totalVar s = ∫ x, ‖x‖ ^ 2 ∂s.meas := by rw [totalVar_eq, hs.integral_id_eq hm hlc, hc]; simp
  have h6 : defect ε s p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) =
      totalVar p - totalVar s + ε.1 ^ 2 / 4 * relFisher β U p := by
    rw [defect_target_sum hm hmL hU h1 h2 hp hβ hρ, totalVar_of_centred hc hβ, h5]
    simp [h4]
  refine ⟨h6, fun h => ?_, fun h => ⟨hs, ?_⟩⟩
  · rw [h6]; linarith [h.2]
  · rw [h6] at h; linarith

/-- **N116, l. 5050–5056**: the time integral of the two squares for a target which need not be Gaussian;
`ℱ_p = entFunctional ε ρ p`, that is `εH(q) + (1/2) ∑ a_i ∫ x_i² dq - A(q,p) - A(q,q)/2` -/
theorem IsFlow.integral_defect_target (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hβ : ∀ i, ∫ y, y i ^ 2 ∂p.meas = β i) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q)
    (hKL : klDiv (q 0).meas γ.meas ≠ ⊤) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => defect ε (q t) p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U)) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) =
      (∫ t in (0 : ℝ)..T, (∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas)) -
        2⁻¹ * ∑ i, aCoeff (ρ i) * (∫ x, x i ^ 2 ∂(q T).meas - ∫ x, x i ^ 2 ∂(q 0).meas) + ε.1 ^ 2 / 4 * relFisher β U p * T ∧
    ∫ t in (0 : ℝ)..T, defect ε (q t) p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) =
      entFunctional ε ρ p (q 0) - entFunctional ε ρ p (q T) + ε.1 ^ 2 / 4 * relFisher β U p * T := by
  have hβ0 : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have hS : (Matrix.diagonal β).PosDef := Matrix.PosDef.diagonal hβ0
  have hlc : IsStronglyLogConcave m p := ⟨U, hU, h1, hp⟩
  have hg : HasGaussianMoment p.meas := hlc.hasGaussianMoment hm
  set K := ε.1 ^ 2 / 4 * relFisher β U p with hK
  set D : PTwo (E d) → ℝ := fun q => defect ε q p (EuclideanSpace.basisFun (Fin d) ℝ) ρ (relScore β U) with hD
  have hds (q : PTwo (E d)) : D q = ∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂q.meas -
      2⁻¹ * ∑ i, aCoeff (ρ i) * (2 * ∫ x, x i * velocity ε q p x i ∂q.meas) + K := defect_target_sum hm hmL hU h1 h2 hp hβ hρ q
  have hd (t : ℝ) (ht : t ≥ 0) : HasDerivWithinAt (fun s => 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂(q s).meas)
      (∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas + K - D (q t)) (Ici 0) t := by
    have e : ∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas + K - D (q t) =
        2⁻¹ * ∑ i, aCoeff (ρ i) * (2 * ∫ x, x i * velocity ε (q t) p x i ∂(q t).meas) := by rw [hds]; ring
    rw [e]
    refine HasDerivWithinAt.const_mul _ (HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.const_mul _ ?_)
    obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
    have k1 := ((coordLp P₁ i).hasFDerivAt.comp_hasDerivWithinAt t (hX.hasDerivWithinAt continuous_const ht)).norm_sq
    have k2 : HasDerivWithinAt (fun s => ‖coordLp P₁ i (X s)‖ ^ 2) (2 * ∫ x, x i * velocity ε (q t) p x i ∂(q t).meas) (Ici 0) t := by
      rw [h t ht, ← inner_coordLp_drift]; exact k1
    exact k2.congr (fun s hs => by simp only [norm_coordLp_sq, h s hs]) (by simp only [norm_coordLp_sq, h t ht])
  have i2 := hq.intervalIntegrable_sq hT
  have i3 : IntervalIntegrable (fun _ : ℝ => ∑ i, β i) volume 0 T := intervalIntegrable_const
  have i4 : IntervalIntegrable (fun _ : ℝ => K) volume 0 T := intervalIntegrable_const
  have i1 : IntervalIntegrable (fun t => D (q t)) volume 0 T := by
    obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
    have hc : ContinuousOn X (Ici 0) := fun s hs => (hX.hasDerivWithinAt continuous_const hs).continuousWithinAt
    have hcD : Continuous fun X : Lp (E d) 2 P₁ => D (lawOf X) := by
      have e (X : Lp (E d) 2 P₁) : D (lawOf X) = ∑ i, β i - ‖X‖ ^ 2 -
          2⁻¹ * ∑ i, aCoeff (ρ i) * (2 * ⟪coordLp P₁ i X, coordLp P₁ i (drift ε p X)⟫) + K := by
        simp only [inner_coordLp_drift, norm_sq_eq_integral_lawOf]
        exact hds (lawOf X)
      simp only [e]
      have := continuous_drift (P := P₁) ε p
      fun_prop
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact ((hcD.comp_continuousOn hc).mono Icc_subset_Ici_self).congr fun s hs => by simp only [Function.comp, h s hs.1]
  have k := ftc_Ici hd hT (((i3.sub i2).add i4).sub i1)
  rw [intervalIntegral.integral_sub ((i3.sub i2).add i4) i1, intervalIntegral.integral_add (i3.sub i2) i4,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at k
  have m1 : 2⁻¹ * ∑ i, aCoeff (ρ i) * (∫ x, x i ^ 2 ∂(q T).meas - ∫ x, x i ^ 2 ∂(q 0).meas) =
      2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂(q T).meas - 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂(q 0).meas := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; simp only [mul_sub]
  have second := hq.entropy_second_moments (ε := ε) hg hS hγ hKL hT
  have tr : ∫ y, ‖y‖ ^ 2 ∂p.meas = ∑ i, β i := by rw [integral_norm_sq_eq_sum]; exact Finset.sum_congr rfl fun i _ => hβ i
  rw [tr, intervalIntegral.integral_sub i2 i3] at second
  refine ⟨i1, ?_, ?_⟩
  · rw [m1]; linarith
  · rw [intervalIntegral.integral_sub i3 i2] at k
    unfold entFunctional; linarith

end SGF
