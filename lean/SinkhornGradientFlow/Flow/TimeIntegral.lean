module
public import SinkhornGradientFlow.Flow.GaussianEntropy
public import SinkhornGradientFlow.Flow.Energy
public import SinkhornGradientFlow.Flow.Continuity
public import SinkhornGradientFlow.Flow.RowCov
public import SinkhornGradientFlow.Flow.CharacteristicFlow
public import SinkhornGradientFlow.Flow.MeanDivergence
public import SinkhornGradientFlow.GaussianTarget.CrossSquare
public import SinkhornGradientFlow.GaussianTarget.Reference

/-! # The time integral of the divergence: the identities along the flow

N093 (manuscript lines 4327–4333), N095 (lines 4366–4378) and N096 (lines 4378–4384). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {q : ℝ → PTwo V}
theorem IsFlow.divergence_eq_deriv_payoff (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) {t : ℝ}
    (ht : 0 ≤ t) :
    ε.1 * ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas = ∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖x‖ ^ 2 ∂(q t).meas -
      ∫ x, ⟪condMean ε (q t) p x + condMean ε (q t) (q t) x, velocity ε (q t) p x⟫ ∂(q t).meas ∧
    HasDerivWithinAt (fun s => payoff ε (q s) p + payoff ε (q s) (q s) / 2)
      (∫ x, ⟪condMean ε (q t) p x + condMean ε (q t) (q t) x, velocity ε (q t) p x⟫ ∂(q t).meas) (Ici 0) t
  := by
  have mB : MemLp (condMean ε (q t) p) 2 (q t).meas := memLp_condMean ε (q t) p
  have mC : MemLp (condMean ε (q t) (q t)) 2 (q t).meas := memLp_condMean ε (q t) (q t)
  constructor
  · rw [(integral_divergence_velocity ε (q t) hp).2]
    have e : ∫ x, ⟪condMean ε (q t) p x + condMean ε (q t) (q t) x, velocity ε (q t) p x⟫ ∂(q t).meas =
        ∫ x, ‖condMean ε (q t) p x‖ ^ 2 ∂(q t).meas - ∫ x, ‖condMean ε (q t) (q t) x‖ ^ 2 ∂(q t).meas := by
      rw [← integral_sub (mB.integrable_norm_pow two_ne_zero) (mC.integrable_norm_pow two_ne_zero)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [velocity, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm (condMean ε (q t) p x) (condMean ε (q t) (q t) x)]
      ring
    rw [e]; ring
  · obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
    have h1 := ((hasFDerivAt_payoff ε p (X t)).add (hasFDerivAt_payoff_self ε (X t))).comp_hasDerivWithinAt t
      (hX.hasDerivWithinAt continuous_const ht)
    have e : (innerSL ℝ (condMeanLp ε p (X t)) + innerSL ℝ (condMeanLp ε (lawOf (X t)) (X t))) (drift ε p (X t)) =
        ∫ x, ⟪condMean ε (q t) p x + condMean ε (q t) (q t) x, velocity ε (q t) p x⟫ ∂(q t).meas := by
      change ⟪condMeanLp ε p (X t), drift ε p (X t)⟫ + ⟪condMeanLp ε (lawOf (X t)) (X t), drift ε p (X t)⟫ = _
      rw [← inner_add_left, L2.inner_def, h t ht, lawOf_meas, integral_map (Lp.stronglyMeasurable (X t)).measurable.aemeasurable ?_]
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (condMeanLp ε p (X t)) (condMeanLp ε (lawOf (X t)) (X t)), coeFn_drift ε p (X t),
          coeFn_condMeanLp ε p (X t), coeFn_condMeanLp ε (lawOf (X t)) (X t)] with w a b c d
        rw [a, b, Pi.add_apply, c, d]
      · rw [← lawOf_meas, ← h t ht]
        exact ((mB.aestronglyMeasurable.add mC.aestronglyMeasurable).inner (mB.aestronglyMeasurable.sub mC.aestronglyMeasurable))
    rw [e] at h1
    exact h1.congr (fun s hs => by simp [h s hs]) (by simp [h t ht])
end general

variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)}
theorem defect_static (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (q : PTwo (E d)) : ∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂q.meas - defect ε q γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 =
      2⁻¹ * ∑ i, aCoeff (ρ i) * (2 * ∫ x, x i * velocity ε q γ x i ∂q.meas) := by
  have hβ : ∀ i, 0 < β i := fun i => (hρ i).var_pos
  have e1 : ∫ x, ‖x‖ ^ 2 ∂q.meas = ∑ i, ∫ x, x i ^ 2 ∂q.meas := by
    rw [← integral_finsetSum _ fun i _ => (memLp_coord q i).integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [EuclideanSpace.norm_sq_eq])
  rw [e1, defect, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [selfDefect_add_crossDefect hβ hγ q i (hρ i), aCoeff]; ring
/-- the coordinate `i` on labels -/
def coordLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (i : Fin d) :
    Lp (E d) 2 P →L[ℝ] Lp ℝ 2 P := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).compLpL 2 P
theorem inner_coordLp_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (i : Fin d)
    (γ : PTwo (E d)) (X : Lp (E d) 2 P) : ⟪coordLp P i X, coordLp P i (drift ε γ X)⟫ =
      ∫ x, x i * velocity ε (lawOf X) γ x i ∂(lawOf X).meas := by
  have a1 (Y : Lp (E d) 2 P) : coordLp P i Y =ᵐ[P] fun w => Y w i := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).coeFn_compLpL Y
  have m : AEStronglyMeasurable (fun x : E d => x i * velocity ε (lawOf X) γ x i) (lawOf X).meas :=
    (memLp_coord (lawOf X) i).aestronglyMeasurable.mul ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      ((memLp_condMean ε (lawOf X) γ).sub (memLp_condMean ε (lawOf X) (lawOf X))).aestronglyMeasurable)
  rw [L2.inner_def]
  conv_rhs => rw [lawOf_meas]
  rw [integral_map (Lp.stronglyMeasurable X).measurable.aemeasurable (by rwa [lawOf_meas] at m)]
  refine integral_congr_ae ?_
  filter_upwards [a1 X, a1 (drift ε γ X), coeFn_drift ε γ X] with w a b c
  rw [a, b, c]; simp [mul_comm]
theorem norm_coordLp_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (i : Fin d)
    (Y : Lp (E d) 2 P) : ‖coordLp P i Y‖ ^ 2 = ∫ x, x i ^ 2 ∂(lawOf Y).meas := by
  have a1 : coordLp P i Y =ᵐ[P] fun w => Y w i := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).coeFn_compLpL Y
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, lawOf_meas,
    integral_map (Lp.stronglyMeasurable Y).measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [a1] with w hw
  rw [hw]; simp [sq]
theorem continuous_defect_lawOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) :
    Continuous fun X : Lp (E d) 2 P => defect ε (lawOf X) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 := by
  have e (X : Lp (E d) 2 P) : defect ε (lawOf X) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0 = ∑ i, β i - ‖X‖ ^ 2 -
      2⁻¹ * ∑ i, aCoeff (ρ i) * (2 * ⟪coordLp P i X, coordLp P i (drift ε γ X)⟫) := by
    simp only [inner_coordLp_drift, norm_sq_eq_integral_lawOf]
    linarith [defect_static hγ hρ (lawOf X)]
  simp only [e]
  have := continuous_drift (P := P) ε γ
  fun_prop
theorem IsFlow.hasDerivWithinAt_weighted_moment (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) γ q) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => 2⁻¹ * ∑ i, aCoeff (ρ i) * ∫ x, x i ^ 2 ∂(q s).meas)
      (∑ i, β i - ∫ x, ‖x‖ ^ 2 ∂(q t).meas - defect ε (q t) γ (EuclideanSpace.basisFun (Fin d) ℝ) ρ 0) (Ici 0) t
  := by
  rw [defect_static hγ hρ]
  refine HasDerivWithinAt.const_mul _ (HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.const_mul _ ?_)
  obtain ⟨Ω₁, _, P₁, _, X, hX, h⟩ := hq
  have h1 := ((coordLp P₁ i).hasFDerivAt.comp_hasDerivWithinAt t (hX.hasDerivWithinAt continuous_const ht)).norm_sq
  have h2 : HasDerivWithinAt (fun s => ‖coordLp P₁ i (X s)‖ ^ 2) (2 * ∫ x, x i * velocity ε (q t) γ x i ∂(q t).meas) (Ici 0) t := by
    rw [h t ht, ← inner_coordLp_drift]; exact h1
  exact h2.congr (fun s hs => by simp only [norm_coordLp_sq, h s hs]) (by simp only [norm_coordLp_sq, h t ht])
theorem IsFlow.continuousOn {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ε : ℝ → Coeff} {p : PTwo V} {q : ℝ → PTwo V} (hq : IsFlow ε p q) :
    ContinuousOn q (Ici 0) := by
  obtain ⟨Ω₀, _, P₀, _, X₀, hX₀, hqX⟩ := hq
  exact hX₀.continuous_lawOf_max.continuousOn.congr fun t ht => by
    rw [hqX t ht]; exact congrArg (fun u => lawOf (X₀ u)) (max_eq_left (mem_Ici.1 ht)).symm
theorem IsFlow.intervalIntegrable_sq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ε : ℝ → Coeff} {p : PTwo V} {q : ℝ → PTwo V} (hq : IsFlow ε p q) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => ∫ x, ‖x‖ ^ 2 ∂(q t).meas) volume 0 T :=
  ((continuous_integral_norm_sq.comp_continuousOn hq.continuousOn).mono
    (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
theorem ftc_Ici {G g : ℝ → ℝ} (h : ∀ t ≥ 0, HasDerivWithinAt G (g t) (Ici 0) t) {T : ℝ} (hT : 0 ≤ T)
    (hi : IntervalIntegrable g volume 0 T) : ∫ t in (0 : ℝ)..T, g t = G T - G 0 :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (h t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (h t ht.1.le).mono (Ioi_subset_Ici ht.1.le)) hi
theorem IsFlow.entropy_second_moments {b : E d} {S : Matrix (Fin d) (Fin d) ℝ} {p : PTwo (E d)}
    (hp : HasGaussianMoment p.meas) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q) (hS : S.PosDef)
    (hγ : γ.meas = multivariateGaussian b S) (hKL : InformationTheory.klDiv (q 0).meas γ.meas ≠ ⊤) {T : ℝ} (hT : 0 ≤ T) :
    ε.1 * (negEntropy (q T).meas - negEntropy (q 0).meas) =
      (∫ t in (0 : ℝ)..T, (∫ x, ‖x‖ ^ 2 ∂(q t).meas - ∫ y, ‖y‖ ^ 2 ∂p.meas)) +
        ((payoff ε (q T) p + payoff ε (q T) (q T) / 2) - (payoff ε (q 0) p + payoff ε (q 0) (q 0) / 2))
  := by
  obtain ⟨Φ, hΦ0, hΦ, -⟩ := (characteristic_flow.{0} continuous_const hp hq).2
  obtain ⟨-, -, -, i1, e1⟩ := entropy_flow continuous_const hp hq hS hγ hKL hΦ0 hΦ hT
  have i2 := hq.intervalIntegrable_sq hT
  have hd (t : ℝ) (ht : t ≥ 0) := hq.divergence_eq_deriv_payoff hp ht
  have hd' (t : ℝ) (ht : t ≥ 0) : HasDerivWithinAt (fun s => payoff ε (q s) p + payoff ε (q s) (q s) / 2)
      (∫ y, ‖y‖ ^ 2 ∂p.meas - ∫ x, ‖x‖ ^ 2 ∂(q t).meas - ε.1 * ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas)
      (Ici 0) t := by
    convert (hd t ht).2 using 1
    linarith [(hd t ht).1]
  have i3 : IntervalIntegrable (fun _ : ℝ => ∫ y, ‖y‖ ^ 2 ∂p.meas) volume 0 T := intervalIntegrable_const
  have k := ftc_Ici hd' hT ((i3.sub i2).sub (i1.const_mul _))
  rw [intervalIntegral.integral_sub (i3.sub i2) (i1.const_mul _), intervalIntegral.integral_sub i3 i2,
    intervalIntegral.integral_const_mul] at k
  rw [intervalIntegral.integral_sub i2 i3, e1]
  linarith

end SGF
