module
public import SinkhornGradientFlow.Linear.Directional
public import SinkhornGradientFlow.Linear.Semigroup
public import SinkhornGradientFlow.Flow.Characteristic
public import Mathlib.Analysis.ODE.Gronwall

/-! # From the velocity to the characteristics (l. 5476–5499)

The displacement of the characteristics from `p` follows the linear semigroup up to `o(δ)`, uniformly on bounded time intervals. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}

/-- evaluation at a variable of law `p`, as a continuous linear map -/
theorem exists_evalL {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : Lp V 2 P} (hG : lawOf G = p) :
    ∃ E : GradientFields p →L[ℝ] Lp V 2 P, ∀ J, E J = compL J.toLp G := by
  have hm := measurePreserving_lawOf G
  rw [hG] at hm
  let E₀ : Lp V 2 p.meas →L[ℝ] Lp V 2 P := (Lp.compMeasurePreservingₗᵢ ℝ G hm).toContinuousLinearMap
  let E₁ : gradientSpace p →L[ℝ] Lp V 2 P := E₀.comp (gradientSpace p).subtypeL
  refine ⟨E₁, fun J => ?_⟩
  change Lp.compMeasurePreserving G hm J.toLp = _
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving J.toLp hm, coeFn_compL_law hG (Lp.memLp J.toLp)] with w w1 w2
  rw [w1, w2]; rfl

/-- the derivative of the velocity, uniformly along an orbit of the semigroup -/
theorem exists_drift_expansion_orbit (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) (H : GradientFields p) (T : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ t ∈ Icc (0 : ℝ) T, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G Z : Lp V 2 P),
      lawOf G = p → ‖drift ε p Z - δ • compL (A (NormedSpace.exp (t • A) H)).toLp G‖ ≤
        3 * linLip ε m * ‖Z - (G + δ • compL (NormedSpace.exp (t • A) H).toLp G)‖ + η * |δ| := by
  have hc0 := linLip_nonneg (ε := ε) hm
  set θ := η / (2 * (3 * linLip ε m + ‖A‖ + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : (3 * linLip ε m + ‖A‖) * θ ≤ η / 2 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg A]
  have hcont : Continuous fun t : ℝ => NormedSpace.exp (t • A) H :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_apply A H t).continuousAt
  have hK : IsCompact ((fun t : ℝ => NormedSpace.exp (t • A) H) '' Icc 0 T) := isCompact_Icc.image hcont
  obtain ⟨s, -, hs, hcov⟩ := hK.finite_cover_balls hθ0
  choose r hr D using fun J : GradientFields p => exists_drift_expansion hm hU hA J (by positivity : 0 < η / 2)
  have h1 : ∃ δ₀ > 0, ∀ J ∈ s, δ₀ ≤ r J := by
    have h2 : ∀ᶠ δ₀ in 𝓝[>] (0 : ℝ), ∀ J ∈ s, δ₀ ≤ r J :=
      (Filter.eventually_all_finite hs).2 fun J _ => nhdsWithin_le_nhds (Iic_mem_nhds (hr J))
    obtain ⟨δ₀, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨δ₀, h4, h3⟩
  obtain ⟨δ₀, h0, hle⟩ := h1
  refine ⟨δ₀, h0, fun δ hδ t ht {Ω} _ {P} _ G Z hG => ?_⟩
  obtain ⟨J, hJ, hn⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem _ ht))
  rw [Metric.mem_ball, dist_eq_norm] at hn
  refine (drift_estimate_of_near hG (by positivity) hn.le (D J δ (hδ.trans (hle J hJ)) G Z hG)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) _)
  linarith

/-- **differentiation of the characteristics** -/
theorem exists_characteristic_expansion (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) (H : GradientFields p) (T : ℝ) {κ : ℝ}
    (hκ : 0 < κ) : ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp V 2 P),
      lawOf G = p → ∀ X : ℝ → Lp V 2 P, IsCharacteristicCurve (fun _ => ε) p X → X 0 = G + δ • compL H.toLp G →
        ∀ t ∈ Icc 0 T, ‖X t - G - δ • compL (NormedSpace.exp (t • A) H).toLp G‖ ≤ κ * |δ| := by
  have hc0 := linLip_nonneg (ε := ε) hm
  set K := 3 * linLip ε m + 1 with hK
  have hK0 : 0 < K := by positivity
  set η := κ * K * Real.exp (-(K * T)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₀, h0, D⟩ := exists_drift_expansion_orbit hm hU hA H T hη0
  refine ⟨δ₀, h0, fun δ hδ {Ω} _ {P} _ G hG X hX hX0 t ht => ?_⟩
  obtain ⟨E, hE⟩ := exists_evalL hG
  have hXc := hX.continuousOn
  have dE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => E (NormedSpace.exp (s • A) H)) (E (A (NormedSpace.exp (s • A) H))) s := fun s =>
    E.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_apply A H s)
  have hd : ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun s => X s - (G + δ • E (NormedSpace.exp (s • A) H)))
      (drift ε p (X s) - δ • E (A (NormedSpace.exp (s • A) H))) (Ici s) s := fun s hs =>
    ((hX.hasDerivWithinAt continuous_const hs.1).mono (Ici_subset_Ici.2 hs.1)).sub
      ((((dE s).const_smul δ).const_add G).hasDerivWithinAt)
  have hc : ContinuousOn (fun s => X s - (G + δ • E (NormedSpace.exp (s • A) H))) (Icc 0 T) :=
    (hXc.mono Icc_subset_Ici_self).sub fun s _ => (((dE s).const_smul δ).const_add G).continuousAt.continuousWithinAt
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := η * |δ|) hc hd ?_ ?_ t ht
  · rw [hE, sub_zero, gronwallBound_of_K_ne_0 hK0.ne', ← sub_sub] at hb
    beta_reduce at hb
    rw [zero_mul, zero_add] at hb
    refine hb.trans ?_
    have h1 : Real.exp (K * t) ≤ Real.exp (K * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0.le)
    calc η * |δ| / K * (Real.exp (K * t) - 1) ≤ η * |δ| / K * Real.exp (K * T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = κ * |δ| * (Real.exp (-(K * T)) * Real.exp (K * T)) := by rw [hη]; field_simp
      _ = κ * |δ| := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · rw [zero_smul, NormedSpace.exp_zero, hE, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, hX0, sub_self, norm_zero]
  · intro s hs
    have h1 := D δ hδ s ⟨hs.1, hs.2.le⟩ G (X s) hG
    simp only [hE]
    refine h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (norm_nonneg _)) _)

end SGF.Lin
