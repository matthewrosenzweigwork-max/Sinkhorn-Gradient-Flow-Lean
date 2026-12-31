module
public import SinkhornGradientFlow.Flow.UnitStepMain
public import SinkhornGradientFlow.Flow.IsometryFlow
public import SinkhornGradientFlow.Flow.TestTracking
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Independent.QuantileMix
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Flow.DelayFactors
public import SinkhornGradientFlow.Flow.DelayLaw

/-! # Statements of the introduction and Section 2

N034, l. 2047–2049 of the manuscript: on the line the data (s2:matched) satisfy the hypotheses of Theorem 2.10, and the open
question (s2:open) requires `c ≤ C √ε`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem mapIso_empirical (T : V ≃ᵃⁱ[ℝ] W) {N : ℕ} [NeZero N] (x : Fin N → V) : PTwo.mapIso T (empirical x) = empirical fun i => T (x i) := by
  have hT : Measurable T := T.continuous.measurable
  refine PTwo.ext_meas ?_
  rw [PTwo.mapIso_meas, empirical_meas, empirical_meas, empiricalMeasure, empiricalMeasure, Measure.map_smul, Measure.map_finset_sum' hT.aemeasurable]
  · simp only [Measure.map_dirac' hT]
  · exact hT.aemeasurable

/-- an isometry of the samples moves the laws of the particles -/
theorem particleLaw_mapIso {Ω : Type*} (T : V ≃ᵃⁱ[ℝ] W) (ε : Coeff) (h : ℕ → ℝ) (ξ ζ : ℕ → Ω → V) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) (w : Ω) :
    particleLaw ε h (fun i w => T (ξ i w)) (fun i w => T (ζ i w)) N M k w = PTwo.mapIso T (particleLaw ε h ξ ζ N M k w) := by
  rw [particleLaw, particleLaw, ← iterate_mapIso, mapIso_empirical, mapIso_empirical]

theorem IsSampling.mapIso {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : V ≃ᵃⁱ[ℝ] W) {q₀ p : PTwo V} {ξ ζ : ℕ → Ω → V} (h : IsSampling P q₀ p ξ ζ) :
    IsSampling P (PTwo.mapIso T q₀) (PTwo.mapIso T p) (fun i w => T (ξ i w)) (fun i w => T (ζ i w)) := by
  have hT : Measurable T := T.continuous.measurable
  have hT' : Measurable fun (x : ℕ → V) i => T (x i) := by
    refine measurable_pi_iff.2 fun i => hT.comp (measurable_pi_apply i)
  exact ⟨fun i => HasLaw.comp ⟨hT.aemeasurable, (PTwo.mapIso_meas T q₀).symm⟩ (h.hasLaw_init i),
    fun i => HasLaw.comp ⟨hT.aemeasurable, (PTwo.mapIso_meas T p).symm⟩ (h.hasLaw_target i),
    h.iIndep_init.comp (fun _ => T) fun _ => hT, h.iIndep_target.comp (fun _ => T) fun _ => hT, h.indep.comp hT' hT'⟩
end

theorem exists_notMem_of_prob_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (h : P A < 1) : ∃ w, w ∉ A := by
  by_contra! hcon
  rw [eq_univ_of_forall hcon, measure_univ] at h
  exact lt_irrefl _ h

/-- **l. 2046–2049**: for `d = 1` the hypotheses (s2:matched) give those of Theorem 2.10, and (s2:open) is possible only for `c ≤ C √ε`, with an absolute constant -/
theorem line_matched : ∃ C : ℝ, ∀ (ε : Coeff) (p γ : PTwo (E 1)) (U : E 1 → ℝ), IsMatchedTarget ε p U → γ.meas = stdGaussian (E 1) →
    (∀ p₁ : PTwo ℝ, p₁.meas = p.meas.map (fun x => x 0) → p₁ ∈ targetClass 2 (1 / 2) 2 ∧ ∫ x, x ∂p₁.meas = 0 ∧ ε.1 ≤ min 1 (totalVar p₁)) ∧
    ∀ (φ : E 1 → ℝ) (h c : ℝ) (K : ℕ), IsTest φ → 0 < h → h ≤ 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → E 1),
      IsSampling P γ p ξ ζ →
      (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        P {w | ¬ ∀ k ≥ K, c ≤ gap φ (particleLaw ε (fun _ => h) ξ ζ N M k w) p} ≤ ENNReal.ofReal δ) → c ≤ C * √ε.1 := by
  obtain ⟨C, H⟩ := unit_step_line
  refine ⟨C, fun ε p γ U hU hγ => ?_⟩
  set S : ℝ ≃ᵃⁱ[ℝ] E 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.toAffineIsometryEquiv with hS
  have hS0 (x : ℝ) : S x 0 = x := OrthonormalBasis.singleton_repr _ _
  set T : E 1 ≃ᵃⁱ[ℝ] ℝ := S.symm
  have hT (x : E 1) : T x = x 0 := by rw [← hS0 (T x)]; simp [T]
  have hTf : (T : E 1 → ℝ) = fun x => x 0 := funext hT
  have hp : p ∈ targetClass 2 (1 / 2) 2 := ⟨U, contDiffOn_univ.1 (hU.analytic.analyticOn.contDiffOn uniqueDiffOn_univ), hU.lower, hU.upper, hU.potential⟩
  have hvar : ε.1 ≤ totalVar p := by
    have h1 := hU.coeff.2 (EuclideanSpace.single 0 1)
    have h2 (x : E 1) : ⟪(EuclideanSpace.single 0 1 : E 1), x⟫ = x 0 := by simp [EuclideanSpace.inner_single_left]
    have h0 : ∫ x, x 0 ∂p.meas = 0 := by
      have := (EuclideanSpace.proj 0 : E 1 →L[ℝ] ℝ).integral_comp_comm (p.memLp_id.integrable (by norm_num))
      simpa [hU.centred] using this
    rw [covarianceBilin_self p.memLp_id] at h1
    simp only [h2] at h1
    rw [variance_of_integral_eq_zero (by fun_prop) h0] at h1
    rw [totalVar, hU.centred]
    simp only [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simpa using h1
  have hline : PTwo.mapIso T p ∈ targetClass 2 (1 / 2) 2 ∧ ∫ x, x ∂(PTwo.mapIso T p).meas = 0 ∧ ε.1 ≤ min 1 (totalVar (PTwo.mapIso T p)) := by
    refine ⟨mapIso_mem_targetClass T le_rfl hp, ?_, ?_⟩
    · rw [integral_id_mapIso, hU.centred, hT]; rfl
    · rw [totalVar_mapIso]; exact le_min hU.coeff.1 hvar
  refine ⟨fun p₁ hp₁ => ?_, ?_⟩
  · have : p₁ = PTwo.mapIso T p := PTwo.ext_meas (by rw [hp₁, PTwo.mapIso_meas, hTf])
    exact this ▸ hline
  intro φ h c K ⟨a, b, hab, _, hφ⟩ hh hh1 Ω _ P _ ξ ζ hs hopen
  have hγ1 : (PTwo.mapIso T γ).meas = gaussianReal 0 1 := by
    have h1 : (gaussianReal 0 1).map S = stdGaussian (E 1) := (gaussianReal_map_line S hS0).trans (by simp)
    rw [PTwo.mapIso_meas, hγ, ← h1, Measure.map_map T.continuous.measurable S.continuous.measurable]
    have h2 : (T : E 1 → ℝ) ∘ S = id := funext fun x => S.symm_apply_apply x
    rw [h2, Measure.map_id]
  obtain ⟨Q, hQ, -⟩ := existsUnique_quantilePath (PTwo.mapIso T γ) (PTwo.mapIso T p) hh hh1
  obtain ⟨n₁, h1⟩ := hopen (1 / 3) (by norm_num)
  obtain ⟨n₂, h2⟩ := (H _ _ hγ1 hline.1 hline.2.1 ε hline.2.2).2 Ω P _ _ (hs.mapIso T) (1 / 3) (by norm_num)
  have e1 := h1 (max n₁ n₂ + 1) (max n₁ n₂ + 1) (by omega) (by omega)
  have e2 := h2 (max n₁ n₂ + 1) (max n₁ n₂ + 1) (by omega) (by omega)
  have h3 := (measure_union_le (μ := P) _ _).trans (add_le_add e1 e2)
  have h4 : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) < 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    norm_num
  obtain ⟨w, hw⟩ := exists_notMem_of_prob_lt_one (h3.trans_lt h4)
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hw
  have hb : (b : ℝ) ≤ 1 := by have := a.2; have h4 : (a : ℝ) + b ≤ 1 := mod_cast hab; linarith
  have key (k : ℕ) (hk : K ≤ k) : c ≤ (1 - h) ^ k * dist γ p + C * √ε.1 := by
    have g1 := hw.1 k hk
    have g2 := (hw.2 h Q hh hh1 hQ k).2
    rw [particleLaw_mapIso, dist_mapIso, dist_mapIso] at g2
    refine g1.trans ((le_abs_self _).trans ((StartText.abs_gap_le_mul_dist hφ _ _).trans (le_trans ?_ g2)))
    exact mul_le_of_le_one_left dist_nonneg hb
  have hlim : Tendsto (fun k : ℕ => (1 - h) ^ k * dist γ p + C * √ε.1) atTop (𝓝 (0 * dist γ p + C * √ε.1)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const _).add_const _
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_ge_atTop K).mono key)

end SGF
