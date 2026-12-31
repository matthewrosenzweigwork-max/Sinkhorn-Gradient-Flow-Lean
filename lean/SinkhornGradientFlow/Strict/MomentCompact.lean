module
public import SinkhornGradientFlow.Flow.Limits

/-! # Laws with a common Gaussian moment

They form a compact set in `W₂`. Hence on such a set `W₂` is controlled by finitely many bounded continuous functions; this
replaces the rounding map in the sampling event of Theorem 5.2 (l. 5899–5921). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- laws with `∫ e^{b|y|²} ≤ M` -/
@[expose] def gaussianSet (b : ℝ) (M : ℝ≥0∞) : Set (PTwo V) :=
  {q | ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas ≤ M}

theorem isCompact_gaussianSet {b : ℝ} (hb : 0 < b) {M : ℝ≥0∞} (hM : M ≠ ⊤) : IsCompact (gaussianSet V b M) := by
  have hcl : IsClosed (gaussianSet V b M) := isClosed_setOf_lintegral_exp_sq_le b M
  rw [← hcl.closure_eq]
  refine (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top (0 : V)).2
    fun η hη => ?_
  have hlim : Tendsto (fun R : ℝ≥0 => ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ≥0 => 32 / (b ^ 2 * (R : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ≥0 => (R : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
      exact (((tendsto_pow_atTop two_ne_zero).comp h0).const_mul_atTop (by positivity : 0 < b ^ 2)).const_div_atTop 32
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (.inr hM) (b := M)
    simpa using h2
  obtain ⟨R, hR, hR0⟩ := ((hlim.eventually (ge_mem_nhds hη)).and (eventually_gt_atTop 0)).exists
  have hR0' : (0 : ℝ) < R := hR0
  refine ⟨R, fun (q : PTwo V) hq => ?_⟩
  rw [setLIntegral_edist_eq]
  refine le_trans ?_ hR
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂q.meas := by
        refine lintegral_mono fun y => ?_
        have h3 := indicator_sq_add_le (x := (0 : V)) (z := y) (zero_le_one (α := ℝ)) le_rfl hb hR0'
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [indicator_apply] using h3
    _ = ENNReal.ofReal (32 / (b ^ 2 * (R : ℝ) ^ 2)) * ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂q.meas :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ _ := by gcongr; exact hq

/-- on `gaussianSet`, finitely many bounded continuous functions control `W₂` -/
theorem exists_finset_dist_lt {b : ℝ} (hb : 0 < b) {M : ℝ≥0∞} (hM : M ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : Finset (V →ᵇ ℝ)) (t : ℝ), 0 < t ∧ ∀ p ∈ gaussianSet V b M, ∀ p' ∈ gaussianSet V b M,
      (∀ φ ∈ Φ, |∫ x, φ x ∂p.meas - ∫ x, φ x ∂p'.meas| < t) → dist p p' < δ := by
  classical
  have hK := (isCompact_gaussianSet (V := V) hb hM).prod (isCompact_gaussianSet (V := V) hb hM)
  have hK' : IsCompact ((gaussianSet V b M ×ˢ gaussianSet V b M) ∩ {z | δ ≤ dist z.1 z.2}) :=
    hK.inter_right (isClosed_le continuous_const continuous_dist)
  have hc : ∀ φ : V →ᵇ ℝ, Continuous fun p : PTwo V => ∫ x, φ x ∂p.meas := fun φ =>
    (ProbabilityMeasure.continuous_integral φ).comp
      (WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V))
  -- the sets on which one function separates the two laws
  let U : (V →ᵇ ℝ) × ℕ → Set (PTwo V × PTwo V) := fun i =>
    {z | 1 / ((i.2 : ℝ) + 1) < |∫ x, i.1 x ∂z.1.meas - ∫ x, i.1 x ∂z.2.meas|}
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const
    (((hc i.1).comp continuous_fst).sub ((hc i.1).comp continuous_snd)).abs
  obtain ⟨I, hI⟩ := hK'.elim_finite_subcover U hU fun z hz => by
    have hne : z.1 ≠ z.2 := fun h => absurd (hδ.trans_le hz.2) (by rw [h, dist_self]; exact lt_irrefl _)
    obtain ⟨φ, hφ⟩ : ∃ φ : V →ᵇ ℝ, ∫ x, φ x ∂z.1.meas ≠ ∫ x, φ x ∂z.2.meas := by
      by_contra! h
      exact hne (PTwo.ext_meas (ext_of_forall_integral_eq_of_IsFiniteMeasure h))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hφ))
    exact mem_iUnion.2 ⟨(φ, n), hn⟩
  obtain ⟨t, ht0, ht⟩ : ∃ t > 0, ∀ i ∈ I, t ≤ 1 / ((i.2 : ℝ) + 1) := by
    refine ⟨1 / ((I.sup Prod.snd : ℕ) + 1), by positivity, fun i hi => ?_⟩
    have : (i.2 : ℝ) ≤ (I.sup Prod.snd : ℕ) := Nat.cast_le.2 (Finset.le_sup (f := Prod.snd) hi)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨I.image Prod.fst, t, ht0, fun p hp p' hp' h => ?_⟩
  by_contra hcon
  obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 (hI ⟨mk_mem_prod hp hp', not_lt.1 hcon⟩)
  exact absurd ((h i.1 (Finset.mem_image_of_mem _ hi)).trans_le (ht i hi)) (not_lt.2 (le_of_lt hz))

end SGF
