module
public import SinkhornGradientFlow.Nested.FactorCubes

/-! # Statements of the introduction and Section 2

N015, l. 924–930 of the manuscript, (s2:kernel): for Gaussian moments the square roots of the masses of the unit lattice cubes are summable,
the factors are finite, and the expanded square bounds the divergence from below. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

variable {d : ℕ}

theorem iUnion_unitCube : ⋃ n : Fin d → ℤ, unitCube n = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊x i⌋, fun i => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩

theorem pairwise_disjoint_unitCube : Pairwise (Function.onFun Disjoint (unitCube (d := d))) := fun n m hnm => by
  refine Set.disjoint_left.2 fun x h1 h2 => hnm (funext fun i => ?_)
  rw [← Int.floor_eq_iff.2 (h1 i), Int.floor_eq_iff.2 (h2 i)]

/-- the square roots of the masses of the cubes are summable under a Gaussian moment -/
theorem summable_sqrt_unitCube {q : PTwo (E d)} (hq : HasGaussianMoment q.meas) : Summable fun n : Fin d → ℤ => √(q.meas.real (unitCube n)) := by
  obtain ⟨b, hb, hi⟩ := hq
  set B := ∫ x, Real.exp (b * ‖x‖ ^ 2) ∂q.meas
  have B0 : 0 ≤ B := integral_nonneg fun _ => (Real.exp_pos _).le
  set F : E d → ℝ := fun x => √B * Real.exp (b * d) * Real.exp (-(b / 4 * ‖x‖ ^ 2)) with hF
  have hFi : Integrable F := by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d) (b := ((b / 4 : ℝ) : ℂ)) (by simpa using by positivity) 0 0).norm
    refine Integrable.const_mul (this.congr (ae_of_all _ fun x => ?_)) _
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1; norm_cast; simp
  have hsum := (hasSum_integral_iUnion (μ := (volume : Measure (E d))) (f := F) (fun n => measurableSet_unitCube n) pairwise_disjoint_unitCube hFi.integrableOn).summable
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hsum
  have hsq (x y : E d) (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * d := by
    have h1 := norm_sub_sq_le_of_mem_unitCube hx hy
    have h2 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
    have h3 := pow_le_pow_left₀ (norm_nonneg x) h2 2
    nlinarith [sq_nonneg (‖x - y‖ - ‖y‖)]
  -- the bound at every point of the cube
  have key (x : E d) (hx : x ∈ unitCube n) : √(q.meas.real (unitCube n)) ≤ F x := by
    have h1 : Real.exp (b * ((‖x‖ ^ 2 - 2 * d) / 2)) * q.meas.real (unitCube n) ≤ B := by
      calc _ = ∫ _ in unitCube n, Real.exp (b * ((‖x‖ ^ 2 - 2 * d) / 2)) ∂q.meas := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in unitCube n, Real.exp (b * ‖y‖ ^ 2) ∂q.meas := by
            refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn (measurableSet_unitCube n) fun y hy => ?_
            have := hsq x y hx hy
            gcongr; linarith
        _ ≤ B := setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have h2 : q.meas.real (unitCube n) ≤ F x ^ 2 := by
      have e : F x ^ 2 = Real.exp (-(b * ((‖x‖ ^ 2 - 2 * d) / 2))) * (Real.exp (b * d) * B) := by
        simp only [hF]
        rw [mul_pow, mul_pow, Real.sq_sqrt B0, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have : Real.exp (((2 : ℕ) : ℝ) * (b * d)) * Real.exp (((2 : ℕ) : ℝ) * -(b / 4 * ‖x‖ ^ 2)) = Real.exp (-(b * ((‖x‖ ^ 2 - 2 * d) / 2))) * Real.exp (b * d) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        linear_combination B * this
      rw [e]
      have h3 : q.meas.real (unitCube n) ≤ Real.exp (-(b * ((‖x‖ ^ 2 - 2 * d) / 2))) * B := by
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]; linarith
      refine h3.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left B0 (Real.one_le_exp (by positivity))) (Real.exp_pos _).le)
    exact Real.sqrt_le_iff.2 ⟨by simp only [hF]; positivity, h2⟩
  calc √(q.meas.real (unitCube n)) = ∫ _ in unitCube n, √(q.meas.real (unitCube n)) := by
        rw [setIntegral_const, measureReal_def (volume : Measure (E d)), volume_unitCube, ENNReal.toReal_one, one_smul]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)) hFi.integrableOn (measurableSet_unitCube n) key

theorem isFiniteMeasure_selfFactor (ε : Coeff) {q : PTwo (E d)} (hq : HasGaussianMoment q.meas) {f : E d → ℝ} (hf : IsDualPair ε q q f f) :
    IsFiniteMeasure (selfFactor ε q f) := by
  obtain ⟨b, hb, hi⟩ := hq
  obtain ⟨C, hC⟩ := exists_selfFactor_univ_le d ε hb (∫ x, Real.exp (b * ‖x‖ ^ 2) ∂q.meas)
  exact ⟨(hC q f hf (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)).ge).trans_lt ENNReal.ofReal_lt_top⟩

/-- **l. 924–930**: for Gaussian moments the square roots of the masses of the unit lattice cubes are summable, both factors are finite, and the expanded square
bounds `S_ε` from below; `K(x,y) = e^{-|x-y|²/(2ε)}` -/
theorem kernel_lower_bound {d : ℕ} (ε : Coeff) {q p : PTwo (E d)} (hq : HasGaussianMoment q.meas) (hp : HasGaussianMoment p.meas) {f g : E d → ℝ}
    (hf : IsDualPair ε q q f f) (hg : IsDualPair ε p p g g) :
    let K : Measure (E d) → Measure (E d) → ℝ := fun μ ν => ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) ∂ν ∂μ
    let σq := selfFactor ε q f
    let σp := selfFactor ε p g
    Summable (fun n : Fin d → ℤ => √(q.meas.real (unitCube n))) ∧ IsFiniteMeasure σq ∧ IsFiniteMeasure σp ∧
      ε.1 / 2 * (K σq σq - K σq σp - K σp σq + K σp σp) ≤ sinkhornDiv ε q p := by
  intro K σq σp
  have fq : IsFiniteMeasure σq := isFiniteMeasure_selfFactor ε hq hf
  have fp : IsFiniteMeasure σp := isFiniteMeasure_selfFactor ε hp hg
  refine ⟨summable_sqrt_unitCube hq, fq, fp, ?_⟩
  have hε := ε.2
  have conv (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : K μ ν = (∫⁻ x, ∫⁻ y, gaussK ε x y ∂ν ∂μ).toReal := by
    have hm : Measurable fun z : E d × E d => gaussK ε z.1 z.2 := by unfold gaussK; fun_prop
    have b1 (x : E d) : ∫⁻ y, gaussK ε x y ∂ν ≤ ν univ := by
      calc _ ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun y => by
            rw [gaussK, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
            rw [neg_div]; exact neg_nonpos.2 (by positivity)
        _ = _ := by simp
    have e (x : E d) : ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) ∂ν = (∫⁻ y, gaussK ε x y ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop)
    change ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) ∂ν ∂μ = _
    simp only [e]
    exact integral_toReal hm.lintegral_prod_right'.aemeasurable (ae_of_all _ fun x => (b1 x).trans_lt (measure_lt_top _ _))
  have self {q : PTwo (E d)} {f : E d → ℝ} (hf : IsDualPair ε q q f f) : ∫⁻ x, ∫⁻ y, gaussK ε x y ∂selfFactor ε q f ∂selfFactor ε q f = 1 := by
    have h := congrArg (fun μ : Measure (E d) => μ univ) hf.eq_withDensity_factor
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have symm : K σp σq = K σq σp := by
    rw [conv, conv, lintegral_lintegral_swap]
    · simp only [gaussK, norm_sub_rev]
    · exact Measurable.aemeasurable (by unfold gaussK Function.uncurry; fun_prop)
  rw [symm, conv σq σq, conv σp σp, conv σq σp, self hf, self hg, ENNReal.toReal_one]
  have := hf.le_sinkhornDiv hg
  refine le_trans (le_of_eq ?_) this
  ring

end SGF
