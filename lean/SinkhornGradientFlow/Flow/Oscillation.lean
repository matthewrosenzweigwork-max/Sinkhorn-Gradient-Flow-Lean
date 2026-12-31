module
public import SinkhornGradientFlow.Flow.Perturbation
public import SinkhornGradientFlow.GaussianTarget.Reference
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.Flow.Empirical

/-! # Oscillating perturbations of the standard Gaussian law

Support for the lower bound in Theorem 2.3 (manuscript lines 4640–4735): `u = 1 + a (cos (ν x_i) - e^{-ν²/2})`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ}

/-- a Lipschitz function separates two laws at most as much as the distance -/
theorem abs_integral_sub_le_dist {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {f : V → ℝ} (hf : LipschitzWith 1 f) (q q' : PTwo V) :
    |∫ x, f x ∂q.meas - ∫ x, f x ∂q'.meas| ≤ dist q q' := by
  have hfi (r : PTwo V) : Integrable f r.meas := by
    refine ((integrable_const |f 0|).add r.integrable_norm).mono' hf.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h1 := hf.dist_le_mul x 0
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at h1
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith
  obtain ⟨π, hP, X, Y, hπ, hX, hY, -, -, hd⟩ := exists_isCoupling_norm_eq_dist q q'
  rw [← hd, ← hπ.integral_comp_fst (hfi q).1, ← hπ.integral_comp_snd (hfi q').1,
    ← integral_sub (hπ.integrable_comp_fst (hfi q)) (hπ.integrable_comp_snd (hfi q'))]
  have hD := Lp.memLp (X - Y)
  have h1 : |∫ z : V × V, f z.1 - f z.2 ∂π| ≤ ∫ z, ‖(X - Y) z‖ ∂π := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hD.integrable (by norm_num)).norm ?_
    filter_upwards [Lp.coeFn_sub X Y, hX, hY] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul z.1 z.2
  refine h1.trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  have h2 : ‖X - Y‖ ^ 2 = ∫ z, ‖(X - Y) z‖ ^ 2 ∂π := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
  rw [h2]
  have h3 := variance_nonneg (fun z => ‖(X - Y) z‖) π
  rw [variance_eq_sub hD.norm] at h3
  simpa using h3

theorem integrable_cos (μ : Measure (E d)) [IsFiniteMeasure μ] (n : ℝ) (i : Fin d) :
    Integrable (fun y => Real.cos (n * y i)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)

/-- the characteristic function of a Gaussian law along a coordinate -/
theorem integral_cos_coord_gaussian (b : E d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (n : ℝ) (i : Fin d) :
    ∫ y, Real.cos (n * y i) ∂(multivariateGaussian b S) = Real.exp (-(n ^ 2 * S i i / 2)) * Real.cos (n * b i) := by
  have h := charFun_multivariateGaussian (μ := b) hS (EuclideanSpace.single i n)
  have h1 (y : E d) : ⟪y, EuclideanSpace.single i n⟫ = n * y i := by
    rw [EuclideanSpace.inner_single_right]; simp
  have h2 : (EuclideanSpace.single i n : E d).ofLp ⬝ᵥ S.mulVec (EuclideanSpace.single i n : E d).ofLp = n ^ 2 * S i i := by
    simp [EuclideanSpace.single, Matrix.mulVec_single]; ring
  rw [charFun_apply] at h
  have h3 := congrArg Complex.re h
  rw [real_inner_comm, h1, h2] at h3
  have hi : Integrable (fun y : E d => Complex.exp (⟪y, EuclideanSpace.single i n⟫ * Complex.I)) (multivariateGaussian b S) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  have h4 : (∫ y, Complex.exp (⟪y, EuclideanSpace.single i n⟫ * Complex.I) ∂(multivariateGaussian b S)).re =
      ∫ y, Real.cos (n * y i) ∂(multivariateGaussian b S) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [h1, RCLike.re_eq_complex_re]
    exact Complex.exp_ofReal_mul_I_re _
  rw [h4] at h3
  rw [h3, Complex.exp_re]
  congr 2
  · simp [-Complex.ofReal_pow]
  · simp [-Complex.ofReal_pow]

/-- the oscillating density -/
def oscDensity (a n : ℝ) (i : Fin d) (x : E d) : ℝ := 1 + a * (Real.cos (n * x i) - Real.exp (-(n ^ 2 / 2)))

variable {a n : ℝ} {i : Fin d}

theorem abs_oscDensity_sub_one_le (ha : 0 ≤ a) (x : E d) : |oscDensity a n i x - 1| ≤ 2 * a := by
  have h1 := Real.abs_cos_le_one (n * x i)
  have h2 := Real.exp_pos (-(n ^ 2 / 2))
  have h3 : Real.exp (-(n ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg n])
  rw [abs_le] at h1
  rw [oscDensity, add_sub_cancel_left, abs_mul, abs_of_nonneg ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) ha

theorem oscDensity_mem (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (x : E d) :
    1 / 2 ≤ oscDensity a n i x ∧ oscDensity a n i x ≤ 2 := by
  have := abs_le.1 (abs_oscDensity_sub_one_le (n := n) (i := i) ha x)
  constructor <;> linarith

theorem continuous_oscDensity : Continuous (oscDensity (d := d) a n i) := by unfold oscDensity; fun_prop

theorem analyticOnNhd_oscDensity : AnalyticOnNhd ℝ (oscDensity (d := d) a n i) univ := by
  intro x _
  have h1 : AnalyticAt ℝ (fun x : E d => n * x i) x :=
    analyticAt_const.mul ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).analyticAt x)
  exact analyticAt_const.add (analyticAt_const.mul ((Real.analyticAt_cos.comp h1).sub analyticAt_const))

theorem integrable_oscDensity (μ : Measure (E d)) [IsFiniteMeasure μ] : Integrable (oscDensity a n i) μ :=
  (integrable_const _).add (((integrable_cos μ n i).sub (integrable_const _)).const_mul a)

theorem integral_oscDensity (μ : Measure (E d)) [IsProbabilityMeasure μ] : ∫ x, oscDensity a n i x ∂μ =
    1 + a * (∫ x, Real.cos (n * x i) ∂μ - Real.exp (-(n ^ 2 / 2))) := by
  have h1 : Integrable (fun x : E d => a * (Real.cos (n * x i) - Real.exp (-(n ^ 2 / 2)))) μ :=
    ((integrable_cos μ n i).sub (integrable_const _)).const_mul a
  unfold oscDensity
  rw [integral_add (integrable_const _) h1,
    integral_const_mul, integral_sub (integrable_cos μ n i) (integrable_const _)]
  simp

section law
variable {γ : PTwo (E d)}

theorem integral_cos_standard (hγ : γ.meas = multivariateGaussian 0 1) (n : ℝ) (i : Fin d) :
    ∫ x, Real.cos (n * x i) ∂γ.meas = Real.exp (-(n ^ 2 / 2)) := by
  rw [hγ, integral_cos_coord_gaussian 0 Matrix.PosSemidef.one]; simp

/-- the oscillating law -/
theorem exists_oscLaw (hγ : γ.meas = multivariateGaussian 0 1) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (n : ℝ) (i : Fin d) :
    ∃ q : PTwo (E d), q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscDensity a n i x) := by
  set μ := γ.meas.withDensity fun x => ENNReal.ofReal (oscDensity a n i x) with hμ
  have h0 (x : E d) : 0 ≤ oscDensity a n i x := by linarith [(oscDensity_mem (n := n) (i := i) ha ha' x).1]
  have hP : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_oscDensity _) (ae_of_all _ h0), integral_oscDensity,
      integral_cos_standard hγ]
    simp⟩
  have hle : μ ≤ (2 : ℝ≥0∞) • γ.meas := by
    rw [hμ, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    simpa using ENNReal.ofReal_le_ofReal (oscDensity_mem ha ha' x).2
  have hm : MemLp (fun x : E d => x) 2 μ := (γ.memLp_id.smul_measure (by simp)).mono_measure hle
  have hm' : HasFiniteMoment 2 ((⟨μ, hP⟩ : ProbabilityMeasure (E d)) : Measure (E d)) := hasFiniteMoment_iff_memLp_id.2 hm
  exact ⟨WassersteinSpace.mk ⟨μ, hP⟩ hm', PTwo.meas_mk _ _⟩

variable {q : PTwo (E d)}

/-- the entropy of the oscillating law -/
theorem klDiv_oscLaw_le (ha : 0 ≤ a) (ha' : a ≤ 1 / 4)
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscDensity a n i x)) :
    InformationTheory.klDiv q.meas γ.meas ≤ ENNReal.ofReal ((2 * a) ^ 2) := by
  have h0 (x : E d) : 0 ≤ oscDensity a n i x := by linarith [(oscDensity_mem (n := n) (i := i) ha ha' x).1]
  refine (Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le q.meas γ.meas (δ := 2 * a)
    fun A hA => ?_).trans_eq (by simp)
  have hi := (integrable_oscDensity (a := a) (n := n) (i := i) γ.meas).integrableOn (s := A)
  have h1 : q.meas.real A = ∫ x in A, oscDensity a n i x ∂γ.meas := by
    rw [measureReal_def, hq, withDensity_apply _ hA, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hi.1]
  have h2 : γ.meas.real A = ∫ x in A, (1 : ℝ) ∂γ.meas := by simp
  rw [h1, h2, ← integral_sub hi (integrable_const _), ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, mul_one]
  exact abs_oscDensity_sub_one_le ha x

/-- the distance of the oscillating law from the Gaussian law -/
theorem le_dist_oscLaw (hγ : γ.meas = multivariateGaussian 0 1) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (hn : 1 ≤ n)
    (hq : q.meas = γ.meas.withDensity fun x => ENNReal.ofReal (oscDensity a n i x)) :
    a / (6 * n) ≤ dist q γ := by
  have hn0 : 0 < n := by linarith
  have h0 (x : E d) : 0 ≤ oscDensity a n i x := by linarith [(oscDensity_mem (n := n) (i := i) ha ha' x).1]
  have hL : LipschitzWith 1 fun x : E d => n⁻¹ * Real.cos (n * x i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : |Real.cos (n * x i) - Real.cos (n * y i)| ≤ |n * x i - n * y i| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (n * x i) (n * y i)
    have h2 : |x i - y i| ≤ dist x y := by
      rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) i
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hn0), NNReal.coe_one, one_mul]
    rw [← mul_sub, abs_mul, abs_of_pos hn0] at h1
    calc _ ≤ n⁻¹ * (n * |x i - y i|) := by gcongr
      _ = |x i - y i| := by field_simp
      _ ≤ _ := h2
  refine le_trans ?_ ((le_abs_self _).trans (abs_integral_sub_le_dist hL q γ))
  have hc := integral_cos_standard hγ n i
  have hc2 := integral_cos_standard hγ (2 * n) i
  set e := Real.exp (-(n ^ 2 / 2)) with he
  have i1 := integrable_cos γ.meas n i
  have i2 := integrable_cos γ.meas (2 * n) i
  have h1 : ∫ x, n⁻¹ * Real.cos (n * x i) ∂q.meas =
      ∫ x, n⁻¹ * ((1 - a * e) * Real.cos (n * x i) + (a / 2 + a / 2 * Real.cos (2 * n * x i))) ∂γ.meas := by
    rw [hq, integral_withDensity_ofReal continuous_oscDensity.measurable h0]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have := Real.cos_sq (n * x i)
    rw [← mul_assoc] at this
    simp only [oscDensity, ← he]
    linear_combination n⁻¹ * a * this
  have i3 : Integrable (fun x : E d => a / 2 * Real.cos (2 * n * x i)) γ.meas := i2.const_mul _
  have i4 : Integrable (fun x : E d => a / 2 + a / 2 * Real.cos (2 * n * x i)) γ.meas := (integrable_const _).add i3
  rw [h1, integral_const_mul, integral_const_mul, integral_add (i1.const_mul _) i4,
    integral_const_mul, integral_add (integrable_const _) i3, integral_const_mul, hc, hc2, integral_const,
    probReal_univ, one_smul]
  have h2 : Real.exp (-((2 * n) ^ 2 / 2)) = e ^ 4 := by rw [he, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h2]
  have h3 : e ^ 2 ≤ 2 / 5 := by
    have h4 : e ^ 2 = Real.exp (-n ^ 2) := by rw [he, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h4, Real.exp_neg]
    have h5 := Real.quadratic_le_exp_of_nonneg (sq_nonneg n)
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    nlinarith [one_le_pow₀ hn (n := 2)]
  have h6 : 1 / 3 ≤ (1 - e ^ 2) ^ 2 := by nlinarith [sq_nonneg e]
  have h7 : n⁻¹ * ((1 - a * e) * e + (a / 2 + a / 2 * e ^ 4)) - n⁻¹ * e = a / (2 * n) * (1 - e ^ 2) ^ 2 := by
    field_simp; ring
  rw [h7]
  calc a / (6 * n) = a / (2 * n) * (1 / 3) := by field_simp; ring
    _ ≤ _ := by gcongr

end law

end SGF
