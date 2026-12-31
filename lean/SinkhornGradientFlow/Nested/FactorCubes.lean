module
public import SinkhornGradientFlow.Inverse.FourierInverse
public import SinkhornGradientFlow.Nested.Factor

/-! # The self factors on unit cubes; manuscript l. 4494–4505 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {f g : E d → ℝ}

/-- the cube `n + [0,1)^d` -/
def unitCube (n : Fin d → ℤ) : Set (E d) := {x | ∀ i, (n i : ℝ) ≤ x i ∧ x i < n i + 1}

/-- `|n|` for a lattice point -/
def latticeNorm (n : Fin d → ℤ) : ℝ := √(∑ i, (n i : ℝ) ^ 2)

theorem measurableSet_unitCube (n : Fin d → ℤ) : MeasurableSet (unitCube n) := by
  have : unitCube n = ⋂ i, {x : E d | (n i : ℝ) ≤ x i ∧ x i < n i + 1} := by ext; simp [unitCube]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurableSet_le (f := fun _ : E d => (n i : ℝ)) (g := fun x => x i) measurable_const (by fun_prop)).inter
    (measurableSet_lt (f := fun x : E d => x i) (g := fun _ => (n i : ℝ) + 1) (by fun_prop) measurable_const)

theorem norm_sub_sq_le_of_mem_unitCube {n : Fin d → ℤ} {x y : E d} (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) : ‖x - y‖ ^ 2 ≤ d := by
  rw [EuclideanSpace.norm_sq_eq]
  calc _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h1 := hx i; have h2 := hy i
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith
    _ = d := by simp

theorem abs_norm_sub_latticeNorm_le {n : Fin d → ℤ} {x : E d} (hx : x ∈ unitCube n) : |‖x‖ - latticeNorm n| ≤ √d := by
  set z : E d := WithLp.toLp 2 fun i => (n i : ℝ) with hz
  have h1 : latticeNorm n = ‖z‖ := by rw [EuclideanSpace.norm_eq]; simp [latticeNorm, hz]
  have h2 : z ∈ unitCube n := fun i => by simp [hz]
  rw [h1]
  exact (abs_norm_sub_norm_le x z).trans (Real.le_sqrt_of_sq_le (norm_sub_sq_le_of_mem_unitCube hx h2))

/-- `π_{q,q} = K σ_q ⊗ σ_q` on sets -/
theorem IsDualPair.optimalPlan_eq_factor (hf : IsDualPair ε q q f f) : optimalPlan ε q q =
    ((selfFactor ε q f).prod (selfFactor ε q f)).withDensity fun z => gaussK ε z.1 z.2 := by
  have hfm := hf.measurable_left
  have hε := ε.2
  have hK : Measurable fun z : E d × E d => gaussK ε z.1 z.2 := by unfold gaussK; fun_prop
  rw [hf.optimalPlan_eq, selfFactor, prod_withDensity (by fun_prop) (by fun_prop), ← withDensity_mul _ (by fun_prop) hK]
  congr 1; funext z
  simp only [Pi.mul_apply, gaussK]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [@norm_sub_sq_real]; field_simp; ring

/-- l. 4494–4500 -/
theorem IsDualPair.selfFactor_cube_le (hf : IsDualPair ε q q f f) (n : Fin d → ℤ) :
    ENNReal.ofReal (Real.exp (-(d / (2 * ε.1)))) * selfFactor ε q f (unitCube n) ^ 2 ≤
        optimalPlan ε q q (unitCube n ×ˢ unitCube n) ∧
      selfFactor ε q f (unitCube n) ^ 2 ≤ ENNReal.ofReal (Real.exp (d / (2 * ε.1))) * q.meas (unitCube n) := by
  have hε := ε.2
  have hm := measurableSet_unitCube n
  have h1 : ENNReal.ofReal (Real.exp (-(d / (2 * ε.1)))) * selfFactor ε q f (unitCube n) ^ 2 ≤
        optimalPlan ε q q (unitCube n ×ˢ unitCube n) := by
    rw [hf.optimalPlan_eq_factor, withDensity_apply _ (hm.prod hm), sq, ← Measure.prod_prod, ← setLIntegral_const]
    refine setLIntegral_mono' (hm.prod hm) fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [neg_div, neg_le_neg_iff]
    have := norm_sub_sq_le_of_mem_unitCube hz.1 hz.2
    gcongr
  refine ⟨h1, ?_⟩
  have h2 : optimalPlan ε q q (unitCube n ×ˢ unitCube n) ≤ q.meas (unitCube n) := by
    rw [← (isCoupling_optimalPlan ε q q).fst_eq, Measure.fst_apply hm]
    exact measure_mono fun z hz => hz.1
  have h3 := mul_le_mul_right (h1.trans h2) (ENNReal.ofReal (Real.exp (d / (2 * ε.1))))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h3

/-- l. 4501–4505 -/
theorem IsDualPair.selfFactor_cube_le_exp {b B : ℝ} (hb : 0 < b) (hf : IsDualPair ε q q f f)
    (hq : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas ≤ ENNReal.ofReal B) (n : Fin d → ℤ) :
    selfFactor ε q f (unitCube n) ≤ ENNReal.ofReal
      (Real.exp (d / (4 * ε.1)) * √B * Real.exp (-(b * max 0 (latticeNorm n - √d) ^ 2 / 2))) := by
  have hε := ε.2
  have hB : 0 ≤ B := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_le.1 h).le, nonpos_iff_eq_zero, lintegral_eq_zero_iff (by fun_prop)] at hq
    have : ∀ᵐ x ∂q.meas, False := hq.mono fun x hx => by
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
      exact (Real.exp_pos _).not_ge hx
    obtain ⟨x, hx⟩ := this.exists
    exact hx
  set l := max 0 (latticeNorm n - √d) with hl
  have hl0 : 0 ≤ l := le_max_left _ _
  have h1 : ENNReal.ofReal (Real.exp (b * l ^ 2)) * q.meas (unitCube n) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hq
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (measurableSet_unitCube n) fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans (setLIntegral_le_lintegral _ _)
    have h2 := (abs_le.1 (abs_norm_sub_latticeNorm_le hx)).1
    have : l ≤ ‖x‖ := max_le (norm_nonneg _) (by linarith)
    gcongr
  have h2 : q.meas (unitCube n) ≤ ENNReal.ofReal (Real.exp (-(b * l ^ 2)) * B) := by
    have h3 := mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (-(b * l ^ 2))))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h3
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (((hf.selfFactor_cube_le n).2.trans (mul_le_mul_right h2 _)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, Real.sq_sqrt hB, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul]
  congr 1
  rw [show ((2 : ℕ) : ℝ) * (d / (4 * ε.1)) = d / (2 * ε.1) by push_cast; field_simp; ring, show ((2 : ℕ) : ℝ) * -(b * l ^ 2 / 2) = -(b * l ^ 2) by push_cast; ring]
  ring

theorem volume_unitCube (n : Fin d → ℤ) : volume (unitCube n) = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have e : unitCube n = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (univ.pi fun i => Ico (n i : ℝ) (n i + 1)) := by
    ext x; simp [unitCube]
  rw [e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

/-- l. 4494: the self factors have uniformly bounded mass -/
theorem exists_selfFactor_univ_le (d : ℕ) (ε : Coeff) {b : ℝ} (hb : 0 < b) (B : ℝ) : ∃ C : ℝ, ∀ (q : PTwo (E d)) (f : E d → ℝ),
    IsDualPair ε q q f f → ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂q.meas ≤ ENNReal.ofReal B →
    selfFactor ε q f univ ≤ ENNReal.ofReal C := by
  have hε := ε.2
  set A := Real.exp (d / (4 * ε.1)) * √B * Real.exp (4 * b * d) with hA
  have hi : Integrable (fun x : E d => A * Real.exp (-(b / 8 * ‖x‖ ^ 2))) volume := by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d) (b := ((b / 8 : ℝ) : ℂ)) (by simpa using by positivity) 0 0).norm
    refine Integrable.const_mul (this.congr (ae_of_all _ fun x => ?_)) A
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1; norm_cast; simp
  refine ⟨∫ x : E d, A * Real.exp (-(b / 8 * ‖x‖ ^ 2)), fun q f hf hq => ?_⟩
  have hU : (univ : Set (E d)) = ⋃ n : Fin d → ℤ, unitCube n := by
    refine (eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊x i⌋, fun i => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩).symm
  have hdis : Pairwise (Function.onFun Disjoint (unitCube (d := d))) := fun n m hnm => by
    refine Set.disjoint_left.2 fun x h1 h2 => hnm (funext fun i => ?_)
    have a1 := h1 i; have a2 := h2 i
    rw [← Int.floor_eq_iff.2 a1, Int.floor_eq_iff.2 a2]
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity), ← setLIntegral_univ, hU,
    lintegral_iUnion (fun n => measurableSet_unitCube n) hdis]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun n => ?_)
  refine (hf.selfFactor_cube_le_exp hb hq n).trans ?_
  have h1 : ENNReal.ofReal (Real.exp (d / (4 * ε.1)) * √B * Real.exp (-(b * max 0 (latticeNorm n - √d) ^ 2 / 2))) =
      ∫⁻ _ in unitCube n, ENNReal.ofReal (Real.exp (d / (4 * ε.1)) * √B * Real.exp (-(b * max 0 (latticeNorm n - √d) ^ 2 / 2))) ∂(volume : Measure (E d)) := by
    rw [setLIntegral_const, volume_unitCube, mul_one]
  rw [h1]
  refine setLIntegral_mono' (measurableSet_unitCube n) fun x hx => ENNReal.ofReal_le_ofReal ?_
  rw [hA, mul_assoc _ (Real.exp (4 * b * d)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 := (abs_le.1 (abs_norm_sub_latticeNorm_le hx)).2
  set l := max 0 (latticeNorm n - √d)
  have h3 : ‖x‖ ≤ l + 2 * √d := by linarith [le_max_right 0 (latticeNorm n - √d)]
  have h4 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have h5 : ‖x‖ ^ 2 ≤ 2 * l ^ 2 + 8 * d := by
    have := pow_le_pow_left₀ (norm_nonneg x) h3 2
    nlinarith [sq_nonneg (l - 2 * √d)]
  nlinarith [mul_le_mul_of_nonneg_left h5 hb.le, mul_nonneg hb.le (sq_nonneg l), mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) d)]

end SGF
