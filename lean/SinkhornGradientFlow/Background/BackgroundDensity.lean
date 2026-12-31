module
public import SinkhornGradientFlow.Background.ArrayLaws
public import SinkhornGradientFlow.Background.SpecExists
import SinkhornGradientFlow.Flow.GaussianEntropy

/-! # The background density in the coordinate `w`

Support for Proposition 5.5 (manuscript, (eq:background), line 6190). With `T = (εA)^{1/2}` and `ε λ_i = (1 - α_i²)/α_i` the
background law is the image under `T` of a multiple of `e^{-|w|²/2 + |Aw|²/2} u(w) (Hu)(Aw)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- the change of coordinates by an invertible linear map -/
theorem exists_volume_eq_map {T T' : V →L[ℝ] V} (h : ∀ x, T (T' x) = x) : ∃ K : ℝ, 0 < K ∧
    ∀ g : V → ℝ, Measurable g → (volume : Measure V).withDensity (fun x => ENNReal.ofReal (g x)) =
      (volume.withDensity fun w => ENNReal.ofReal (K * g (T w))).map T := by
  have hd : LinearMap.det (T : V →ₗ[ℝ] V) ≠ 0 := by
    have h1 : (T : V →ₗ[ℝ] V) ∘ₗ (T' : V →ₗ[ℝ] V) = LinearMap.id := LinearMap.ext h
    have h2 := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, LinearMap.det_id] at h2
    exact left_ne_zero_of_mul_eq_one h2
  set δ := LinearMap.det (T : V →ₗ[ℝ] V)
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hd
  have hδ : 0 < |δ| := abs_pos.2 hd
  refine ⟨|δ|, hδ, fun g hg => ?_⟩
  have h2 : (volume : Measure V) = ENNReal.ofReal |δ| • (volume : Measure V).map T := by
    have h3 : (volume : Measure V).map T = ENNReal.ofReal |δ⁻¹| • volume := h1
    rw [h3, smul_smul, ← ENNReal.ofReal_mul hδ.le, abs_inv, mul_inv_cancel₀ hδ.ne', ENNReal.ofReal_one, one_smul]
  conv_lhs => rw [h2]
  rw [withDensity_smul_measure, withDensity_map_eq T.continuous.measurable (by fun_prop), ← Measure.map_smul]
  congr 1
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  funext w
  · rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hδ.le]
  · exact T.continuous.aemeasurable

/-- the background density in the coordinate `w`, without the constant -/
def backDens (A : V →L[ℝ] V) (u : V → ℝ) (w : V) : ℝ := gauss w * Real.exp (‖A w‖ ^ 2 / 2) * (u w * heat 1 u (A w))
end general

variable {d : ℕ} {ε : Coeff} {lam α : Fin d → ℝ}

/-- the map `(εA)^{1/2}` and its inverse -/
def rootMap (ε : Coeff) (α : Fin d → ℝ) : E d →L[ℝ] E d := diagMap fun i => √(ε.1 * α i)
def rootInv (ε : Coeff) (α : Fin d → ℝ) : E d →L[ℝ] E d := diagMap fun i => (√(ε.1 * α i))⁻¹

section root
variable (hα : ∀ i, 0 < α i ∧ α i < 1)
include hα

theorem root_pos (i : Fin d) : 0 < √(ε.1 * α i) := Real.sqrt_pos.2 (mul_pos ε.2 (hα i).1)

theorem rootMap_rootInv (x : E d) : rootMap ε α (rootInv ε α x) = x := by
  rw [rootMap, rootInv, diagMap_comp]; exact diagMap_one _ (fun i => mul_inv_cancel₀ (root_pos hα i).ne') x

theorem rootInv_rootMap (x : E d) : rootInv ε α (rootMap ε α x) = x := by
  rw [rootMap, rootInv, diagMap_comp]; exact diagMap_one _ (fun i => inv_mul_cancel₀ (root_pos hα i).ne') x

theorem inner_rootMap (z w : E d) : ⟪rootMap ε α z, rootMap ε α w⟫ = ε.1 * ⟪diagMap α z, w⟫ := by
  rw [rootMap, ← diagMap_symm, diagMap_comp]
  simp only [PiLp.inner_apply, diagMap_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.mul_self_sqrt (mul_pos ε.2 (hα i).1).le]; ring

theorem quadratic_rootMap (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) (w : E d) :
    ⟪rootMap ε α w, (Matrix.diagonal lam).toEuclideanLin (rootMap ε α w)⟫ = ‖w‖ ^ 2 - ‖diagMap α w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := Real.mul_self_sqrt (mul_pos ε.2 (hα i).1).le
  have h2 := hlam i
  have h3 := (hα i).1.ne'
  rw [eq_div_iff h3] at h2
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, rootMap, diagMap_apply, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  linear_combination (lam i * w i ^ 2) * h1 + w i ^ 2 * h2

/-- the background law as an image -/
theorem exists_background_eq (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu0 : ∀ w, 0 < u w)
    (hu : Continuous u) (hH0 : ∀ w, 0 < heat 1 u w) (hH : Continuous (heat 1 u)) {b : PTwo (E d)}
    (hb : IsBackground ε lam α u b) : ∃ K > 0, b.meas =
      (volume.withDensity fun w => ENNReal.ofReal (K * backDens (diagMap α) u w)).map (rootMap ε α) := by
  have hl : ∀ i, 0 < lam i := fun i => by
    have h1 : 0 < ε.1 * lam i := by
      rw [hlam]; exact div_pos (by nlinarith [(hα i).1, (hα i).2]) (hα i).1
    exact pos_of_mul_pos_right h1 ε.2.le
  have hS : (Matrix.diagonal lam)⁻¹.PosDef := (Matrix.PosDef.diagonal hl).inv
  have hSS : ((Matrix.diagonal lam)⁻¹)⁻¹ = Matrix.diagonal lam :=
    Matrix.nonsing_inv_nonsing_inv _ (by
      rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun i _ => hl i).ne'.isUnit)
  have hc : ∀ y : E d, (WithLp.toLp 2 fun i => y i / √(ε.1 * α i)) = rootInv ε α y := fun y => by
    ext i; simp [rootInv, div_eq_inv_mul]
  set f : E d → ℝ := fun y => Real.log (u (rootInv ε α y) * heat 1 u (diagMap α (rootInv ε α y))) with hf
  have hb' : b.meas = (multivariateGaussian 0 (Matrix.diagonal lam)⁻¹).tilted f := by
    rw [hb]
    congr 1
    funext y
    change Real.log (u (WithLp.toLp 2 fun i => y i / √(ε.1 * α i)) * heat 1 u (WithLp.toLp 2 fun i => α i *
      (WithLp.toLp 2 fun i => y i / √(ε.1 * α i) : E d) i)) = _
    rw [hc]; rfl
  have hfe : ∀ y, Real.exp (f y) = u (rootInv ε α y) * heat 1 u (diagMap α (rootInv ε α y)) := fun y =>
    Real.exp_log (mul_pos (hu0 _) (hH0 _))
  set c := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (Matrix.diagonal lam)⁻¹.det ^ (-(1 : ℝ) / 2) with hcdef
  have hc0 : 0 < c := by have := hS.det_pos; positivity
  set Z := ∫ y, Real.exp (f y) ∂(multivariateGaussian 0 (Matrix.diagonal lam)⁻¹) with hZ
  have hZ0 : 0 < Z := by
    refine (integral_nonneg fun y => (Real.exp_pos _).le).lt_of_ne fun h0 => ?_
    have h1 : b.meas = 0 := by
      rw [hb', Measure.tilted, ← h0]; simp
    exact IsProbabilityMeasure.ne_zero b.meas h1
  obtain ⟨K₁, hK₁, hK⟩ := exists_volume_eq_map (T := rootMap ε α) (T' := rootInv ε α) (rootMap_rootInv hα)
  refine ⟨K₁ * (c / Z), by positivity, ?_⟩
  set Q : E d → ℝ := fun y => Real.exp (-⟪y, (Matrix.diagonal lam).toEuclideanLin y⟫ / 2)
  have hQm : Continuous Q := by
    have : Continuous (Matrix.diagonal lam).toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have h1 : b.meas = volume.withDensity fun y => ENNReal.ofReal (c * Q y * (Real.exp (f y) / Z)) := by
    have hfm : Measurable fun y => Real.exp (f y) := by simp_rw [hfe]; fun_prop
    rw [hb', Measure.tilted, ← hZ, TauCeti.Probability.multivariateGaussian_eq_withDensity hS,
      ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def, TauCeti.Probability.multivariateGaussianPDFReal_def,
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [sub_zero, hSS]
    rfl
  rw [h1, hK _ (by simp_rw [hfe]; fun_prop)]
  congr 2
  funext w
  congr 1
  rw [hfe, rootInv_rootMap hα, backDens]
  have h2 : Q (rootMap ε α w) = gauss w * Real.exp (‖diagMap α w‖ ^ 2 / 2) := by
    simp only [Q]
    rw [quadratic_rootMap hα hlam, gauss, ← Real.exp_add]; congr 1; ring
  rw [h2]; ring
end root
end SGF
