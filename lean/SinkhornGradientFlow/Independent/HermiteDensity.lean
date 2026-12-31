module
public import SinkhornGradientFlow.Independent.HermiteMoment
public import TauCeti.Probability.Determinantal.Correlation
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Dilation

/-! # The one-point density of the limit law

N246, `hermite_density` (manuscript l. 11489–11529). The law is the symmetric law with density proportional to
`Δ² ∏ e^{-w²/2}` restricted to the ordered chamber, so symmetric functions have the expectation of the determinantal
ensemble of the Hermite functions (`TauCeti.determinantalEnsemble`) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Real Polynomial Set
open scoped ENNReal NNReal Nat
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

theorem isOpen_strictMono_tuples : IsOpen {w : Fin l → ℝ | StrictMono w} := by
  have e : {w : Fin l → ℝ | StrictMono w} = ⋂ a : Fin l, ⋂ b : Fin l, {w | a < b → w a < w b} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, StrictMono]
  rw [e]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases h : a < b
  · simpa [h] using isOpen_lt (f := fun w : Fin l → ℝ => w a) (g := fun w => w b) (continuous_apply a)
      (continuous_apply b)
  · simp [h]

theorem ae_injective_tuples : ∀ᵐ w : Fin l → ℝ, Function.Injective w := by
  have h (a b : Fin l) : ∀ᵐ w : Fin l → ℝ, a ≠ b → w a ≠ w b := by
    by_cases ab : a = b
    · exact .of_forall fun _ n => (n ab).elim
    let L : (Fin l → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj a : (Fin l → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj b : (Fin l → ℝ) →ₗ[ℝ] ℝ)
    have ne : LinearMap.ker L ≠ ⊤ := by
      intro top
      have : (Pi.single a 1 : Fin l → ℝ) ∈ LinearMap.ker L := top ▸ Submodule.mem_top
      simp [L, Ne.symm ab] at this
    have z := Measure.addHaar_submodule (volume : Measure (Fin l → ℝ)) _ ne
    refine ae_iff.2 (measure_mono_null (fun w hw => ?_) z)
    simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hw
    simp [L, hw.2]
  have all : ∀ᵐ w : Fin l → ℝ, ∀ a b : Fin l, a ≠ b → w a ≠ w b :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => h a b
  exact all.mono fun w hw a b e => by_contra fun n => hw a b n e

/-- the integral of a symmetric function over all tuples is `l!` times the integral over the ordered ones -/
theorem lintegral_symmetric {F : (Fin l → ℝ) → ℝ≥0∞} (mF : Measurable F)
    (sym : ∀ (e : Equiv.Perm (Fin l)) w, F (w ∘ e) = F w) :
    ∫⁻ w, F w = (l ! : ℝ≥0∞) * ∫⁻ w in {w | StrictMono w}, F w := by
  have mS : MeasurableSet {w : Fin l → ℝ | StrictMono w} := isOpen_strictMono_tuples.measurableSet
  have mc (e : Equiv.Perm (Fin l)) : Measurable fun w : Fin l → ℝ => w ∘ e :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  have split : ∀ᵐ w : Fin l → ℝ, F w = ∑ e : Equiv.Perm (Fin l), {w | StrictMono w}.indicator F (w ∘ e) := by
    refine ae_injective_tuples.mono fun w hw => ?_
    have s : StrictMono (w ∘ Tuple.sort w) :=
      (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
    rw [Finset.sum_eq_single (Tuple.sort w)]
    · rw [indicator_of_mem (show w ∘ Tuple.sort w ∈ {w : Fin l → ℝ | StrictMono w} from s), sym]
    · intro e _ ne
      refine indicator_of_notMem (fun c => ne ?_) _
      have c' : StrictMono (w ∘ e) := c
      have u : w ∘ e = w ∘ Tuple.sort w := Tuple.unique_monotone c'.monotone s.monotone
      exact Equiv.ext fun i => hw (congrFun u i)
    · exact fun h => (h (Finset.mem_univ _)).elim
  have each (e : Equiv.Perm (Fin l)) : ∫⁻ w, {w | StrictMono w}.indicator F (w ∘ e) =
      ∫⁻ w in {w | StrictMono w}, F w := by
    have p := volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) e.symm
    have m : Measurable ({w : Fin l → ℝ | StrictMono w}.indicator F) := mF.indicator mS
    have h := p.lintegral_comp m
    have v (w : Fin l → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) e.symm w = w ∘ e := by
      funext i
      obtain ⟨j, rfl⟩ := e.symm.surjective i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp
    simp only [v] at h
    rw [h, lintegral_indicator mS]
  have m (e : Equiv.Perm (Fin l)) : Measurable fun w : Fin l → ℝ => {w | StrictMono w}.indicator F (w ∘ e) :=
    (mF.indicator mS).comp (mc e)
  rw [lintegral_congr_ae split, lintegral_finsetSum _ fun e _ => m e]
  simp only [each]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- the Hermite functions that are orthonormal for Lebesgue measure with weight `e^{-x²/2}` -/
def hermiteF (l : ℕ) (j : Fin l) (x : ℝ) : ℝ := dilatedHermiteFunction (√2)⁻¹ j x

theorem hermiteF_eq (j : Fin l) (x : ℝ) : hermiteF l j x =
    √(√2)⁻¹ / √((j : ℕ)! * √π) * aeval x (hermite j) * exp (-(x ^ 2 / 4)) := by
  have s2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have a : (√2)⁻¹ * x * √2 = x := by field_simp
  have b : ((√2)⁻¹ * x) ^ 2 / 2 = x ^ 2 / 4 := by
    rw [mul_pow, inv_pow, sq_sqrt zero_le_two]
    ring
  rw [hermiteF, dilatedHermiteFunction_def, hermiteFunction_def, a, b]
  ring

theorem hermiteF_sq (j : Fin l) (x : ℝ) :
    hermiteF l j x ^ 2 = gaussianPDFReal 0 1 x * ((aeval x (hermite j) : ℝ) ^ 2 / (j : ℕ)!) := by
  have s2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have f : (0 : ℝ) < (j : ℕ)! := by exact_mod_cast Nat.factorial_pos j
  have pp : (0 : ℝ) < √π := sqrt_pos.2 pi_pos
  have e : exp (-(x ^ 2 / 4)) ^ 2 = exp (-x ^ 2 / 2) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have c : (√(√2)⁻¹ / √((j : ℕ)! * √π)) ^ 2 = (√(2 * π))⁻¹ / (j : ℕ)! := by
    rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sqrt_mul zero_le_two]
    field_simp
  rw [hermiteF_eq, mul_pow, mul_pow, c, e]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  ring

theorem memLp_hermiteF (j : Fin l) : MemLp (hermiteF l j) 2 volume :=
  memLp_two_dilatedHermiteFunction _ _

theorem orthonormal_hermiteF (i j : Fin l) :
    ∫ x, hermiteF l i x * star (hermiteF l j x) = if i = j then 1 else 0 := by
  have h := integral_dilatedHermiteFunction_mul_dilatedHermiteFunction
    (inv_pos.2 (sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))) i j
  simp only [star_trivial, hermiteF, h, Fin.val_inj]

/-- the symmetric weight `Δ² ∏ e^{-w²/2}` -/
def hermiteWeight (w : Fin l → ℝ) : ℝ := vander w ^ 2 * ∏ i, exp (-(w i) ^ 2 / 2)

theorem continuous_hermiteWeight : Continuous (hermiteWeight (l := l)) := by
  unfold hermiteWeight vander
  fun_prop

theorem det_hermiteF (x : Fin l → ℝ) : (Matrix.of fun i j => hermiteF l i (x j)).det =
    (∏ i : Fin l, √(√2)⁻¹ / √((i : ℕ)! * √π)) * (∏ j, exp (-(x j ^ 2 / 4))) * vander x := by
  set P : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun i j => aeval (x j) (hermite i) with hP
  have hM : (Matrix.of fun i j => hermiteF l i (x j)) =
      Matrix.diagonal (fun i : Fin l => √(√2)⁻¹ / √((i : ℕ)! * √π)) * P *
        Matrix.diagonal (fun j => exp (-(x j ^ 2 / 4))) := by
    ext i j
    simp [hP, hermiteF_eq, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have dP : P.det = vander x := by
    have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
      (fun j : Fin l => (hermite j).map (algebraMap ℤ ℝ))
      (fun j => by rw [(hermite_monic j).natDegree_map, natDegree_hermite])
      (fun j => (hermite_monic j).map _)
    simp only [eval_map_algebraMap] at h
    rw [← Matrix.det_transpose]
    exact (h.symm.trans (Matrix.det_vandermonde x))
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, dP]
  ring

/-- the constant of the determinantal density -/
def hermiteConst (l : ℕ) : ℝ := (∏ i : Fin l, √(√2)⁻¹ / √((i : ℕ)! * √π)) ^ 2 / l !

theorem hermiteConst_pos (l : ℕ) : 0 < hermiteConst l := by
  have s2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have pp : (0 : ℝ) < √π := sqrt_pos.2 pi_pos
  refine div_pos (pow_pos (Finset.prod_pos fun i _ => ?_) 2) (by exact_mod_cast Nat.factorial_pos l)
  have f : (0 : ℝ) < (i : ℕ)! := by exact_mod_cast Nat.factorial_pos i
  exact div_pos (sqrt_pos.2 (inv_pos.2 s2)) (sqrt_pos.2 (mul_pos f pp))

theorem density_hermiteF (x : Fin l → ℝ) :
    determinantalDensity (hermiteF l) x = hermiteConst l * hermiteWeight x := by
  have e : (∏ j, exp (-(x j ^ 2 / 4))) ^ 2 = ∏ i, exp (-(x i) ^ 2 / 2) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [determinantalDensity_def, det_hermiteF, norm_eq_abs, sq_abs, Fintype.card_fin, hermiteConst,
    hermiteWeight, ← e]
  ring

/-- integrals against the determinantal ensemble are integrals against the weight -/
theorem lintegral_ensemble {F : (Fin l → ℝ) → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ w, F w ∂determinantalEnsemble volume (hermiteF l) =
      ENNReal.ofReal (hermiteConst l) * ∫⁻ w, ENNReal.ofReal (hermiteWeight w) * F w := by
  have mw : Measurable fun w : Fin l → ℝ => ENNReal.ofReal (hermiteWeight w) :=
    continuous_hermiteWeight.measurable.ennreal_ofReal
  have d : (fun w => ENNReal.ofReal (determinantalDensity (hermiteF l) w)) =
      fun w => ENNReal.ofReal (hermiteConst l) * ENNReal.ofReal (hermiteWeight w) := by
    funext w
    rw [density_hermiteF, ENNReal.ofReal_mul (hermiteConst_pos l).le]
  have m1 : Measurable fun w => ENNReal.ofReal (hermiteConst l) * ENNReal.ofReal (hermiteWeight (l := l) w) :=
    mw.const_mul _
  have m2 : Measurable fun w => ENNReal.ofReal (hermiteWeight w) * F w := mw.mul mF
  rw [determinantalEnsemble_def, d, lintegral_withDensity_eq_lintegral_mul _ m1 mF, ← volume_pi,
    ← lintegral_const_mul _ m2]
  exact lintegral_congr fun w => by rw [Pi.mul_apply, mul_assoc]

theorem weight_symm (e : Equiv.Perm (Fin l)) (w : Fin l → ℝ) : hermiteWeight (w ∘ e) = hermiteWeight w := by
  have h := determinantalDensity_comp_perm (hermiteF l) e w
  rw [density_hermiteF, density_hermiteF] at h
  exact mul_left_cancel₀ (hermiteConst_pos l).ne' h

/-- the total weight of the ordered chamber -/
theorem lintegral_weight_ordered (l : ℕ) :
    ENNReal.ofReal (hermiteConst l) * (l ! : ℝ≥0∞) *
      ∫⁻ w in {w : Fin l → ℝ | StrictMono w}, ENNReal.ofReal (hermiteWeight w) = 1 := by
  have P := isProbabilityMeasure_determinantalEnsemble (memLp_hermiteF (l := l)) orthonormal_hermiteF
  have h := lintegral_ensemble (l := l) (F := 1) measurable_const
  simp only [Pi.one_apply, lintegral_one, measure_univ, mul_one] at h
  have mw : Measurable fun w : Fin l → ℝ => ENNReal.ofReal (hermiteWeight w) :=
    continuous_hermiteWeight.measurable.ennreal_ofReal
  rw [lintegral_symmetric mw fun e w => by rw [weight_symm], ← mul_assoc] at h
  exact h.symm

theorem limitLaw_eq (l : ℕ) : limitLaw l =
    ProbabilityTheory.cond (volume.withDensity fun w : Fin l → ℝ => ENNReal.ofReal (hermiteWeight w))
      {w | StrictMono w} := rfl

theorem isProbabilityMeasure_limitLaw (l : ℕ) : IsProbabilityMeasure (limitLaw l) := by
  have h := lintegral_weight_ordered l
  have mS : MeasurableSet {w : Fin l → ℝ | StrictMono w} := isOpen_strictMono_tuples.measurableSet
  rw [limitLaw_eq]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [withDensity_apply _ mS]
    intro z
    rw [z, mul_zero] at h
    exact zero_ne_one h
  · rw [withDensity_apply _ mS]
    intro top
    rw [top, ENNReal.mul_top] at h
    · exact ENNReal.top_ne_one h
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (hermiteConst_pos l)).ne'
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l))

/-- a symmetric function has the same integral against the limit law and against the ensemble -/
theorem lintegral_limitLaw {F : (Fin l → ℝ) → ℝ≥0∞} (mF : Measurable F)
    (sym : ∀ (e : Equiv.Perm (Fin l)) w, F (w ∘ e) = F w) :
    ∫⁻ w, F w ∂limitLaw l = ∫⁻ w, F w ∂determinantalEnsemble volume (hermiteF l) := by
  have h := lintegral_weight_ordered l
  have mS : MeasurableSet {w : Fin l → ℝ | StrictMono w} := isOpen_strictMono_tuples.measurableSet
  have mw : Measurable fun w : Fin l → ℝ => ENNReal.ofReal (hermiteWeight w) :=
    continuous_hermiteWeight.measurable.ennreal_ofReal
  have m2 : Measurable fun w => ENNReal.ofReal (hermiteWeight w) * F w := mw.mul mF
  set Z := ∫⁻ w in {w : Fin l → ℝ | StrictMono w}, ENNReal.ofReal (hermiteWeight w) with hZ
  have inv : Z⁻¹ = ENNReal.ofReal (hermiteConst l) * (l ! : ℝ≥0∞) :=
    (ENNReal.eq_inv_of_mul_eq_one_left h).symm
  rw [lintegral_ensemble mF, lintegral_symmetric m2 fun e w => by rw [weight_symm, sym], ← mul_assoc, ← inv,
    limitLaw_eq, ProbabilityTheory.cond, lintegral_smul_measure, withDensity_apply _ mS, smul_eq_mul,
    restrict_withDensity mS, lintegral_withDensity_eq_lintegral_mul _ mw mF]
  rfl

/-- **N246, l. 11489-11516**: the one-point density of the limit law -/
theorem lintegral_sum_limitLaw (l : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, ∑ i, f (w i) ∂limitLaw l = ∑ j ∈ Finset.range l,
      ∫⁻ w, f w * ENNReal.ofReal ((aeval w (hermite j) : ℝ) ^ 2 / j !) ∂gaussianReal 0 1 := by
  have m : Measurable fun w : Fin l → ℝ => ∑ i, f (w i) :=
    Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [lintegral_limitLaw m fun e w => Equiv.sum_comp e fun i => f (w i)]
  have mf1 : Measurable fun y : Fin 1 → ℝ => f (y 0) := hf.comp (measurable_pi_apply 0)
  have h := lintegral_sum_embedding_comp_determinantalEnsemble (memLp_hermiteF (l := l)) orthonormal_hermiteF
    (k := 1) (f := fun y => f (y 0)) mf1
  have s (w : Fin l → ℝ) : ∑ a : Fin 1 ↪ Fin l, f ((w ∘ a) 0) = ∑ i, f (w i) :=
    Equiv.sum_comp ((Equiv.embeddingUnique : (Fin 1 ↪ Fin l) ≃ Fin l)) fun i => f (w i)
  simp only [s] at h
  rw [h]
  set G : ℝ → ℝ≥0∞ := fun x => f x * ENNReal.ofReal (∑ j : Fin l, hermiteF l j x ^ 2) with hG
  have mG : Measurable G := by
    refine hf.mul (Measurable.ennreal_ofReal (Finset.measurable_sum _ fun j _ => ?_))
    have c : Continuous (hermiteF l j) := continuous_dilatedHermiteFunction _ _
    exact c.measurable.pow_const 2
  have pt (y : Fin 1 → ℝ) : f (y 0) * ENNReal.ofReal (RCLike.re
      ((Matrix.of (finiteRankKernel (hermiteF l))).submatrix y y).det) = G (y 0) := by
    rw [Matrix.det_unique]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, finiteRankKernel_def, star_trivial, RCLike.re_to_real,
      Fin.default_eq_zero, hG, sq]
  simp only [pt]
  have p := measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
  have q : ∫⁻ y : Fin 1 → ℝ, G (y 0) ∂Measure.pi (fun _ => volume) = ∫⁻ x, G x := p.lintegral_comp mG
  rw [q]
  have each (x : ℝ) : G x = ∑ j ∈ Finset.range l,
      gaussianPDF 0 1 x * (f x * ENNReal.ofReal ((aeval x (hermite j) : ℝ) ^ 2 / j !)) := by
    rw [hG]
    dsimp only
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => gaussianPDF 0 1 x * (f x *
        ENNReal.ofReal ((aeval x (hermite j) : ℝ) ^ 2 / j !)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hermiteF_sq, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDF, mul_left_comm]
  have mt (j : ℕ) : Measurable fun x => f x * ENNReal.ofReal ((aeval x (hermite j) : ℝ) ^ 2 / j !) := by
    have c : Continuous fun x : ℝ => (aeval x (hermite j) : ℝ) ^ 2 / j ! :=
      ((hermite j).continuous_aeval.pow 2).div_const _
    exact hf.mul c.measurable.ennreal_ofReal
  have mt2 (j : ℕ) : Measurable fun x => gaussianPDF 0 1 x *
      (f x * ENNReal.ofReal ((aeval x (hermite j) : ℝ) ^ 2 / j !)) := (measurable_gaussianPDF _ _).mul (mt j)
  simp only [each]
  rw [lintegral_finsetSum _ fun j _ => mt2 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (mt j)]
  rfl

/-- **l. 11489-11529**: the one-point density of the limit law in Hermite functions and the exponential moment -/
theorem hermite_density (l : ℕ) :
    (∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ w, ∑ i, f (w i) ∂limitLaw l = ∑ j ∈ Finset.range l,
      ∫⁻ w, f w * ENNReal.ofReal ((Polynomial.aeval w (Polynomial.hermite j) : ℝ) ^ 2 / Nat.factorial j) ∂gaussianReal 0 1) ∧
    ∀ j : ℕ, Integrable (fun w => Real.exp (w ^ 2 / 4) * (Polynomial.aeval w (Polynomial.hermite j) : ℝ) ^ 2) (gaussianReal 0 1) ∧
      ∫ w, Real.exp (w ^ 2 / 4) * (Polynomial.aeval w (Polynomial.hermite j) : ℝ) ^ 2 ∂gaussianReal 0 1 ≤
        √2 * 4 ^ j * Nat.factorial j :=
  ⟨fun _ hf => lintegral_sum_limitLaw l hf, integrable_exp_sq_hermite⟩

end SGF.BridgeText
