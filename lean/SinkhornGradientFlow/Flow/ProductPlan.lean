module
public import SinkhornGradientFlow.Flow.Laws
public import SinkhornGradientFlow.Plans.DensityCoupling
public import SinkhornGradientFlow.Plans.ConditionalMeanSpec
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.MeasureTheory.Measure.Tilted
public import TauCeti.MeasureTheory.Integral.Pi

/-! # Product laws and the velocity field

Manuscript lines 4834–4850: for `q = ⊗ r_i` and `p = ⊗ s_i` the sums of the potentials are potentials, and the
velocity field acts on each coordinate separately. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ}

section labels
variable {Ω : Fin d → Type} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]

/-- the scalar label `i` placed on the `i`-th axis of the product space -/
def axisLp (i : Fin d) : Lp ℝ 2 (P i) →L[ℝ] Lp (E d) 2 (Measure.pi P) :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ) : E d)).compLpL 2 (Measure.pi P)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (Function.eval i) (measurePreserving_eval P i)).toContinuousLinearMap

theorem coeFn_axisLp (i : Fin d) (X : Lp ℝ 2 (P i)) :
    axisLp P i X =ᵐ[Measure.pi P] fun w => X (w i) • (EuclideanSpace.single i (1 : ℝ) : E d) := by
  have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ) : E d)).coeFn_compLpL
    (Lp.compMeasurePreserving (Function.eval i) (measurePreserving_eval P i) X)
  filter_upwards [h1, Lp.coeFn_compMeasurePreserving X (measurePreserving_eval P i)] with w h1 h2
  exact h1.trans (by rw [h2]; simp)

/-- independent scalar labels, as one label in the product -/
def piLp (X : ∀ i, Lp ℝ 2 (P i)) : Lp (E d) 2 (Measure.pi P) := ∑ i, axisLp P i (X i)

theorem coeFn_piLp (X : ∀ i, Lp ℝ 2 (P i)) :
    piLp P X =ᵐ[Measure.pi P] fun w => (WithLp.toLp 2 fun i => X i (w i) : E d) := by
  have h1 : ∀ᵐ w ∂Measure.pi P, ∀ i, axisLp P i (X i) w = X i (w i) • (EuclideanSpace.single i (1 : ℝ) : E d) :=
    ae_all_iff.2 fun i => coeFn_axisLp P i (X i)
  filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ fun i => axisLp P i (X i)] with w h1 h2
  rw [piLp, h2, Finset.sum_apply]
  ext j
  simp [h1, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

end labels

/-- the product of laws on the line -/
def piLaw (r : Fin d → PTwo ℝ) : PTwo (E d) := lawOf (piLp (fun i => (r i).meas) fun i => idLp (r i))

theorem measurable_toLp_pi : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) := (PiLp.continuous_toLp 2 _).measurable

theorem lawOf_piLp {Ω : Fin d → Type} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] (X : ∀ i, Lp ℝ 2 (P i)) :
    (lawOf (piLp P X)).meas = (Measure.pi fun i => (lawOf (X i)).meas).map (WithLp.toLp 2) := by
  have hm (i : Fin d) : Measurable (X i) := (Lp.stronglyMeasurable (X i)).measurable
  have hP (i : Fin d) : IsProbabilityMeasure ((P i).map (X i)) := by rw [← lawOf_meas]; infer_instance
  simp only [lawOf_meas]
  have h : Measurable fun (w : ∀ i, Ω i) (i : Fin d) => X i (w i) :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  rw [Measure.map_congr (coeFn_piLp P X), ← Measure.pi_map_pi fun i => (hm i).aemeasurable,
    Measure.map_map measurable_toLp_pi h]
  rfl

theorem piLaw_meas (r : Fin d → PTwo ℝ) :
    (piLaw r).meas = (Measure.pi fun i => (r i).meas).map (WithLp.toLp 2) := by
  rw [piLaw, lawOf_piLp]; simp only [lawOf_idLp]

theorem lawOf_piLp_eq {Ω : Fin d → Type} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] (X : ∀ i, Lp ℝ 2 (P i)) : lawOf (piLp P X) = piLaw fun i => lawOf (X i) :=
  PTwo.ext_meas (by rw [lawOf_piLp, piLaw_meas])

theorem measurePreserving_toLp (r : Fin d → PTwo ℝ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → E d) (Measure.pi fun i => (r i).meas) (piLaw r).meas :=
  ⟨measurable_toLp_pi, (piLaw_meas r).symm⟩

/-- properties of the factors hold in each coordinate -/
theorem ae_piLaw_forall {r : Fin d → PTwo ℝ} {p : Fin d → ℝ → Prop} (h : ∀ i, ∀ᵐ x ∂(r i).meas, p i x) :
    ∀ᵐ x ∂(piLaw r).meas, ∀ i, p i (x i) := by
  have h1 : ∀ᵐ x ∂Measure.pi fun i => (r i).meas, ∀ i, p i (x i) :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun i => (r i).meas) i).quasiMeasurePreserving.ae (h i)
  have e : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → E d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [piLaw_meas, e.ae_map_iff]
  exact h1

variable {ε : Coeff} {r s : Fin d → PTwo ℝ} {f g : Fin d → ℝ → ℝ}

theorem exp_sum_split (ε : Coeff) (f g : Fin d → ℝ → ℝ) (x : E d) (y : Fin d → ℝ) :
    Real.exp ((⟪x, WithLp.toLp 2 y⟫ - ∑ i, f i (x i) - ∑ i, g i (y i)) / ε.1) =
      ∏ i, Real.exp ((⟪x i, y i⟫ - f i (x i) - g i (y i)) / ε.1) := by
  rw [← Real.exp_sum, PiLp.inner_apply, ← Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

/-- the lower integral of a product density over a product law -/
theorem lintegral_piLaw_exp (hf : ∀ i, Measurable (g i)) (x : E d) :
    ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - ∑ i, f i (x i) - ∑ i, g i (y i)) / ε.1)) ∂(piLaw s).meas =
      ∏ i, ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x i, y⟫ - f i (x i) - g i y) / ε.1)) ∂(s i).meas := by
  rw [← (measurePreserving_toLp s).lintegral_comp (by fun_prop)]
  have h (y : Fin d → ℝ) : ENNReal.ofReal (Real.exp ((⟪x, WithLp.toLp 2 y⟫ - ∑ i, f i (x i) -
      ∑ i, g i ((WithLp.toLp 2 y : E d) i)) / ε.1)) =
        ∏ i, ENNReal.ofReal (Real.exp ((⟪x i, y i⟫ - f i (x i) - g i (y i)) / ε.1)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← exp_sum_split]
  simp only [h]
  exact lintegral_fintype_prod_eq_prod (fun i => (s i).meas)
    (f := fun i y => ENNReal.ofReal (Real.exp ((⟪x i, y⟫ - f i (x i) - g i y) / ε.1))) fun i => by fun_prop

/-- **sums of potentials of the factors are potentials of the products** -/
theorem IsDualPair.piLaw (h : ∀ i, IsDualPair ε (r i) (s i) (f i) (g i)) :
    IsDualPair ε (piLaw r) (piLaw s) (fun x => ∑ i, f i (x i)) fun y => ∑ i, g i (y i) := by
  have hf (i : Fin d) := (h i).measurable_left
  have hg (i : Fin d) := (h i).measurable_right
  refine ⟨by fun_prop, by fun_prop, ?_⟩
  refine isCoupling_withDensity_of_lintegral_eq (κ := 1) (by simp) (by fun_prop) ?_ ?_
  · have h1 := ae_piLaw_forall (r := r) fun i => ae_lintegral_row_eq_one (h i).measurable_density.ennreal_ofReal (h i).isCoupling
    filter_upwards [h1] with x hx
    rw [lintegral_piLaw_exp hg x]
    exact Finset.prod_eq_one fun i _ => hx i
  · have h1 := ae_piLaw_forall (r := s) fun i => ae_lintegral_col_eq_one (h i).measurable_density.ennreal_ofReal (h i).isCoupling
    filter_upwards [h1] with y hy
    have e (x : E d) : (⟪x, y⟫ - ∑ i, f i (x i) - ∑ i, g i (y i)) = ⟪y, x⟫ - ∑ i, g i (y i) - ∑ i, f i (x i) := by
      rw [real_inner_comm]; ring
    simp only [e]
    rw [lintegral_piLaw_exp hf y]
    refine Finset.prod_eq_one fun i _ => ?_
    refine Eq.trans (lintegral_congr fun x => ?_) (hy i)
    simp only [real_inner_comm x (y i)]
    congr 3; ring

/-- the conditional laws of a product plan are products -/
theorem rowLaw_piLaw (hg : ∀ i, Measurable (g i)) (x : E d) :
    rowLaw ε (piLaw s) (fun y => ∑ i, g i (y i)) x =
      (Measure.pi fun i => rowLaw ε (s i) (g i) (x i)).map (WithLp.toLp 2) := by
  have h : Measurable fun y : E d => (⟪x, y⟫ - ∑ i, g i (y i)) / ε.1 := by fun_prop
  rw [rowLaw, piLaw_meas, ← Measure.map_tilted _ measurable_toLp_pi h]
  congr 1
  simp only [rowLaw]
  rw [pi_tilted_eq_withDensity, Measure.tilted]
  congr 1; funext y
  have e (y : Fin d → ℝ) : Real.exp (((fun y : E d => (⟪x, y⟫ - ∑ i, g i (y i)) / ε.1) ∘ WithLp.toLp 2) y) =
      ∏ i, Real.exp ((⟪x i, y i⟫ - g i (y i)) / ε.1) := by
    have := exp_sum_split ε (fun _ _ => 0) g x y
    simpa using this
  simp only [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i y => Real.exp ((⟪x i, y⟫ - g i y) / ε.1)), ← Finset.prod_div_distrib,
    ENNReal.ofReal_prod_of_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)]

/-- **the conditional means act on each coordinate** -/
theorem ae_condMean_piLaw (ε : Coeff) (r s : Fin d → PTwo ℝ) :
    ∀ᵐ x ∂(piLaw r).meas, ∀ i, condMean ε (piLaw r) (piLaw s) x i = condMean ε (r i) (s i) (x i) := by
  choose f g h using fun i => exists_isDualPair ε (r i) (s i)
  have h1 := ae_piLaw_forall (r := r) fun i => (h i).ae_isProbabilityMeasure_rowLaw.and (h i).ae_rowFinite
  filter_upwards [h1] with x hx i
  have hP (j : Fin d) := (hx j).1
  have hid (j : Fin d) : Integrable (fun y : ℝ => y) (rowLaw ε (s j) (g j) (x j)) := by
    rw [rowLaw, integrable_tilted_iff (hx j).2.1]
    refine (hx j).2.2.mono' (by have := (h j).measurable_right; fun_prop) (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  rw [(IsDualPair.piLaw h).condMean_eq, (h i).condMean_eq, rowLaw_piLaw fun i => (h i).measurable_right,
    integral_map measurable_toLp_pi.aemeasurable (by fun_prop)]
  have hi : Integrable (fun y : Fin d → ℝ => (WithLp.toLp 2 y : E d)) (Measure.pi fun i => rowLaw ε (s i) (g i) (x i)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.toContinuousLinearMap.integrable_comp
      (Integrable.of_eval fun j =>
        integrable_comp_eval (μ := fun i => rowLaw ε (s i) (g i) (x i)) (i := j) (f := fun y => y) (hid j))
  have h2 := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).integral_comp_comm hi
  refine h2.symm.trans ?_
  exact integral_comp_eval (μ := fun i => rowLaw ε (s i) (g i) (x i)) (i := i) (f := fun y => y) (by fun_prop)

end SGF
