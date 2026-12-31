module
public import SinkhornGradientFlow.Plans.Step
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Plans.DensityCoupling
import SinkhornGradientFlow.Plans.ConditionalMeanSpec
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Flow.Averaged
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Iteration.VolumeSum

/-! # Laws with independent projections

Manuscript, Section 7.2, lines 8967–8979: if `q` and `p` have independent projections to the subspaces `W i` of an orthogonal
decomposition, then the sums of the potentials of the factors are potentials, and the conditional means split. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q ν : PTwo V} {h : ℝ}

theorem hasFiniteMoment_factor (q : PTwo V) (W : Submodule ℝ V) :
    AEMeasurable (fun x => W.orthogonalProjectionOnto x) q.meas ∧
      HasFiniteMoment 2 (q.meas.map fun x => W.orthogonalProjectionOnto x) := by
  have hm : AEMeasurable (fun x => W.orthogonalProjectionOnto x) q.meas :=
    W.orthogonalProjectionOnto.continuous.measurable.aemeasurable
  have := (Measure.isProbabilityMeasure_map_iff hm).2 (inferInstance : IsProbabilityMeasure q.meas)
  exact ⟨hm, hasFiniteMoment_iff_memLp_id.2 ((memLp_map_measure_iff aestronglyMeasurable_id hm).2
    (W.orthogonalProjectionOnto.comp_memLp' q.memLp_id))⟩

/-- the law of the projection to `W` -/
@[expose] def factor (q : PTwo V) (W : Submodule ℝ V) : PTwo W :=
  .mk ⟨q.meas.map fun x => W.orthogonalProjectionOnto x,
    (Measure.isProbabilityMeasure_map_iff (hasFiniteMoment_factor q W).1).2 inferInstance⟩ (hasFiniteMoment_factor q W).2

theorem factor_meas (q : PTwo V) (W : Submodule ℝ V) : (factor q W).meas = q.meas.map fun x => W.orthogonalProjectionOnto x :=
  PTwo.meas_mk _ _

theorem measurePreserving_factor (q : PTwo V) (W : Submodule ℝ V) :
    MeasurePreserving (fun x => W.orthogonalProjectionOnto x) q.meas (factor q W).meas :=
  ⟨W.orthogonalProjectionOnto.continuous.measurable, (factor_meas q W).symm⟩

/-- the first assumption of Theorem s2:exclusion: the projections to the subspaces of an orthogonal decomposition are
independent -/
@[expose] def IndepFactors {ι : Type} (W : ι → Submodule ℝ V) (q : PTwo V) : Prop :=
  iIndepFun (fun i x => (W i).orthogonalProjectionOnto x) q.meas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ V} {f g : ∀ i, W i → ℝ}

theorem sum_factor (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤) (x : V) :
    ∑ i, ((W i).orthogonalProjectionOnto x : V) = x :=
  hW.sum_projection_of_mem_iSup x (hs ▸ Submodule.mem_top)

theorem inner_factor (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤) (x y : V) :
    ⟪x, y⟫ = ∑ i, ⟪(W i).orthogonalProjectionOnto x, (W i).orthogonalProjectionOnto y⟫ := by
  nth_rw 1 [← sum_factor hW hs x]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem norm_sq_factor (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤) (x : V) :
    ‖x‖ ^ 2 = ∑ i, ‖(W i).orthogonalProjectionOnto x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_factor hW hs]
  simp only [real_inner_self_eq_norm_sq]

/-- the projection of a point of `W i` to `W j` -/
theorem factor_coe (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) {i j : ι} (u : W i) (hij : j ≠ i) :
    (W j).orthogonalProjectionOnto (u : V) = 0 :=
  Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal fun w hw => hW hij ⟨w, hw⟩ u

theorem exp_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (f g : ∀ i, W i → ℝ) (x y : V) :
    Real.exp ((⟪x, y⟫ - ∑ i, f i ((W i).orthogonalProjectionOnto x) - ∑ i, g i ((W i).orthogonalProjectionOnto y)) / ε.1) =
      ∏ i, Real.exp ((⟪(W i).orthogonalProjectionOnto x, (W i).orthogonalProjectionOnto y⟫ -
        f i ((W i).orthogonalProjectionOnto x) - g i ((W i).orthogonalProjectionOnto y)) / ε.1) := by
  rw [← Real.exp_sum, inner_factor hW hs, ← Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

theorem ae_factor (q : PTwo V) {P : ∀ i, W i → Prop} (h : ∀ i, ∀ᵐ x ∂(factor q (W i)).meas, P i x) :
    ∀ᵐ x ∂q.meas, ∀ i, P i ((W i).orthogonalProjectionOnto x) :=
  ae_all_iff.2 fun i => (measurePreserving_factor q (W i)).quasiMeasurePreserving.ae (h i)

/-- a product of functions of independent projections -/
theorem lintegral_prod_factor (hν : IndepFactors W ν) {F : ∀ i, W i → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    ∫⁻ y, ∏ i, F i ((W i).orthogonalProjectionOnto y) ∂ν.meas = ∏ i, ∫⁻ y, F i y ∂(factor ν (W i)).meas := by
  have h1 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i x => F i ((W i).orthogonalProjectionOnto x)) (hν.comp F hF)
    fun i => (hF i).comp (W i).orthogonalProjectionOnto.continuous.measurable
  rw [h1]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_factor ν (W i)).lintegral_comp (hF i)

/-- **sums of potentials of the factors are potentials**, l. 8969–8974 -/
theorem isDualPair_of_indepFactors (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hν : IndepFactors W ν)
    (h : ∀ i, IsDualPair ε (factor q (W i)) (factor ν (W i)) (f i) (g i)) :
    IsDualPair ε q ν (fun x => ∑ i, f i ((W i).orthogonalProjectionOnto x))
      fun y => ∑ i, g i ((W i).orthogonalProjectionOnto y) := by
  have hf (i : ι) := (h i).measurable_left
  have hg (i : ι) := (h i).measurable_right
  have hP (i : ι) : Measurable fun x : V => (W i).orthogonalProjectionOnto x :=
    (W i).orthogonalProjectionOnto.continuous.measurable
  have mf : Measurable fun x : V => ∑ i, f i ((W i).orthogonalProjectionOnto x) :=
    Finset.measurable_fun_sum _ fun i _ => (hf i).comp (hP i)
  have mg : Measurable fun x : V => ∑ i, g i ((W i).orthogonalProjectionOnto x) :=
    Finset.measurable_fun_sum _ fun i _ => (hg i).comp (hP i)
  refine ⟨mf, mg, ?_⟩
  have e (x y : V) : ENNReal.ofReal (Real.exp ((⟪x, y⟫ - ∑ i, f i ((W i).orthogonalProjectionOnto x) -
      ∑ i, g i ((W i).orthogonalProjectionOnto y)) / ε.1)) =
      ∏ i, ENNReal.ofReal (Real.exp ((⟪(W i).orthogonalProjectionOnto x, (W i).orthogonalProjectionOnto y⟫ -
        f i ((W i).orthogonalProjectionOnto x) - g i ((W i).orthogonalProjectionOnto y)) / ε.1)) := by
    rw [exp_factor ε hW hs, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine isCoupling_withDensity_of_lintegral_eq (κ := 1) (by simp) (by fun_prop) ?_ ?_
  · have h1 := ae_factor q fun i => ae_lintegral_row_eq_one (h i).measurable_density.ennreal_ofReal (h i).isCoupling
    filter_upwards [h1] with x hx
    simp only [e]
    rw [lintegral_prod_factor hν (F := fun i y => ENNReal.ofReal (Real.exp ((⟪(W i).orthogonalProjectionOnto x, y⟫ -
        f i ((W i).orthogonalProjectionOnto x) - g i y) / ε.1))) fun i => by fun_prop]
    exact Finset.prod_eq_one fun i _ => hx i
  · have h1 := ae_factor ν fun i => ae_lintegral_col_eq_one (h i).measurable_density.ennreal_ofReal (h i).isCoupling
    filter_upwards [h1] with y hy
    simp only [e]
    rw [lintegral_prod_factor hq (F := fun i x => ENNReal.ofReal (Real.exp ((⟪x, (W i).orthogonalProjectionOnto y⟫ -
        f i x - g i ((W i).orthogonalProjectionOnto y)) / ε.1))) fun i => by fun_prop]
    exact Finset.prod_eq_one fun i _ => hy i

/-- the projection of a conditional law is the conditional law of the factor -/
theorem map_rowLaw_factor (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hν : IndepFactors W ν) (hg : ∀ i, Measurable (g i)) {x : V}
    (hx : ∀ i, Integrable (fun y => Real.exp ((⟪(W i).orthogonalProjectionOnto x, y⟫ - g i y) / ε.1)) (factor ν (W i)).meas)
    (i : ι) : (rowLaw ε ν (fun y => ∑ i, g i ((W i).orthogonalProjectionOnto y)) x).map
        (fun y => (W i).orthogonalProjectionOnto y) =
      rowLaw ε (factor ν (W i)) (g i) ((W i).orthogonalProjectionOnto x) := by
  have hP (i : ι) : Measurable fun x : V => (W i).orthogonalProjectionOnto x :=
    (W i).orthogonalProjectionOnto.continuous.measurable
  set e : ∀ i, W i → ℝ := fun i y => Real.exp ((⟪(W i).orthogonalProjectionOnto x, y⟫ - g i y) / ε.1) with he
  have me (i : ι) : Measurable (e i) := by fun_prop
  set Z : ι → ℝ := fun i => ∫ y, e i y ∂(factor ν (W i)).meas with hZ
  have hZ0 (i : ι) : 0 < Z i := integral_exp_pos (hx i)
  have h1 (y : V) : Real.exp ((⟪x, y⟫ - ∑ i, g i ((W i).orthogonalProjectionOnto y)) / ε.1) =
      ∏ i, e i ((W i).orthogonalProjectionOnto y) := by
    have := exp_factor ε hW hs (fun _ _ => 0) g x y
    simp only [Finset.sum_const_zero, sub_zero] at this
    exact this
  have h2 : ∫ y, Real.exp ((⟪x, y⟫ - ∑ i, g i ((W i).orthogonalProjectionOnto y)) / ε.1) ∂ν.meas = ∏ i, Z i := by
    simp only [h1]
    have h3 := iIndepFun.integral_fun_prod_eq_prod_integral
      (X := fun i x => e i ((W i).orthogonalProjectionOnto x)) (hν.comp e me)
      fun i => ((me i).comp (hP i)).aestronglyMeasurable
    rw [h3]
    exact Finset.prod_congr rfl fun i _ => (measurePreserving_factor ν (W i)).integral_comp_of_ae (me i).aestronglyMeasurable
  have h4 (i : ι) : ∫⁻ y, ENNReal.ofReal (e i y / Z i) ∂(factor ν (W i)).meas = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hx i).div_const _) (ae_of_all _ fun y => div_nonneg (Real.exp_pos _).le (hZ0 i).le),
      integral_div, div_self (hZ0 i).ne', ENNReal.ofReal_one]
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (hP i) hA, rowLaw, rowLaw, tilted_apply' _ _ ((hP i) hA), tilted_apply' _ _ hA, h2]
  simp only [h1]
  set F : ∀ j, W j → ℝ≥0∞ := fun j u => ENNReal.ofReal (e j u / Z j) *
    (if hj : j = i then A.indicator (fun _ => 1) (hj ▸ u) else 1) with hF
  have mF (j : ι) : Measurable (F j) := by
    refine ((me j).div_const _).ennreal_ofReal.mul ?_
    by_cases hj : j = i
    · subst hj
      simpa using measurable_const.indicator hA
    · simp [hj]
  have h5 (y : V) : ((fun y => (W i).orthogonalProjectionOnto y) ⁻¹' A).indicator
      (fun y => ENNReal.ofReal ((∏ j, e j ((W j).orthogonalProjectionOnto y)) / ∏ j, Z j)) y =
      ∏ j, F j ((W j).orthogonalProjectionOnto y) := by
    have h6 (y : V) : (∏ j, e j ((W j).orthogonalProjectionOnto y)) / ∏ j, Z j =
        ∏ j, (e j ((W j).orthogonalProjectionOnto y) / Z j) := (Finset.prod_div_distrib _ _).symm
    simp only [hF, h6]
    rw [Finset.prod_mul_distrib, Finset.prod_eq_single i (fun j _ hj => dif_neg hj) (by simp),
      ← ENNReal.ofReal_prod_of_nonneg (f := fun j => e j ((W j).orthogonalProjectionOnto y) / Z j) fun j _ =>
        div_nonneg (Real.exp_pos _).le (hZ0 j).le]
    by_cases h : (W i).orthogonalProjectionOnto y ∈ A
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [← lintegral_indicator ((hP i) hA)]
  simp only [h5]
  rw [lintegral_prod_factor hν mF, Finset.prod_eq_single i]
  · rw [← lintegral_indicator hA]
    refine lintegral_congr fun u => ?_
    by_cases h : u ∈ A
    · simp [Set.indicator, h, he, hZ, hF]
    · simp [Set.indicator, h, hF]
  · intro j _ hj
    simp [hj, h4, hF]
  · simp

/-- the conditional means act on each factor, l. 8974 -/
theorem condMean_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hν : IndepFactors W ν) (h : HasGaussianMoment ν.meas ∨ ν = q) (x : V) (i : ι) :
    (W i).orthogonalProjectionOnto (condMean ε q ν x) =
      condMean ε (factor q (W i)) (factor ν (W i)) ((W i).orthogonalProjectionOnto x) := by
  have h' (i : ι) : HasGaussianMoment (factor ν (W i)).meas ∨ factor ν (W i) = factor q (W i) := by
    refine h.imp (fun ⟨a, ha, hi⟩ => ⟨a, ha, ?_⟩) fun h => by rw [h]
    rw [factor_meas, integrable_map_measure (by fun_prop) (W i).orthogonalProjectionOnto.continuous.measurable.aemeasurable]
    refine hi.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact (W i).norm_orthogonalProjectionOnto_apply_le y
  choose f g hp using fun i => exists_isDualPair ε (factor q (W i)) (factor ν (W i))
  have hd := isDualPair_of_indepFactors hW hs hq hν hp
  have hf (i : ι) := (hp i).rowFinite (h' i) ((W i).orthogonalProjectionOnto x)
  have hP : Measurable fun x : V => (W i).orthogonalProjectionOnto x := (W i).orthogonalProjectionOnto.continuous.measurable
  rw [hd.condMean_eq, (hp i).condMean_eq, ← map_rowLaw_factor hW hs hν (fun i => (hp i).measurable_right) (fun i => (hf i).1),
    integral_map (f := fun y => y) hP.aemeasurable aestronglyMeasurable_id]
  refine ((W i).orthogonalProjectionOnto.integral_comp_comm ?_).symm
  have hx := hd.rowFinite h x
  rw [rowLaw, integrable_tilted_iff hx.1]
  refine hx.2.mono' (by have := hd.measurable_right; fun_prop) (ae_of_all _ fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

theorem velocity_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hp : IndepFactors W p) (h : HasGaussianMoment p.meas) (x : V) (i : ι) :
    (W i).orthogonalProjectionOnto (velocity ε q p x) =
      velocity ε (factor q (W i)) (factor p (W i)) ((W i).orthogonalProjectionOnto x) := by
  rw [velocity, map_sub, condMean_factor ε hW hs hq hp (Or.inl h), condMean_factor ε hW hs hq hq (Or.inr rfl), velocity]

end SGF
