module
public import SinkhornGradientFlow.Flow.ProductPlan
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.Flow.GaussianConvergence
public import SinkhornGradientFlow.Flow.TimeIntegral

/-! # The flow preserves products, and `W₂²` adds over the factors

N111 (manuscript lines 4834–4856 and 4922–4927). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ}

/-- **the velocity field of a product** acts on each coordinate -/
theorem ae_velocity_piLaw (ε : Coeff) (r s : Fin d → PTwo ℝ) :
    ∀ᵐ x ∂(piLaw r).meas, ∀ i, velocity ε (piLaw r) (piLaw s) x i = velocity ε (r i) (s i) (x i) := by
  filter_upwards [ae_condMean_piLaw ε r s, ae_condMean_piLaw ε r r] with x h1 h2 i
  simp only [velocity, PiLp.sub_apply, h1 i, h2 i]

theorem norm_sq_eq_sum_coordLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Lp (E d) 2 P) : ‖Z‖ ^ 2 = ∑ i, ‖coordLp P i Z‖ ^ 2 := by
  rw [norm_sq_eq_integral_lawOf, integral_norm_sq_eq_sum]
  simp only [norm_coordLp_sq]

section labels
variable {Ω : Fin d → Type} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]

/-- independent characteristic curves on the line form a characteristic curve in `ℝ^d` -/
theorem IsCharacteristicCurve.piLp {ε : ℝ → Coeff} {p : Fin d → PTwo ℝ} {X : ∀ i, ℝ → Lp ℝ 2 (P i)}
    (h : ∀ i, IsCharacteristicCurve ε (p i) (X i)) :
    IsCharacteristicCurve ε (piLaw p) fun t => SGF.piLp P fun i => X i t := by
  choose W hW hX using h
  refine ⟨fun t => SGF.piLp P fun i => W i t, fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have h1 := (measurePreserving_lawOf (SGF.piLp P fun i => X i t)).quasiMeasurePreserving.ae
      (lawOf_piLp_eq P (fun i => X i t) ▸ ae_velocity_piLaw (ε t) (fun i => lawOf (X i t)) p)
    have h2 : ∀ᵐ w ∂Measure.pi P, ∀ i, W i t (w i) = velocity (ε t) (lawOf (X i t)) (p i) (X i t (w i)) :=
      ae_all_iff.2 fun i => (measurePreserving_eval P i).quasiMeasurePreserving.ae (hW i t ht)
    filter_upwards [h1, h2, coeFn_piLp P fun i => X i t, coeFn_piLp P fun i => W i t] with w h1 h2 h3 h4
    ext i
    rw [h4, h1 i, h3]
    exact h2 i
  · have h1 := IntervalIntegrable.sum Finset.univ (f := fun i s => axisLp P i (W i s)) (μ := volume) (a := 0) (b := t)
      fun i _ => ⟨(axisLp P i).integrable_comp (hX i t ht).1.1, (axisLp P i).integrable_comp (hX i t ht).1.2⟩
    refine h1.congr fun s _ => ?_
    simp only [SGF.piLp, Finset.sum_apply]
  · simp only [SGF.piLp]
    rw [intervalIntegral.integral_finsetSum fun i _ => ⟨(axisLp P i).integrable_comp (hX i t ht).1.1,
      (axisLp P i).integrable_comp (hX i t ht).1.2⟩, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(axisLp P i).intervalIntegral_comp_comm (hX i t ht).1, ← map_add, ← (hX i t ht).2]

theorem coordLp_piLp (X : ∀ i, Lp ℝ 2 (P i)) (i : Fin d) : coordLp (Measure.pi P) i (SGF.piLp P X) =
    Lp.compMeasurePreserving (Function.eval i) (measurePreserving_eval P i) (X i) := by
  refine Lp.ext ?_
  have h1 := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).coeFn_compLpL (SGF.piLp P X)
  filter_upwards [h1, coeFn_piLp P X, Lp.coeFn_compMeasurePreserving (X i) (measurePreserving_eval P i)] with w h1 h2 h3
  rw [h3]
  exact h1.trans (by rw [h2]; rfl)

theorem norm_piLp_sq (X : ∀ i, Lp ℝ 2 (P i)) : ‖SGF.piLp P X‖ ^ 2 = ∑ i, ‖X i‖ ^ 2 := by
  rw [norm_sq_eq_sum_coordLp]
  simp only [coordLp_piLp, Lp.norm_compMeasurePreserving]

theorem piLp_sub (X Y : ∀ i, Lp ℝ 2 (P i)) : SGF.piLp P X - SGF.piLp P Y = SGF.piLp P fun i => X i - Y i := by
  simp only [SGF.piLp, map_sub, Finset.sum_sub_distrib]

end labels

/-- **the flow preserves products** -/
theorem IsFlow.piLaw {ε : ℝ → Coeff} {p : Fin d → PTwo ℝ} {q : Fin d → ℝ → PTwo ℝ} (h : ∀ i, IsFlow ε (p i) (q i)) :
    IsFlow ε (piLaw p) fun t => SGF.piLaw fun i => q i t := by
  choose Ω mΩ P hP X hX hq using h
  refine ⟨∀ i, Ω i, inferInstance, Measure.pi P, inferInstance, fun t => SGF.piLp P fun i => X i t,
    IsCharacteristicCurve.piLp hX, fun t ht => ?_⟩
  exact (congrArg SGF.piLaw (funext fun i => hq i t ht)).trans (lawOf_piLp_eq P fun i => X i t).symm

theorem lawOf_coordLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Lp (E d) 2 P}
    {r : Fin d → PTwo ℝ} (h : lawOf X = piLaw r) (i : Fin d) : lawOf (coordLp P i X) = r i := by
  have h1 : coordLp P i X =ᵐ[P] fun w => X w i := (EuclideanSpace.proj i : E d →L[ℝ] ℝ).coeFn_compLpL X
  have hm : Measurable fun x : E d => x i := by fun_prop
  refine PTwo.ext_meas ?_
  rw [lawOf_meas, Measure.map_congr h1]
  have h2 := Measure.map_map (μ := P) hm (Lp.stronglyMeasurable X).measurable
  refine h2.symm.trans ?_
  rw [← lawOf_meas, h, piLaw_meas, Measure.map_map hm measurable_toLp_pi]
  exact (measurePreserving_eval (fun i => (r i).meas) i).map_eq

/-- **`W₂²` adds over the factors** -/
theorem dist_piLaw_sq (r s : Fin d → PTwo ℝ) : dist (piLaw r) (piLaw s) ^ 2 = ∑ i, dist (r i) (s i) ^ 2 := by
  refine le_antisymm ?_ ?_
  · choose π hP X Y hπ hX hY hlX hlY hd using fun i => exists_isCoupling_norm_eq_dist (r i) (s i)
    have h1 : lawOf (SGF.piLp π X) = piLaw r := (lawOf_piLp_eq π X).trans (congrArg _ (funext hlX))
    have h2 : lawOf (SGF.piLp π Y) = piLaw s := (lawOf_piLp_eq π Y).trans (congrArg _ (funext hlY))
    rw [← h1, ← h2]
    refine (pow_le_pow_left₀ dist_nonneg (dist_lawOf_le _ _) 2).trans_eq ?_
    rw [piLp_sub, norm_piLp_sq]
    simp only [hd]
  · obtain ⟨π, hP, X, Y, -, -, -, hlX, hlY, hd⟩ := exists_isCoupling_norm_eq_dist (piLaw r) (piLaw s)
    rw [← hd, norm_sq_eq_sum_coordLp]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2
    rw [← lawOf_coordLp hlX i, ← lawOf_coordLp hlY i, map_sub]
    exact dist_lawOf_le _ _

end SGF
