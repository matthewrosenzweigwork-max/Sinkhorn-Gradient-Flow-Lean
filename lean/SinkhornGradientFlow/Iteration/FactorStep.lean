module
public import SinkhornGradientFlow.Iteration.Factors
public import SinkhornGradientFlow.Iteration.IterMap
import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Flow.Isometry
import SinkhornGradientFlow.Flow.IsometryFlow
import TauCeti.Probability.Distributions.Gaussian.Projection

/-! # The iteration in each factor

Manuscript, Section 7.2, lines 8967–8979: each `Q_j` has the product structure of the target, the projections of the
positions evolve by the iteration of the factor, and a radial factor stays radial with equivariant updates. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q γ : PTwo V} {h : ℝ}

section factors
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ V}

theorem stepMap_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hp : IndepFactors W p) (hG : HasGaussianMoment p.meas) (h : ℝ) (x : V) (i : ι) :
    (W i).orthogonalProjectionOnto (stepMap ε p h q x) =
      stepMap ε (factor p (W i)) h (factor q (W i)) ((W i).orthogonalProjectionOnto x) := by
  simp only [stepMap, map_add, map_smul, velocity_factor ε hW hs hq hp hG]

/-- the product structure is preserved -/
theorem indepFactors_step (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hp : IndepFactors W p) (hG : HasGaussianMoment p.meas) (h : ℝ) :
    IndepFactors W (step ε p h q) := by
  have hP (i : ι) : Measurable fun x : V => (W i).orthogonalProjectionOnto x :=
    (W i).orthogonalProjectionOnto.continuous.measurable
  have hT := measurePreserving_stepMap ε p h q
  have h1 : iIndepFun (fun i x => (W i).orthogonalProjectionOnto (stepMap ε p h q x)) q.meas := by
    simp only [stepMap_factor ε hW hs hq hp hG]
    exact iIndepFun.comp hq (fun i => stepMap ε (factor p (W i)) h (factor q (W i))) fun i => measurable_stepMap _ _ _ _
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i => ((hP i).comp hT.measurable).aemeasurable).1 h1
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (hP i).aemeasurable).2 ?_
  rw [← hT.map_eq, Measure.map_map (Measurable.of_eval hP) hT.measurable]
  simp only [Measure.map_map (hP _) hT.measurable]
  exact h2

theorem factor_step (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hq : IndepFactors W q) (hp : IndepFactors W p) (hG : HasGaussianMoment p.meas) (h : ℝ) (i : ι) :
    factor (step ε p h q) (W i) = step ε (factor p (W i)) h (factor q (W i)) := by
  have hP : Measurable fun x : V => (W i).orthogonalProjectionOnto x := (W i).orthogonalProjectionOnto.continuous.measurable
  have hT := measurePreserving_stepMap ε p h q
  refine PTwo.ext_meas ?_
  rw [factor_meas, ← hT.map_eq, ← (measurePreserving_stepMap _ _ h _).map_eq, factor_meas,
    Measure.map_map hP hT.measurable, Measure.map_map (measurable_stepMap _ _ _ _) hP]
  exact congrArg (q.meas.map ·) (funext fun x => stepMap_factor ε hW hs hq hp hG h x i)

/-- l. 8972: each `Q_j` has the same product structure, and its factors are the iterates of the factors -/
theorem iterate_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hγ : IndepFactors W γ) (hp : IndepFactors W p) (hG : HasGaussianMoment p.meas) (h : ℕ → ℝ) (j : ℕ) :
    IndepFactors W (iterate ε p h γ j) ∧
      ∀ i, factor (iterate ε p h γ j) (W i) = iterate ε (factor p (W i)) h (factor γ (W i)) j := by
  induction j with
  | zero => exact ⟨hγ, fun i => rfl⟩
  | succ j ih =>
    refine ⟨indepFactors_step ε hW hs ih.1 hp hG (h j), fun i => ?_⟩
    change factor (step ε p (h j) (iterate ε p h γ j)) (W i) = _
    rw [factor_step ε hW hs ih.1 hp hG, ih.2 i]
    rfl

theorem iterMap_factor (ε : Coeff) (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ) (hs : (⨆ i, W i) = ⊤)
    (hγ : IndepFactors W γ) (hp : IndepFactors W p) (hG : HasGaussianMoment p.meas) (h : ℝ) (j : ℕ) (x : V) (i : ι) :
    (W i).orthogonalProjectionOnto (iterMap ε p h γ j x) =
      iterMap ε (factor p (W i)) h (factor γ (W i)) j ((W i).orthogonalProjectionOnto x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := iterate_factor ε hW hs hγ hp hG (fun _ => h) j
    change (W i).orthogonalProjectionOnto (stepMap ε p h (iterate ε p (fun _ => h) γ j) (iterMap ε p h γ j x)) = _
    rw [stepMap_factor ε hW hs h1.1 hp hG, ih, h1.2 i]
    rfl

/-- the initial law has the product structure for every orthogonal decomposition -/
theorem indepFactors_stdGaussian (hW : OrthogonalFamily ℝ (fun i => W i) fun i => (W i).subtypeₗᵢ)
    (hγ : γ.meas = stdGaussian V) : IndepFactors W γ ∧ ∀ i, (factor γ (W i)).meas = stdGaussian (W i) := by
  refine ⟨?_, fun i => ?_⟩
  · unfold IndepFactors
    rw [hγ]
    exact TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian W fun i j hij =>
      Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv => hW hij ⟨u, hu⟩ ⟨v, hv⟩
  · rw [factor_meas, hγ]
    exact Submodule.map_orthogonalProjectionOnto_stdGaussian (W i)

end factors

/-- invariance under all linear isometries -/
@[expose] def IsRadialLaw (q : PTwo V) : Prop := ∀ R : V ≃ₗᵢ[ℝ] V, q.meas.map R = q.meas

theorem IsRadialLaw.mapIso (hq : IsRadialLaw q) (R : V ≃ₗᵢ[ℝ] V) : PTwo.mapIso R.toAffineIsometryEquiv q = q :=
  PTwo.ext_meas (by rw [PTwo.mapIso_meas]; exact hq R)

theorem isRadialLaw_stdGaussian (hγ : γ.meas = stdGaussian V) : IsRadialLaw γ := fun R => by
  rw [hγ]; exact stdGaussian_map R

/-- l. 8976: the laws stay radial -/
theorem IsRadialLaw.iterate (hγ : IsRadialLaw γ) (hp : IsRadialLaw p) (ε : Coeff) (h : ℕ → ℝ) (j : ℕ) :
    IsRadialLaw (iterate ε p h γ j) := fun R => by
  have h1 := iterate_mapIso (T := R.toAffineIsometryEquiv) ε p h γ j
  rw [hγ.mapIso R, hp.mapIso R] at h1
  nth_rw 2 [h1]
  rw [PTwo.mapIso_meas]
  rfl

/-- l. 8975–8978: the update of a radial law is equivariant -/
theorem IsRadialLaw.stepMap (hq : IsRadialLaw q) (hp : IsRadialLaw p) (hG : HasGaussianMoment p.meas) (R : V ≃ₗᵢ[ℝ] V) (x : V) :
    stepMap ε p h q (R x) = R (stepMap ε p h q x) := by
  have h1 := velocity_mapIso (T := R.toAffineIsometryEquiv) ε q hG x
  rw [hq.mapIso R, hp.mapIso R] at h1
  have h2 : velocity ε q p (R x) = R (velocity ε q p x) := h1
  simp only [SGF.stepMap, h2, map_add, map_smul]

end SGF
