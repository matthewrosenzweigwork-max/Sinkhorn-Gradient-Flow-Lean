module

public import SinkhornGradientFlow.Independent.TargetBlock
public import SinkhornGradientFlow.Independent.CodeMoments

/-! # Lemma `ng:lem:code-target` (line 16571): the joint space, its coordinates and its reference measure -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace SGF.Target

open SGF.CodePair

variable {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂]

/-! ## coordinates -/

def L1 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₁ :=
  LinearMap.toContinuousLinearMap
    { toFun := blockOne, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def L2 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := blockTwo, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def L3 : Joint σ₁ σ₂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := lastCoord, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] lemma L1_apply (z : Joint σ₁ σ₂) : L1 z = blockOne z := rfl
@[simp] lemma L2_apply (z : Joint σ₁ σ₂) : L2 z = blockTwo z := rfl
@[simp] lemma L3_apply (z : Joint σ₁ σ₂) : L3 z = lastCoord z := rfl

@[simp] lemma blockOne_joint (x : EuclideanSpace ℝ σ₁) (y : EuclideanSpace ℝ σ₂) (H : ℝ) :
    blockOne (joint x y H) = x := rfl
@[simp] lemma blockTwo_joint (x : EuclideanSpace ℝ σ₁) (y : EuclideanSpace ℝ σ₂) (H : ℝ) :
    blockTwo (joint x y H) = y := rfl
@[simp] lemma lastCoord_joint (x : EuclideanSpace ℝ σ₁) (y : EuclideanSpace ℝ σ₂) (H : ℝ) :
    lastCoord (joint x y H) = H := rfl

lemma normSq_split (z : Joint σ₁ σ₂) : ‖z‖ ^ 2 = ‖blockOne z‖ ^ 2 + ‖blockTwo z‖ ^ 2 + lastCoord z ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

/-- the map from the product of the factors -/
def Jm (w : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ) : Joint σ₁ σ₂ := joint w.1.1 w.1.2 w.2

lemma preserving_Jm : MeasurePreserving (Jm : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ → Joint σ₁ σ₂) := by
  have a : MeasurePreserving (Prod.map (WithLp.ofLp : EuclideanSpace ℝ σ₁ → σ₁ → ℝ)
      (WithLp.ofLp : EuclideanSpace ℝ σ₂ → σ₂ → ℝ)) :=
    (PiLp.volume_preserving_ofLp σ₁).prod (PiLp.volume_preserving_ofLp σ₂)
  have b := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : σ₁ ⊕ σ₂ => ℝ)
  have c : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ).symm :=
    (volume_preserving_funUnique Unit ℝ).symm _
  have d := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : (σ₁ ⊕ σ₂) ⊕ Unit => ℝ)
  have f := PiLp.volume_preserving_toLp ((σ₁ ⊕ σ₂) ⊕ Unit)
  have g := (f.comp d).comp ((b.comp a).prod c)
  have e : (Jm : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ → Joint σ₁ σ₂)
      = (WithLp.toLp 2 ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : (σ₁ ⊕ σ₂) ⊕ Unit => ℝ).symm) ∘
        Prod.map ((MeasurableEquiv.sumPiEquivProdPi fun _ : σ₁ ⊕ σ₂ => ℝ).symm ∘
          Prod.map WithLp.ofLp WithLp.ofLp) (MeasurableEquiv.funUnique Unit ℝ).symm := by
    funext w
    refine PiLp.ext fun s => ?_
    rcases s with (s | s) | u <;> rfl
  rw [e]
  exact g

/-! ## the reference measure and the density -/

variable {r₁ : EuclideanSpace ℝ σ₁ → ℝ} {r₂ : EuclideanSpace ℝ σ₂ → ℝ} {B : ℝ}
  {μ₁ : Measure (EuclideanSpace ℝ σ₁)} {μ₂ : Measure (EuclideanSpace ℝ σ₂)}

/-- `p^0` on the product of the factors -/
def nu (μ₁ : Measure (EuclideanSpace ℝ σ₁)) (μ₂ : Measure (EuclideanSpace ℝ σ₂)) (B : ℝ) :
    Measure ((EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ) := (μ₁.prod μ₂).prod (lineGaussian B)

/-- the density of `p^0` -/
def base (r₁ : EuclideanSpace ℝ σ₁ → ℝ) (r₂ : EuclideanSpace ℝ σ₂ → ℝ) (B : ℝ) (z : Joint σ₁ σ₂) : ℝ :=
  r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)

lemma var_ne (B0 : 0 < B) : (⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) ≠ 0 := fun h => by
  have := congrArg NNReal.toReal h
  change B ^ 2 = 0 at this
  exact (pow_ne_zero 2 B0.ne') this

/-- `(W ∘ J) p^0` pushed to the joint space has density `W · base` -/
lemma density_map (B0 : 0 < B) (m1 : Measurable r₁) (m2 : Measurable r₂) (p1 : ∀ x, 0 < r₁ x) (p2 : ∀ y, 0 < r₂ y)
    (h1 : HasDensity μ₁ r₁) (h2 : HasDensity μ₂ r₂) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (W : Joint σ₁ σ₂ → ℝ) (mW : Measurable W) (W0 : ∀ z, 0 ≤ W z) :
    ((nu μ₁ μ₂ B).withDensity fun w => ENNReal.ofReal (W (Jm w))).map Jm
      = volume.withDensity fun z => ENNReal.ofReal (W z * base r₁ r₂ B z) := by
  have mJ : Measurable (Jm : _ → Joint σ₁ σ₂) := (preserving_Jm (σ₁ := σ₁) (σ₂ := σ₂)).measurable
  have mb : Measurable (base r₁ r₂ B) := by
    unfold base
    refine ((m1.comp (L1 (σ₁ := σ₁) (σ₂ := σ₂)).continuous.measurable).mul
      (m2.comp (L2 (σ₁ := σ₁) (σ₂ := σ₂)).continuous.measurable)).mul ?_
    exact (measurable_gaussianPDFReal _ _).comp (L3 (σ₁ := σ₁) (σ₂ := σ₂)).continuous.measurable
  have nuv : nu μ₁ μ₂ B = volume.withDensity fun w => ENNReal.ofReal (base r₁ r₂ B (Jm w)) := by
    have g : lineGaussian B = volume.withDensity (gaussianPDF 0 ⟨B ^ 2, sq_nonneg B⟩) :=
      gaussianReal_of_var_ne_zero _ (var_ne B0)
    have f1 : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (r₁ x)) := by
      rw [← show μ₁ = _ from h1]; infer_instance
    have f2 : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (r₂ x)) := by
      rw [← show μ₂ = _ from h2]; infer_instance
    have m12 : Measurable fun z : EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂ =>
        ENNReal.ofReal (r₁ z.1) * ENNReal.ofReal (r₂ z.2) :=
      (m1.comp measurable_fst).ennreal_ofReal.mul (m2.comp measurable_snd).ennreal_ofReal
    have two : μ₁.prod μ₂ = volume.withDensity fun z => ENNReal.ofReal (r₁ z.1) * ENNReal.ofReal (r₂ z.2) := by
      rw [show μ₁ = _ from h1, show μ₂ = _ from h2]
      exact prod_withDensity m1.ennreal_ofReal m2.ennreal_ofReal
    have three : nu μ₁ μ₂ B = volume.withDensity fun w => ENNReal.ofReal (r₁ w.1.1) * ENNReal.ofReal (r₂ w.1.2)
        * gaussianPDF 0 ⟨B ^ 2, sq_nonneg B⟩ w.2 := by
      rw [nu, two, g]
      exact prod_withDensity m12 (measurable_gaussianPDF _ _)
    rw [three]
    refine congrArg _ (funext fun w => ?_)
    change ENNReal.ofReal (r₁ w.1.1) * ENNReal.ofReal (r₂ w.1.2) * gaussianPDF 0 ⟨B ^ 2, sq_nonneg B⟩ w.2
      = ENNReal.ofReal (r₁ w.1.1 * r₂ w.1.2 * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ w.2)
    rw [ENNReal.ofReal_mul (mul_pos (p1 _) (p2 _)).le, ENNReal.ofReal_mul (p1 _).le]
    rfl
  have prod : (nu μ₁ μ₂ B).withDensity (fun w => ENNReal.ofReal (W (Jm w)))
      = volume.withDensity fun w => ENNReal.ofReal (W (Jm w) * base r₁ r₂ B (Jm w)) := by
    have m3 : Measurable fun w : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ =>
        ENNReal.ofReal (base r₁ r₂ B (Jm w)) := (mb.comp mJ).ennreal_ofReal
    rw [nuv, ← withDensity_mul _ m3 (show Measurable fun w => ENNReal.ofReal (W (Jm w)) from
      (mW.comp mJ).ennreal_ofReal)]
    refine congrArg _ (funext fun w => ?_)
    rw [Pi.mul_apply, ENNReal.ofReal_mul (W0 _), mul_comm]
  rw [prod]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply mJ hs, withDensity_apply _ (mJ hs), withDensity_apply _ hs]
  exact (preserving_Jm (σ₁ := σ₁) (σ₂ := σ₂)).setLIntegral_comp_preimage hs
    ((mW.mul mb).ennreal_ofReal)

/-! ## product integrals against `p^0` -/

variable [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

lemma integrable_three {F : EuclideanSpace ℝ σ₁ → ℝ} {G : EuclideanSpace ℝ σ₂ → ℝ} {h : ℝ → ℝ}
    (iF : Integrable F μ₁) (iG : Integrable G μ₂) (ih : Integrable h (lineGaussian B)) :
    Integrable (fun w : (EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂) × ℝ => F w.1.1 * G w.1.2 * h w.2)
      (nu μ₁ μ₂ B) := (iF.mul_prod iG).mul_prod ih

lemma integral_three (F : EuclideanSpace ℝ σ₁ → ℝ) (G : EuclideanSpace ℝ σ₂ → ℝ) (h : ℝ → ℝ) :
    ∫ w, F w.1.1 * G w.1.2 * h w.2 ∂nu μ₁ μ₂ B = (∫ x, F x ∂μ₁) * (∫ y, G y ∂μ₂) * ∫ H, h H ∂lineGaussian B := by
  rw [nu, integral_prod_mul (fun p : EuclideanSpace ℝ σ₁ × EuclideanSpace ℝ σ₂ => F p.1 * G p.2) h,
    integral_prod_mul F G]

end SGF.Target
