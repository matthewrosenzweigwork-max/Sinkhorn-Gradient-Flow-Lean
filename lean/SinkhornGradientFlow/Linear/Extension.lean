module
public import SinkhornGradientFlow.Flow.Laws

/-! # Variables with a prescribed law on an enlarged space of labels

For a square-integrable variable `X` and a law `ν` there are an extension of the space of labels and a variable of law `ν` whose distance
from `X` is the Wasserstein distance of the laws. Support for the proof of Theorem 2.5. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- a coupling of the law of `X` is realized on an extension of the space of labels -/
theorem exists_extension {X : Ω → V} (hX : Measurable X) {π : Measure (V × V)} [IsProbabilityMeasure π] (h : π.fst = P.map X) :
    ∃ P' : Measure (Ω × V), IsProbabilityMeasure P' ∧ MeasurePreserving Prod.fst P' P ∧
      MeasurePreserving (fun z : Ω × V => (X z.1, z.2)) P' π := by
  let κ : Kernel Ω V := π.condKernel.comap X hX
  have hm : Measurable fun z : Ω × V => (X z.1, z.2) := (hX.comp measurable_fst).prodMk measurable_snd
  refine ⟨P ⊗ₘ κ, inferInstance, ⟨measurable_fst, Measure.fst_compProd P κ⟩, hm, ?_⟩
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFm : Measurable fun a : Ω × V => F (X a.1, a.2) := hF.comp hm
  rw [lintegral_map hF hm, Measure.lintegral_compProd hFm]
  conv_rhs => rw [← π.disintegrate π.condKernel, h, Measure.lintegral_compProd hF]
  rw [lintegral_map (by exact Measurable.lintegral_kernel_prod_right' hF) hX]
  rfl

/-- a variable of law `ν` as close as possible to a given one -/
theorem exists_extension_dist (X : Lp V 2 P) (ν : PTwo V) :
    ∃ (P' : Measure (Ω × V)) (_ : IsProbabilityMeasure P') (hφ : MeasurePreserving Prod.fst P' P) (Y : Lp V 2 P'),
      lawOf Y = ν ∧ ‖Y - Lp.compMeasurePreserving Prod.fst hφ X‖ = dist ν (lawOf X) := by
  obtain ⟨π, hP, X₁, Y₁, hc, e1, e2, hX₁, hY₁, hd⟩ := exists_isCoupling_norm_eq_dist (lawOf X) ν
  obtain ⟨P', hP', h1, h2⟩ := exists_extension (Lp.stronglyMeasurable X).measurable (hc.fst_eq.trans (lawOf_meas X))
  refine ⟨P', hP', h1, Lp.compMeasurePreserving _ h2 Y₁, (lawOf_compMeasurePreserving h2 Y₁).trans hY₁, ?_⟩
  have e : Lp.compMeasurePreserving Prod.fst h1 X = Lp.compMeasurePreserving _ h2 X₁ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving X h1, Lp.coeFn_compMeasurePreserving X₁ h2, h2.quasiMeasurePreserving.ae e1] with w w1 w2 w3
    rw [w1, w2, Function.comp_apply, Function.comp_apply, w3]
  rw [e, ← map_sub, Lp.norm_compMeasurePreserving, norm_sub_rev, hd, dist_comm]

end SGF.Lin
