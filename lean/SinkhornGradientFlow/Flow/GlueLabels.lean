module
public import SinkhornGradientFlow.Defs.Flow
public import Mathlib.Probability.HasLaw
import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Realize
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Optimal coupling with a law that is given as a function of a label, l. 18496 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- two laws, the second one the law of `r(lab)`, are coupled optimally by positions on a space that carries the label -/
theorem exists_label_coupling {L : Type} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ] {r : L → V} (hr : Measurable r) (q₀ : PTwo V) {q₁ : PTwo V}
    (h₁ : q₁.meas = μ.map r) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (lab : Ω → L) (X Y : Lp V 2 P),
      HasLaw lab μ P ∧ lawOf X = q₀ ∧ (Y =ᵐ[P] fun w => r (lab w)) ∧ ‖X - Y‖ = dist q₀ q₁ := by
  obtain ⟨π, hπ, X, Y, hc, eX, eY, hX, hY, hd⟩ := exists_isCoupling_norm_eq_dist q₁ q₀
  set κ : Kernel L V := π.condKernel.comap r hr with hκ
  set T : L × V → V × V := fun z => (r z.1, z.2) with hT
  have mT : Measurable T := (hr.comp measurable_fst).prodMk measurable_snd
  have eT : (μ ⊗ₘ κ).map T = π := by
    have h1 : (μ ⊗ₘ κ).map T = μ.map r ⊗ₘ π.condKernel := by
      ext s hs
      rw [Measure.map_apply mT hs, Measure.compProd_apply (mT hs), Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hr]
      rfl
    have h2 : π.fst = μ.map r := by rw [Measure.fst, ← h₁]; exact hc.1
    rw [h1, ← h2]; exact π.disintegrate π.condKernel
  have hP : MeasurePreserving T (μ ⊗ₘ κ) π := ⟨mT, eT⟩
  have law : ∀ Z : Lp V 2 π, lawOf (Lp.compMeasurePreserving T hP Z) = lawOf Z := fun Z => PTwo.ext_meas (by
    rw [lawOf_meas, lawOf_meas, Measure.map_congr (Lp.coeFn_compMeasurePreserving Z hP), ← Measure.map_map (Lp.stronglyMeasurable Z).measurable mT, eT])
  refine ⟨L × V, inferInstance, μ ⊗ₘ κ, inferInstance, Prod.fst, Lp.compMeasurePreserving T hP Y, Lp.compMeasurePreserving T hP X, ⟨measurable_fst.aemeasurable, ?_⟩, (law Y).trans hY, ?_, ?_⟩
  · exact Measure.fst_compProd _ _
  · filter_upwards [Lp.coeFn_compMeasurePreserving X hP, hP.quasiMeasurePreserving.ae eX] with w h1 h2
    rw [h1, Function.comp_apply, h2]
  · rw [← map_sub, Lp.norm_compMeasurePreserving, norm_sub_rev, hd, dist_comm]

end SGF
