module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Realize
import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Flow.Tracking
import SinkhornGradientFlow.Flow.GlueLabels
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # The whole iteration on a label space that also carries given positions at a later step, l. 18619–18626 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- two label spaces glued along positions with the same law -/
theorem exists_glued_labels {L₁ L₂ : Type} [MeasurableSpace L₁] [StandardBorelSpace L₁] [Nonempty L₁] [MeasurableSpace L₂] {μ₁ : Measure L₁} {μ₂ : Measure L₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {r₁ : L₁ → V} {r₂ : L₂ → V} (hr₁ : Measurable r₁) (hr₂ : Measurable r₂) (h : μ₁.map r₁ = μ₂.map r₂) :
    ∃ P : Measure (L₂ × L₁), IsProbabilityMeasure P ∧ MeasurePreserving Prod.fst P μ₂ ∧ MeasurePreserving Prod.snd P μ₁ ∧ ∀ᵐ w ∂P, r₁ w.2 = r₂ w.1 := by
  have m₁ : Measurable fun l => (r₁ l, l) := hr₁.prodMk measurable_id
  set ρ : Measure (V × L₁) := μ₁.map fun l => (r₁ l, l) with hρ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff m₁.aemeasurable).2 inferInstance
  set κ : Kernel L₂ L₁ := ρ.condKernel.comap r₂ hr₂ with hκ
  have mT : Measurable fun z : L₂ × L₁ => (r₂ z.1, z.2) := (hr₂.comp measurable_fst).prodMk measurable_snd
  have e1 : ρ.fst = μ₂.map r₂ := by rw [Measure.fst, hρ, Measure.map_map measurable_fst m₁, ← h]; rfl
  have e2 : (μ₂ ⊗ₘ κ).map (fun z => (r₂ z.1, z.2)) = ρ := by
    have h1 : (μ₂ ⊗ₘ κ).map (fun z => (r₂ z.1, z.2)) = μ₂.map r₂ ⊗ₘ ρ.condKernel := by
      ext s hs
      rw [Measure.map_apply mT hs, Measure.compProd_apply (mT hs), Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hr₂]
      rfl
    rw [h1, ← e1]; exact ρ.disintegrate ρ.condKernel
  have e3 : ∀ᵐ z ∂ρ, r₁ z.2 = z.1 := by
    have hs : MeasurableSet {z : V × L₁ | r₁ z.2 = z.1} := measurableSet_eq_fun (hr₁.comp measurable_snd) measurable_fst
    exact (ae_map_iff m₁.aemeasurable hs).2 (ae_of_all _ fun _ => rfl)
  refine ⟨μ₂ ⊗ₘ κ, inferInstance, ⟨measurable_fst, Measure.fst_compProd _ _⟩, ⟨measurable_snd, ?_⟩, ?_⟩
  · have : (μ₂ ⊗ₘ κ).map Prod.snd = ρ.map Prod.snd := by rw [← e2, Measure.map_map measurable_snd mT]; rfl
    rw [this, hρ, Measure.map_map measurable_snd m₁]
    exact Measure.map_id
  · rw [← e2] at e3
    exact ae_of_ae_map mT.aemeasurable e3

/-- the iteration `X` from a start with law `q₀`, coupled optimally with a position of law `g`, on a space that also carries the labels
`Ω₂`, such that `X_n` is coupled optimally with a given position `Z` on `Ω₂` -/
theorem exists_late_labels (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (q₀ g : PTwo V) (n : ℕ) {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (Z : Lp V 2 P₂) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (b : Ω → Ω₂) (hb : MeasurePreserving b P P₂)
      (X : ℕ → Lp V 2 P) (X₀ : Lp V 2 P), lawOf X₀ = g ∧ ‖X 0 - X₀‖ = dist q₀ g ∧ (∀ k, lawOf (X k) = iterate ε p h q₀ k) ∧
        (∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p (X k w)) ∧
        ‖X n - Lp.compMeasurePreserving b hb Z‖ = dist (iterate ε p h q₀ n) (lawOf Z) := by
  obtain ⟨Ω₃, _, P₃, _, b₃, X', Y, hb₃, hX', hY, hd⟩ := exists_label_coupling (μ := P₂) (r := Z) (Lp.stronglyMeasurable Z).measurable (iterate ε p h q₀ n) (lawOf_meas Z)
  obtain ⟨π, _, X₁, Y₁, -, -, -, hX₁, hY₁, hd₁⟩ := exists_isCoupling_norm_eq_dist q₀ g
  have hl : ∀ k, lawOf (labelIterate ε p h X₁ k) = iterate ε p h q₀ k := fun k => by rw [lawOf_labelIterate, hX₁]
  obtain ⟨P, _, h2, h1, hae⟩ := exists_glued_labels (μ₁ := π) (μ₂ := P₃) (r₁ := labelIterate ε p h X₁ n) (r₂ := X') (Lp.stronglyMeasurable _).measurable
    (Lp.stronglyMeasurable _).measurable (by rw [← lawOf_meas, ← lawOf_meas, hl, hX'])
  have hb₃' : ∃ b : Ω₃ → Ω₂, MeasurePreserving b P₃ P₂ ∧ b₃ =ᵐ[P₃] b := by
    obtain ⟨b, hbm, hbe⟩ := hb₃.aemeasurable
    exact ⟨b, ⟨hbm, by rw [← Measure.map_congr hbe, hb₃.map_eq]⟩, hbe⟩
  obtain ⟨b, hbp, hbe⟩ := hb₃'
  refine ⟨Ω₃ × (V × V), inferInstance, P, inferInstance, fun w => b w.1, hbp.comp h2, fun k => Lp.compMeasurePreserving Prod.snd h1 (labelIterate ε p h X₁ k),
    Lp.compMeasurePreserving Prod.snd h1 Y₁, ?_, ?_, fun k => ?_, fun k => ?_, ?_⟩
  · rw [lawOf_compMeasurePreserving, hY₁]
  · rw [← map_sub, Lp.norm_compMeasurePreserving]; exact hd₁
  · rw [lawOf_compMeasurePreserving, hl]
  · have e0 : ∀ k, _ =ᵐ[P] _ := fun k => Lp.coeFn_compMeasurePreserving (labelIterate ε p h X₁ k) h1
    have e1 : labelIterate ε p h X₁ (k + 1) = labelIterate ε p h X₁ k + h k • drift ε p (labelIterate ε p h X₁ k) := rfl
    filter_upwards [e0 k, e0 (k + 1), h1.quasiMeasurePreserving.ae (Lp.coeFn_add (labelIterate ε p h X₁ k) (h k • drift ε p (labelIterate ε p h X₁ k))),
      h1.quasiMeasurePreserving.ae (Lp.coeFn_smul (h k) (drift ε p (labelIterate ε p h X₁ k))), h1.quasiMeasurePreserving.ae (coeFn_drift ε p (labelIterate ε p h X₁ k))] with w a0 a1 a2 a3 a4
    rw [a1, a0, Function.comp_apply, Function.comp_apply, e1, a2, Pi.add_apply, a3, Pi.smul_apply, a4, lawOf_compMeasurePreserving]
  · have e1 : Lp.compMeasurePreserving Prod.snd h1 (labelIterate ε p h X₁ n) = Lp.compMeasurePreserving Prod.fst h2 X' := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving (labelIterate ε p h X₁ n) h1, Lp.coeFn_compMeasurePreserving X' h2, hae] with w a1 a2 a3
      rw [a1, a2]; exact a3
    have e2 : Lp.compMeasurePreserving (fun w : Ω₃ × (V × V) => b w.1) (hbp.comp h2) Z = Lp.compMeasurePreserving Prod.fst h2 Y := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving Z (hbp.comp h2), Lp.coeFn_compMeasurePreserving Y h2, h2.quasiMeasurePreserving.ae hY, h2.quasiMeasurePreserving.ae hbe] with w a1 a2 a3 a4
      rw [a2, Function.comp_apply, a3, a4]; exact a1
    dsimp only
    rw [e1, e2, ← map_sub, Lp.norm_compMeasurePreserving]
    exact hd

end SGF
