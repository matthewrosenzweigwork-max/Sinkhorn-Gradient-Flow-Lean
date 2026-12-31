module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# The four functions theorem and the FKG inequality for densities on a product of lines

General supporting lemmas for Appendix A.2 of the manuscript (the comparison at l. 11300 ff.),
without a passage through finite grids. The four functions inequality for integrals holds on a
linear order, passes to products, and hence holds for a finite product of σ-finite measures on
linear orders. Holley's inequality and the FKG inequality for log-supermodular densities follow.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SGF

@[expose] public section

/-- The four functions inequality for integrals with respect to `μ`. -/
def FourFunctions {α : Type*} [Lattice α] [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∀ f₁ f₂ f₃ f₄ : α → ℝ≥0∞, Measurable f₁ → Measurable f₂ → Measurable f₃ → Measurable f₄ →
    (∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)) →
    (∫⁻ x, f₁ x ∂μ) * ∫⁻ x, f₂ x ∂μ ≤ (∫⁻ x, f₃ x ∂μ) * ∫⁻ x, f₄ x ∂μ

end

theorem ennreal_add_le {u v A B : ℝ≥0∞} (hu : u ≤ A) (hv : v ≤ A) (h : u * v ≤ A * B) :
    u + v ≤ A + B := by
  rcases eq_or_ne A ∞ with rfl | hA
  · simp
  rcases eq_or_ne B ∞ with rfl | hB
  · simp
  lift A to NNReal using hA
  lift B to NNReal using hB
  lift u to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hu
  lift v to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hv
  norm_cast at *
  rcases eq_or_ne A 0 with rfl | hA0
  · simp_all
  have hA0 : 0 < (A : ℝ) := by positivity
  have hu : (u : ℝ) ≤ A := by exact_mod_cast hu
  have hv : (v : ℝ) ≤ A := by exact_mod_cast hv
  have h : (u : ℝ) * v ≤ A * B := by exact_mod_cast h
  have : (u : ℝ) + v ≤ A + B := by
    refine le_of_mul_le_mul_left ?_ hA0
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv)]
  exact_mod_cast this

public section

theorem fourFunctions_of_linearOrder {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] : FourFunctions μ := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h
  have key (x y : α) : f₁ x * f₂ y + f₂ x * f₁ y ≤ f₃ x * f₄ y + f₄ x * f₃ y := by
    have main : ∀ x y : α, x ≤ y →
        f₁ x * f₂ y + f₂ x * f₁ y ≤ f₃ x * f₄ y + f₄ x * f₃ y := by
      intro x y hxy
      refine ennreal_add_le ?_ ?_ ?_
      · simpa [hxy] using h x y
      · simpa [hxy, mul_comm] using h y x
      · have := mul_le_mul' (h x x) (h y y)
        simp only [inf_idem, sup_idem] at this
        calc _ = f₁ x * f₂ x * (f₁ y * f₂ y) := by ring
          _ ≤ _ := this
          _ = _ := by ring
    rcases le_total x y with hxy | hxy
    · exact main x y hxy
    · have := main y x hxy
      calc _ = f₁ y * f₂ x + f₂ y * f₁ x := by ring
        _ ≤ _ := this
        _ = _ := by ring
  have hi {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
      ∫⁻ z, f z.1 * g z.2 ∂(μ.prod μ) = (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ :=
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable
  have := lintegral_mono (μ := μ.prod μ) fun z => key z.1 z.2
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), hi h₁ h₂, hi h₂ h₁,
    hi h₃ h₄, hi h₄ h₃, mul_comm (∫⁻ x, f₂ x ∂μ), mul_comm (∫⁻ x, f₄ x ∂μ), ← two_mul,
    ← two_mul] at this
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 this

theorem FourFunctions.prod {α β : Type*} [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν] (hμ : FourFunctions μ)
    (hν : FourFunctions ν) : FourFunctions (μ.prod ν) := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h
  rw [lintegral_prod _ h₁.aemeasurable, lintegral_prod _ h₂.aemeasurable,
    lintegral_prod _ h₃.aemeasurable, lintegral_prod _ h₄.aemeasurable]
  refine hμ _ _ _ _ h₁.lintegral_prod_right' h₂.lintegral_prod_right' h₃.lintegral_prod_right'
    h₄.lintegral_prod_right' fun x x' => ?_
  exact hν _ _ _ _ (h₁.comp measurable_prodMk_left) (h₂.comp measurable_prodMk_left)
    (h₃.comp measurable_prodMk_left) (h₄.comp measurable_prodMk_left)
    fun y y' => h (x, y) (x', y')

theorem FourFunctions.of_equiv {α β : Type*} [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (hν : FourFunctions ν) (e : β ≃ᵐ α)
    (he : MeasurePreserving e ν μ) (hinf : ∀ x y, e (x ⊓ y) = e x ⊓ e y)
    (hsup : ∀ x y, e (x ⊔ y) = e x ⊔ e y) : FourFunctions μ := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h
  rw [← he.lintegral_comp h₁, ← he.lintegral_comp h₂, ← he.lintegral_comp h₃,
    ← he.lintegral_comp h₄]
  refine hν _ _ _ _ (h₁.comp e.measurable) (h₂.comp e.measurable) (h₃.comp e.measurable)
    (h₄.comp e.measurable) fun x y => ?_
  rw [hinf, hsup]
  exact h _ _

theorem fourFunctions_pi_fin {n : ℕ} {α : Fin n → Type*} [∀ i, LinearOrder (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    FourFunctions (Measure.pi μ) := by
  induction n with
  | zero =>
    intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h
    rw [Measure.pi_of_empty μ isEmptyElim, lintegral_dirac' _ h₁, lintegral_dirac' _ h₂,
      lintegral_dirac' _ h₃, lintegral_dirac' _ h₄]
    simpa using h isEmptyElim isEmptyElim
  | succ n ih =>
    refine ((fourFunctions_of_linearOrder (μ 0)).prod
      (ih fun i => μ ((0 : Fin (n + 1)).succAbove i))).of_equiv
      (MeasurableEquiv.piFinSuccAbove α 0).symm
      (measurePreserving_piFinSuccAbove μ 0).symm ?_ ?_ <;>
    · intro x y
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove] <;> rfl

/-- **Four functions theorem** for a finite product of σ-finite measures on linear orders. -/
theorem fourFunctions_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, LinearOrder (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    FourFunctions (Measure.pi μ) := by
  let e := (Fintype.equivFin ι).symm
  refine (fourFunctions_pi_fin fun i => μ (e i)).of_equiv (MeasurableEquiv.piCongrLeft α e)
    (measurePreserving_piCongrLeft μ e) ?_ ?_ <;>
  · intro x y
    funext i
    obtain ⟨i, rfl⟩ := e.surjective i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

section Holley

variable {α : Type*} [Lattice α] [MeasurableSpace α] {μ : Measure α}

/-- **Holley's inequality** for densities, in terms of lower integrals. -/
theorem FourFunctions.holley_lintegral (hμ : FourFunctions μ) {φ ψ h : α → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hh : Measurable h) (hmono : Monotone h)
    (H : ∀ x y, φ x * ψ y ≤ φ (x ⊓ y) * ψ (x ⊔ y)) :
    (∫⁻ x, h x * φ x ∂μ) * ∫⁻ x, ψ x ∂μ ≤ (∫⁻ x, φ x ∂μ) * ∫⁻ x, h x * ψ x ∂μ :=
  hμ _ _ _ _ (hh.mul hφ) hψ hφ (hh.mul hψ) fun x y => by
    calc h x * φ x * ψ y = h x * (φ x * ψ y) := mul_assoc _ _ _
      _ ≤ h (x ⊔ y) * (φ (x ⊓ y) * ψ (x ⊔ y)) := mul_le_mul' (hmono le_sup_left) (H x y)
      _ = _ := by ring

/-- **The FKG inequality** for a log-supermodular density, in terms of lower integrals. -/
theorem FourFunctions.fkg_lintegral (hμ : FourFunctions μ) {φ g h : α → ℝ≥0∞}
    (hφ : Measurable φ) (hg : Measurable g) (hh : Measurable h) (hgm : Monotone g)
    (hhm : Monotone h) (H : ∀ x y, φ x * φ y ≤ φ (x ⊓ y) * φ (x ⊔ y)) :
    (∫⁻ x, g x * φ x ∂μ) * ∫⁻ x, h x * φ x ∂μ ≤
      (∫⁻ x, φ x ∂μ) * ∫⁻ x, g x * h x * φ x ∂μ :=
  hμ _ _ _ _ (hg.mul hφ) (hh.mul hφ) hφ ((hg.mul hh).mul hφ) fun x y => by
    calc g x * φ x * (h y * φ y) = g x * h y * (φ x * φ y) := by ring
      _ ≤ g (x ⊔ y) * h (x ⊔ y) * (φ (x ⊓ y) * φ (x ⊔ y)) :=
        mul_le_mul' (mul_le_mul' (hgm le_sup_left) (hhm le_sup_right)) (H x y)
      _ = _ := by ring

end Holley

end

/-- Truncation from below converges in the mean. -/
theorem tendsto_integral_max_neg {α : Type*} [MeasurableSpace α] {ρ : Measure α} {h : α → ℝ}
    (hh : Integrable h ρ) :
    Tendsto (fun n : ℕ => ∫ x, max (h x) (-n) ∂ρ) atTop (𝓝 (∫ x, h x ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |h x|)
    (fun n => hh.aestronglyMeasurable.sup aestronglyMeasurable_const) hh.abs
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact abs_le.2 ⟨by linarith [neg_abs_le (h x), le_max_left (h x) (-n : ℝ)],
      max_le (le_abs_self _) (by linarith [abs_nonneg (h x)])⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (-h x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact (max_eq_left (by linarith)).symm

theorem integral_withDensity_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ≥0∞} (hφ : Measurable φ) {h : α → ℝ} (hh : Measurable h) (h0 : 0 ≤ h) :
    ∫ x, h x ∂(μ.withDensity φ) = (∫⁻ x, ENNReal.ofReal (h x) * φ x ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hh.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hφ hh.ennreal_ofReal]
  simp only [Pi.mul_apply, mul_comm]

theorem lintegral_mul_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ≥0∞} (hφ : Measurable φ) {h : α → ℝ} (hh : Measurable h)
    (hi : Integrable h (μ.withDensity φ)) : ∫⁻ x, ENNReal.ofReal (h x) * φ x ∂μ ≠ ∞ := by
  have := hi.lintegral_lt_top.ne
  rw [lintegral_withDensity_eq_lintegral_mul _ hφ hh.ennreal_ofReal] at this
  simpa only [Pi.mul_apply, mul_comm] using this

public section

section Real

variable {α : Type*} [Lattice α] [MeasurableSpace α] {μ : Measure α}

/-- **Holley's inequality** for finite measures with densities `φ` and `ψ`: the normalized
integral of an increasing function is larger for the second. -/
theorem FourFunctions.holley (hμ : FourFunctions μ) {φ ψ : α → ℝ≥0∞} {h : α → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hh : Measurable h) (hmono : Monotone h)
    (H : ∀ x y, φ x * ψ y ≤ φ (x ⊓ y) * ψ (x ⊔ y)) [IsFiniteMeasure (μ.withDensity φ)]
    [IsFiniteMeasure (μ.withDensity ψ)] (h1 : Integrable h (μ.withDensity φ))
    (h2 : Integrable h (μ.withDensity ψ)) :
    (∫ x, h x ∂(μ.withDensity φ)) * (μ.withDensity ψ).real Set.univ ≤
      (μ.withDensity φ).real Set.univ * ∫ x, h x ∂(μ.withDensity ψ) := by
  have mass {φ : α → ℝ≥0∞} : (μ.withDensity φ).real Set.univ = (∫⁻ x, φ x ∂μ).toReal := by
    rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have mass' {φ : α → ℝ≥0∞} [IsFiniteMeasure (μ.withDensity φ)] : ∫⁻ x, φ x ∂μ ≠ ∞ := by
    have := measure_ne_top (μ.withDensity φ) Set.univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  -- nonnegative functions
  have h0 : ∀ g : α → ℝ, Measurable g → Monotone g → 0 ≤ g → Integrable g (μ.withDensity φ) →
      Integrable g (μ.withDensity ψ) → (∫ x, g x ∂(μ.withDensity φ)) *
        (μ.withDensity ψ).real Set.univ ≤
      (μ.withDensity φ).real Set.univ * ∫ x, g x ∂(μ.withDensity ψ) := by
    intro g hg hgm hg0 i1 i2
    rw [integral_withDensity_nonneg hφ hg hg0, integral_withDensity_nonneg hψ hg hg0, mass, mass,
      ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top mass' (lintegral_mul_ne_top hψ hg i2))
      (hμ.holley_lintegral hφ hψ hg.ennreal_ofReal
        (fun x y hxy => ENNReal.ofReal_le_ofReal (hgm hxy)) H)
  refine le_of_tendsto_of_tendsto' ((tendsto_integral_max_neg h1).mul_const _)
    ((tendsto_integral_max_neg h2).const_mul _) fun n => ?_
  have j1 : Integrable (fun x => max (h x) (-n : ℝ)) (μ.withDensity φ) :=
    h1.sup (integrable_const _)
  have j2 : Integrable (fun x => max (h x) (-n : ℝ)) (μ.withDensity ψ) :=
    h2.sup (integrable_const _)
  have := h0 (fun x => max (h x) (-n) + n) ((hh.max measurable_const).add_const _)
    (fun x y hxy => add_le_add (max_le_max (hmono hxy) le_rfl) le_rfl)
    (fun x => by
      have := le_max_right (h x) (-n : ℝ)
      change (0 : ℝ) ≤ _; linarith)
    (j1.add (integrable_const _)) (j2.add (integrable_const _))
  rw [integral_add j1 (integrable_const _), integral_add j2 (integrable_const _)] at this
  simp only [integral_const, smul_eq_mul] at this
  linarith

/-- **The FKG inequality** for a finite measure with a log-supermodular density. -/
theorem FourFunctions.fkg (hμ : FourFunctions μ) {φ : α → ℝ≥0∞} {g h : α → ℝ}
    (hφ : Measurable φ) (hg : Measurable g) (hh : Measurable h) (hgm : Monotone g)
    (hhm : Monotone h) (H : ∀ x y, φ x * φ y ≤ φ (x ⊓ y) * φ (x ⊔ y))
    [IsFiniteMeasure (μ.withDensity φ)] (h1 : Integrable g (μ.withDensity φ))
    (h2 : Integrable h (μ.withDensity φ)) (h12 : Integrable (g * h) (μ.withDensity φ)) :
    (∫ x, g x ∂(μ.withDensity φ)) * ∫ x, h x ∂(μ.withDensity φ) ≤
      (μ.withDensity φ).real Set.univ * ∫ x, g x * h x ∂(μ.withDensity φ) := by
  set ρ := μ.withDensity φ with hρ
  -- a nonnegative factor is absorbed in the density
  have h0 : ∀ G : α → ℝ, Measurable G → Monotone G → 0 ≤ G → Integrable G ρ →
      Integrable (fun x => G x * h x) ρ →
      (∫ x, G x ∂ρ) * ∫ x, h x ∂ρ ≤ ρ.real Set.univ * ∫ x, G x * h x ∂ρ := by
    intro G hG hGm hG0 i1 i2
    have hGo : Measurable fun x => ENNReal.ofReal (G x) := hG.ennreal_ofReal
    have e0 : μ.withDensity (φ * fun x => ENNReal.ofReal (G x)) =
        ρ.withDensity fun x => ENNReal.ofReal (G x) := withDensity_mul μ hφ hGo
    have hlt : ∀ᵐ x ∂ρ, ENNReal.ofReal (G x) < ∞ := .of_forall fun x => ENNReal.ofReal_lt_top
    have tr (x : α) : (ENNReal.ofReal (G x)).toReal = G x := ENNReal.toReal_ofReal (hG0 x)
    have : IsFiniteMeasure (ρ.withDensity fun x => ENNReal.ofReal (G x)) :=
      isFiniteMeasure_withDensity_ofReal i1.2
    have : IsFiniteMeasure (μ.withDensity (φ * fun x => ENNReal.ofReal (G x))) := by rwa [e0]
    have i3 : Integrable h (μ.withDensity (φ * fun x => ENNReal.ofReal (G x))) := by
      rw [e0, integrable_withDensity_iff_integrable_smul' hGo hlt]
      simpa only [tr, smul_eq_mul] using i2
    have key := hμ.holley hφ (hφ.mul hGo) hh hhm (fun x y => by
      calc φ x * (φ y * ENNReal.ofReal (G y)) = φ x * φ y * ENNReal.ofReal (G y) := by ring
        _ ≤ φ (x ⊓ y) * φ (x ⊔ y) * ENNReal.ofReal (G (x ⊔ y)) :=
          mul_le_mul' (H x y) (ENNReal.ofReal_le_ofReal (hGm le_sup_right))
        _ = φ (x ⊓ y) * (φ (x ⊔ y) * ENNReal.ofReal (G (x ⊔ y))) := by ring) h2 i3
    have e1 : (μ.withDensity (φ * fun x => ENNReal.ofReal (G x))).real Set.univ = ∫ x, G x ∂ρ := by
      rw [e0, measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        integral_eq_lintegral_of_nonneg_ae (.of_forall hG0) hG.aestronglyMeasurable]
    have e2 : ∫ x, h x ∂(μ.withDensity (φ * fun x => ENNReal.ofReal (G x))) =
        ∫ x, G x * h x ∂ρ := by
      rw [e0, integral_withDensity_eq_integral_toReal_smul hGo hlt]
      simp only [tr, smul_eq_mul]
    rw [e1, e2] at key
    linarith
  have h12' : Integrable (fun x => g x * h x) ρ := h12
  have hbd (n : ℕ) (x : α) : |max (g x) (-n : ℝ)| ≤ |g x| := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact abs_le.2 ⟨by linarith [neg_abs_le (g x), le_max_left (g x) (-n : ℝ)],
      max_le (le_abs_self _) (by linarith [abs_nonneg (g x)])⟩
  have hbd' (n : ℕ) (x : α) : ‖max (g x) (-n : ℝ) * h x‖ ≤ |g x * h x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd n x) (abs_nonneg _)
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => max (g x) (-n : ℝ) * h x) ρ :=
    ((hg.max measurable_const).mul hh).aestronglyMeasurable
  have hlim : Tendsto (fun n : ℕ => ∫ x, max (g x) (-n : ℝ) * h x ∂ρ) atTop
      (𝓝 (∫ x, g x * h x ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |g x * h x|) hmeas h12'.abs
      (fun n => .of_forall (hbd' n)) (.of_forall fun x => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (-g x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [max_eq_left (by linarith)]
  refine le_of_tendsto_of_tendsto' ((tendsto_integral_max_neg h1).mul_const _)
    (hlim.const_mul _) fun n => ?_
  have j1 : Integrable (fun x => max (g x) (-n : ℝ)) ρ := h1.sup (integrable_const _)
  have j2 : Integrable (fun x => max (g x) (-n : ℝ) * h x) ρ :=
    h12'.abs.mono' (hmeas n) (.of_forall (hbd' n))
  have j3 : (fun x => (max (g x) (-n : ℝ) + n) * h x) =
      fun x => max (g x) (-n : ℝ) * h x + n * h x := by funext x; ring
  have := h0 (fun x => max (g x) (-n : ℝ) + n) ((hg.max measurable_const).add_const _)
    (fun x y hxy => add_le_add (max_le_max (hgm hxy) le_rfl) le_rfl)
    (fun x => by
      have := le_max_right (g x) (-n : ℝ)
      change (0 : ℝ) ≤ _; linarith)
    (j1.add (integrable_const _)) (by rw [j3]; exact j2.add (h2.const_mul _))
  rw [j3, integral_add j1 (integrable_const _), integral_add j2 (h2.const_mul _),
    integral_const_mul] at this
  simp only [integral_const, smul_eq_mul] at this
  linarith

end Real

end

end SGF
