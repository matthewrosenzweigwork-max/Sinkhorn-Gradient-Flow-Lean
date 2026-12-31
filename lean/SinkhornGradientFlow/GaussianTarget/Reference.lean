module
public import SinkhornGradientFlow.GaussianTarget.RowDensity
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.DefsB.Rest1
public import Mathlib.Probability.Kernel.Invariance
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # The Gaussian reference plan

(rho) and (gausskernel) of the manuscript (lines 3828-3882): the coefficients `ρ_i`, `a_i`, the transition
`P(x,·) = N(Γx, εΓ)`, the function `f_γ`, the density of `P(x,·)` with respect to `γ = N(0, diag β)`, and
`π_{γ,γ} = γ(dx) P(x,dy)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ}

/-- `a = ρ + ρ⁻¹` -/
def aCoeff (ρ : ℝ) : ℝ := ρ + ρ⁻¹

/-- `P(x,·) = N(Γx, εΓ)` with `Γ = diag ρ` -/
def gaussRow (ε : Coeff) (ρ : Fin d → ℝ) (x : E d) : Measure (E d) :=
  multivariateGaussian (scalePoint ρ x) (Matrix.diagonal fun i => ε.1 * ρ i)

/-- `f_γ(x) = x·Γx/2 + (ε/4) ∑ log(1 - ρ_i²)` -/
def gaussPot (ε : Coeff) (ρ : Fin d → ℝ) (x : E d) : ℝ :=
  (∑ i, ρ i * x i ^ 2) / 2 + ε.1 / 4 * ∑ i, Real.log (1 - ρ i ^ 2)

namespace IsCorrelation
variable {ε : Coeff} {b b' r r' : ℝ}

theorem pos (h : IsCorrelation ε b r) : 0 < r := h.1

theorem lt_one (h : IsCorrelation ε b r) : r < 1 := h.2.1

theorem eq (h : IsCorrelation ε b r) : b * (1 - r ^ 2) = ε.1 * r := h.2.2

theorem sq_lt_one (h : IsCorrelation ε b r) : r ^ 2 < 1 := by nlinarith [h.pos, h.lt_one]

theorem var_pos (h : IsCorrelation ε b r) : 0 < b :=
  pos_of_mul_pos_left (h.eq ▸ mul_pos ε.2 h.pos) (by linarith [h.sq_lt_one])

/-- `ρ⁻¹ - ρ = ε/β` -/
theorem inv_sub (h : IsCorrelation ε b r) : r⁻¹ - r = ε.1 / b := by
  have := h.pos; have := h.var_pos; have := h.eq
  field_simp; linarith

/-- `ρ` increases with `β` -/
theorem le_iff (h : IsCorrelation ε b r) (h' : IsCorrelation ε b' r') : r ≤ r' ↔ b ≤ b' := by
  have hε := ε.2
  have h1 := h.inv_sub
  have h2 := h'.inv_sub
  have h3 : ε.1 / b' ≤ ε.1 / b ↔ b ≤ b' := div_le_div_iff_of_pos_left hε h'.var_pos h.var_pos
  rw [← h3, ← h1, ← h2]
  constructor
  · intro hr
    have := inv_anti₀ h.pos hr
    linarith
  · intro hr
    by_contra! hlt
    have := inv_strictAnti₀ h'.pos hlt
    linarith

end IsCorrelation

/-- (rho) determines `ρ` -/
theorem existsUnique_isCorrelation (ε : Coeff) {b : ℝ} (hb : 0 < b) : ∃! r, IsCorrelation ε b r := by
  have hε := ε.2
  have hcont : ContinuousOn (fun r : ℝ => ε.1 * r - b * (1 - r ^ 2)) (Icc 0 1) := by fun_prop
  obtain ⟨r, hr, h0⟩ := intermediate_value_Ioo zero_le_one hcont
    (show (0 : ℝ) ∈ Ioo _ _ by constructor <;> simp <;> assumption)
  have h : IsCorrelation ε b r := ⟨hr.1, hr.2, by simp only at h0; linarith⟩
  exact ⟨r, h, fun r' h' => le_antisymm ((h'.le_iff h).2 le_rfl) ((h.le_iff h').2 le_rfl)⟩

variable {ε : Coeff} {β ρ : Fin d → ℝ}

theorem measurable_gaussPot : Measurable (gaussPot ε ρ : E d → ℝ) := by unfold gaussPot; fun_prop

/-- the second expression in (gausskernel) -/
theorem gaussRowDensity_eq_exp (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x y : E d) :
    gaussRowDensity β ρ x y = Real.exp ((⟪x, y⟫ - gaussPot ε ρ x - gaussPot ε ρ y) / ε.1) := by
  have hε := ε.2
  rw [gaussRowDensity, gaussPot, gaussPot, PiLp.inner_apply]
  congr 1
  have h (i) : lineExponent (β i) (ρ i) (x i) (y i) = (⟪x i, y i⟫ - ρ i * x i ^ 2 / 2 - ρ i * y i ^ 2 / 2 -
      ε.1 / 2 * Real.log (1 - ρ i ^ 2)) / ε.1 := by
    have := (hρ i).pos
    rw [lineExponent, mul_assoc 2 (β i), (hρ i).eq]
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- the first expression in (gausskernel) -/
theorem gaussRowDensity_eq_prod (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x y : E d) :
    gaussRowDensity β ρ x y = ∏ i, 1 / √(1 - ρ i ^ 2) *
      Real.exp (-(y i - ρ i * x i) ^ 2 / (2 * ε.1 * ρ i) + y i ^ 2 / (2 * β i)) := by
  have hε := ε.2
  rw [gaussRowDensity, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := (hρ i).pos
  have h2 := (hρ i).var_pos
  have h3 := (hρ i).eq
  have h4 : 0 < 1 - ρ i ^ 2 := by linarith [(hρ i).sq_lt_one]
  rw [lineExponent, sub_eq_add_neg (_ / _) (_ / 2), Real.exp_add, exp_half_log h4, mul_comm, one_div]
  congr 2
  rw [mul_assoc 2 ε.1, ← h3]
  field_simp
  ring

theorem gaussRow_eq (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x : E d) : gaussRow ε ρ x =
    multivariateGaussian (scalePoint ρ x) (Matrix.diagonal fun i => β i * (1 - ρ i ^ 2)) := by
  rw [gaussRow]; congr 2; funext i; rw [(hρ i).eq]

/-- **(gausskernel)**: the density of `P(x,·)` with respect to `γ` -/
theorem gausskernel (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x : E d) :
    gaussRow ε ρ x = (multivariateGaussian 0 (Matrix.diagonal β)).withDensity fun y =>
      ENNReal.ofReal (Real.exp ((⟪x, y⟫ - gaussPot ε ρ x - gaussPot ε ρ y) / ε.1)) := by
  rw [gaussRow_eq hρ, gaussRow_eq_withDensity (fun i => (hρ i).var_pos) fun i => (hρ i).sq_lt_one]
  simp only [gaussRowDensity_eq_exp hρ]

instance (x : E d) : IsProbabilityMeasure (gaussRow ε ρ x) := by unfold gaussRow; infer_instance

/-- `P` as a Markov kernel -/
def gaussRowKernel (ε : Coeff) (ρ : Fin d → ℝ) : Kernel (E d) (E d) :=
  ⟨gaussRow ε ρ, by
    have h : Measurable fun x : E d => (scalePoint ρ x, Matrix.diagonal fun i => ε.1 * ρ i) := by
      unfold scalePoint; fun_prop
    exact measurable_multivariateGaussian.comp h⟩

theorem gaussRowKernel_apply (x : E d) : gaussRowKernel ε ρ x = gaussRow ε ρ x := rfl

instance : IsMarkovKernel (gaussRowKernel ε ρ) := ⟨fun x => by rw [gaussRowKernel_apply]; infer_instance⟩

section plan
variable {γ : PTwo (E d)}

/-- `γ(dx) P(x,dy)` has the density (gausskernel) with respect to `γ ⊗ γ` -/
theorem compProd_gaussRowKernel (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (q : PTwo (E d)) :
    q.meas ⊗ₘ gaussRowKernel ε ρ = (q.meas.prod γ.meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - gaussPot ε ρ z.1 - gaussPot ε ρ z.2) / ε.1)) := by
  have hm : Measurable fun z : E d × E d =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - gaussPot ε ρ z.1 - gaussPot ε ρ z.2) / ε.1)) := by
    unfold gaussPot; fun_prop
  ext s hs
  rw [withDensity_apply _ hs, Measure.compProd_apply hs, ← lintegral_indicator hs,
    lintegral_prod _ (hm.indicator hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [gaussRowKernel_apply, gausskernel hρ, ← hγ, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

/-- `f_γ` is a symmetric self potential of `γ` -/
theorem isDualPair_gaussPot (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) : IsDualPair ε γ γ (gaussPot ε ρ) (gaussPot ε ρ) := by
  have h1 : (γ.meas ⊗ₘ gaussRowKernel ε ρ).map Prod.fst = γ.meas := Measure.fst_compProd _ _
  refine ⟨measurable_gaussPot, measurable_gaussPot, ?_⟩
  rw [← compProd_gaussRowKernel hγ hρ]
  refine ⟨h1, ?_⟩
  -- the density is symmetric
  refine Eq.trans ?_ h1
  rw [compProd_gaussRowKernel hγ hρ]
  ext s hs
  rw [Measure.snd_apply hs, Measure.map_apply measurable_fst hs,
    withDensity_apply _ (measurable_snd hs), withDensity_apply _ (measurable_fst hs)]
  have hsw := (Measure.measurePreserving_swap (μ := γ.meas) (ν := γ.meas))
  rw [← hsw.setLIntegral_comp_preimage (measurable_fst hs) (by unfold gaussPot; fun_prop)]
  refine setLIntegral_congr_fun (measurable_snd hs) fun z _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [real_inner_comm, sub_right_comm]

/-- `π_{γ,γ} = γ(dx) P(x,dy)` -/
theorem optimalPlan_gaussian (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) : optimalPlan ε γ γ = γ.meas ⊗ₘ gaussRowKernel ε ρ := by
  rw [compProd_gaussRowKernel hγ hρ]; exact (isDualPair_gaussPot hγ hρ).optimalPlan_eq

/-- `P` is reversible with respect to `γ` -/
theorem isReversible_gaussRowKernel (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) : (gaussRowKernel ε ρ).IsReversible γ.meas := by
  have h (A B : Set (E d)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in A, gaussRowKernel ε ρ x B ∂γ.meas = ∫⁻ z in A ×ˢ B, ENNReal.ofReal
        (Real.exp ((⟪z.1, z.2⟫ - gaussPot ε ρ z.1 - gaussPot ε ρ z.2) / ε.1)) ∂γ.meas.prod γ.meas := by
    rw [← withDensity_apply _ (hA.prod hB), ← compProd_gaussRowKernel hγ hρ, Measure.compProd_apply_prod hA hB]
  intro A B hA hB
  rw [h A B hA hB, h B A hB hA]
  have hsw := (Measure.measurePreserving_swap (μ := γ.meas) (ν := γ.meas))
  rw [← hsw.setLIntegral_comp_preimage (hA.prod hB) (by unfold gaussPot; fun_prop), preimage_swap_prod]
  refine setLIntegral_congr_fun (hB.prod hA) fun z _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [real_inner_comm, sub_right_comm]

/-- `γ` is invariant under `P` -/
theorem invariant_gaussRowKernel (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β))
    (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) : (gaussRowKernel ε ρ).Invariant γ.meas :=
  (isReversible_gaussRowKernel hγ hρ).invariant

end plan
end SGF
