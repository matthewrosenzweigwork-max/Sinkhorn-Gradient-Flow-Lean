/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy
public import SinkhornGradientFlow.Functional.Port.GibbsPotential
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Convex.Continuous
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Displacement convexity of entropy and Talagrand's inequality for Gibbs laws (port)

Provenance: TauCeti main, commit `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`, files
`TauCeti/MeasureTheory/OptimalTransport/Wasserstein/InternalEnergy/Boltzmann.lean`,
`TauCeti/Probability/Distributions/Gibbs/Entropy.lean`,
`TauCeti/MeasureTheory/OptimalTransport/Wasserstein/PotentialEnergy.lean` (one theorem) and
`TauCeti/Probability/Distributions/Gibbs/Talagrand.lean`.
Changes: declarations moved to the namespace `SGF.Port`; imports adapted to the pinned v4.37.0.
-/

public section

open MeasureTheory InformationTheory Set Module TauCeti
open scoped ENNReal Gradient

namespace SGF.Port
open SGF.Port

section

/-- Boltzmann entropy against Haar measure is convex along interpolation from the identity
to a convex gradient. The endpoints may have infinite positive entropy. -/
theorem boltzmannEntropy_map_smul_add_smul_gradient_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [ρ.IsAddHaarMeasure] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) {μ : Measure E}
    [SigmaFinite μ] (hμ : μ ≪ ρ) (hμD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤})
    (h₀ : boltzmannEntropy ρ μ ≠ ⊥)
    (h₁ : boltzmannEntropy ρ (μ.map (∇ fun x => (f x).toReal)) ≠ ⊥) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    boltzmannEntropy ρ (μ.map fun x => (1 - t) • x + t • (∇ fun y => (f y).toReal) x) ≤
      ((1 - t : ℝ) : EReal) * boltzmannEntropy ρ μ +
        (t : EReal) * boltzmannEntropy ρ (μ.map (∇ fun x => (f x).toReal)) := by
  simp only [boltzmannEntropy_def] at h₀ h₁ ⊢
  let d := finrank ℝ E
  have heq : (fun s : ℝ ↦ s ^ d * ((s ^ d)⁻¹ * Real.log (s ^ d)⁻¹)) =
      fun s ↦ (d : ℝ) * -Real.log s := by
    funext s
    by_cases h : s ^ d = 0
    · rw [h, zero_mul, mul_neg, ← Real.log_pow, h, Real.log_zero, neg_zero]
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul, Real.log_inv, Real.log_pow, mul_neg]
  refine internalEnergy_map_smul_add_smul_gradient_le ρ (by simp) ?_ ?_ hf hbot hμ hμD h₀ h₁ ht
  · rw [heq]
    exact strictConcaveOn_log_Ioi.concaveOn.neg.smul (Nat.cast_nonneg d)
  · rw [heq]
    exact fun x hx y _ hxy ↦ mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log hx hxy)) (Nat.cast_nonneg d)

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {κ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]

/-- Finite relative entropy for a nonzero law forces the Gibbs normalizer to be finite. -/
theorem integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top
    {X : Type*} [MeasureSpace X] {V : X → ℝ} {ν : Measure X} [NeZero ν]
    (hν : klDiv ν (gibbsMeasure V) ≠ ∞) : Integrable fun x ↦ Real.exp (-V x) := by
  by_contra hZ
  exact hν (by rw [gibbsMeasure_of_not_integrable hZ, klDiv_zero_right])

/-- Finite entropy and a second moment control the potential itself for either sign of the
convexity modulus, even when the potential grows faster than any polynomial. -/
theorem StrongConvexOn.integrable_of_hasFiniteMoment_of_klDiv_gibbsMeasure_ne_top
    (hV : StrongConvexOn univ κ V) (h₂ : HasFiniteMoment 2 ν)
    (hν : klDiv ν (gibbsMeasure V) ≠ ∞) : Integrable V ν := by
  have hZ := integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top hν
  have := SGF.Port.isProbabilityMeasure_gibbsMeasure hZ
  -- Subtract a radial function whose negative exponential is integrable against Haar measure.
  have he : Integrable (fun x ↦ Real.exp (V x - ‖x‖)) (gibbsMeasure V) := by
    rw [integrable_gibbsMeasure_iff hZ]
    refine (integrable_exp_neg_mul_norm volume one_pos).congr (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, ← Real.exp_add, one_mul]
    congr 1
    ring
  have hp : Integrable (fun x ↦ max (V x - ‖x‖) 0) ν := by
    apply integrable_of_integrable_exp_of_klDiv_ne_top (.of_forall fun x ↦ le_max_right _ _) _ hν
    exact (he.sup (integrable_const (Real.exp 0))).congr (.of_forall fun x ↦
      Real.exp_monotone.map_max.symm)
  obtain ⟨a, ha⟩ := hV.exists_add_mul_sq_norm_le (c := κ / 2 - 1) (by linarith)
  have hs := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 h₂.memLp_id
  have hn : Integrable (fun x ↦ ‖x‖) ν := (h₂.memLp_id.integrable (by norm_num)).norm
  refine integrable_of_le_of_le (continuousOn_univ.1
    (hV.continuousOn isOpen_univ)).aestronglyMeasurable (.of_forall ha) (.of_forall fun x ↦ ?_)
    ((integrable_const a).add (hs.const_mul (κ / 2 - 1))) (hp.add hn)
  simp only [Pi.add_apply]
  exact sub_le_iff_le_add.mp (le_max_left _ _)

/-- Finite entropy relative to a strongly convex Gibbs law implies a finite second moment. -/
theorem StrongConvexOn.hasFiniteMoment_two_of_klDiv_gibbsMeasure_ne_top
    (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) (hν : klDiv ν (gibbsMeasure V) ≠ ∞) :
    HasFiniteMoment 2 ν := by
  have := hV.isProbabilityMeasure_gibbsMeasure hκ
  have hc : 0 < κ / 4 := by positivity
  have hi := integrable_of_integrable_exp_of_klDiv_ne_top
    (.of_forall fun x ↦ mul_nonneg hc.le (sq_nonneg ‖x‖))
    (hV.integrable_exp_mul_sq_norm_gibbsMeasure (by linarith)) hν
  exact hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm
    aestronglyMeasurable_id).2 ((integrable_smul_iff hc.ne' (fun x : E ↦ ‖x‖ ^ 2)).1 hi))

variable {X : Type*} [MeasureSpace X] {W : X → ℝ} {ρ : Measure X} [IsProbabilityMeasure ρ]

/-- Relative entropy against a Gibbs law splits into Boltzmann entropy, potential energy and
the log normalizer. This holds also for infinite relative entropy. -/
theorem klDiv_gibbsMeasure_eq_boltzmannEntropy_add [NeZero (volume : Measure X)]
    (hZ : Integrable fun x ↦ Real.exp (-W x)) (hi : Integrable W ρ) :
    (klDiv ρ (gibbsMeasure W) : EReal) =
      boltzmannEntropy volume ρ +
        (((∫ x, W x ∂ρ) + Real.log (∫ x, Real.exp (-W x)) : ℝ) : EReal) := by
  rw [gibbsMeasure_def, klDiv_tilted_eq_boltzmannEntropy hZ hi.neg, probReal_univ, one_mul]
  rw [← EReal.coe_one, EReal.add_sub_cancel_right, integral_neg, EReal.coe_neg,
    sub_eq_add_neg, neg_neg,
    add_assoc, EReal.coe_add]

/-- Recover the Boltzmann entropy from the real relative entropy at a finite-entropy law. -/
theorem boltzmannEntropy_eq_toReal_klDiv_gibbsMeasure_sub (hi : Integrable W ρ)
    (hk : klDiv ρ (gibbsMeasure W) ≠ ∞) :
    boltzmannEntropy volume ρ =
      ((klDiv ρ (gibbsMeasure W)).toReal - ((∫ x, W x ∂ρ) + Real.log (∫ x, Real.exp (-W x))) :
        ℝ) := by
  have hac := (klDiv_ne_top_iff.1 hk).1.trans (gibbsMeasure_absolutelyContinuous W)
  have : NeZero (volume : Measure X) := ⟨fun h ↦
    NeZero.ne ρ (Measure.absolutelyContinuous_zero_iff.mp (h ▸ hac))⟩
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hk,
    klDiv_gibbsMeasure_eq_boltzmannEntropy_add
      (integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top hk) hi,
    EReal.add_sub_cancel_right]

end

section

/-- Along any coupling of finite measures with finite second moments, a strongly convex potential
integrable at both endpoints stays integrable and satisfies the displacement bound for its
integral. The modulus may have either sign. -/
theorem StrongConvexOn.integrable_and_integral_map_smul_add_smul_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {V : E → ℝ} {κ : ℝ} {μ ν : Measure E}
    [IsFiniteMeasure μ]
    (hV : StrongConvexOn univ κ V) (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    (hi : Integrable V μ) (hj : Integrable V ν) {π : Measure (E × E)} (hπ : IsCoupling π μ ν)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let ρ := π.map fun z ↦ (1 - t) • z.1 + t • z.2
    Integrable V ρ ∧ (∫ x, V x ∂ρ) ≤
      (1 - t) * (∫ x, V x ∂μ) + t * (∫ x, V x ∂ν) -
        κ / 2 * t * (1 - t) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  intro ρ
  have hm := (continuousOn_univ.1 (hV.continuousOn isOpen_univ)).measurable
  have := hπ.isFiniteMeasure
  have h₀ : HasFiniteMoment 2 π.fst := hπ.fst_eq ▸ hμ
  have h₁ : HasFiniteMoment 2 π.snd := hπ.snd_eq ▸ hν
  have hd := integrable_norm_sub_sq_of_hasFiniteMoment h₀ h₁
  have hu := hV.potentialEnergy_map_le hm
    (by rw [hπ.fst_eq, potentialEnergy_of_integrable hi]; simp)
    (by rw [hπ.snd_eq, potentialEnergy_of_integrable hj]; simp) hd ht
  rw [hπ.fst_eq, hπ.snd_eq, potentialEnergy_of_integrable hi,
    potentialEnergy_of_integrable hj] at hu
  simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub] at hu
  have hmap : AEMeasurable (fun z ↦ (1 - t) • z.1 + t • z.2) π := by fun_prop
  have hρ : HasFiniteMoment 2 ρ := by
    refine hasFiniteMoment_iff_memLp_id.2 ((memLp_map_measure_iff
      aestronglyMeasurable_id hmap).2 ?_)
    exact ((memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable h₀).const_smul (1 - t)).add
      ((memLp_of_hasFiniteMoment_map measurable_snd.aemeasurable h₁).const_smul t)
  obtain ⟨a, ha⟩ := hV.exists_add_mul_sq_norm_le (c := κ / 2 - 1) (by linarith)
  have hl := potentialEnergy_ne_bot_of_hasFiniteMoment hρ (V := V) (A := -a)
    (B := -(κ / 2 - 1)) (fun x ↦ by linarith [ha x])
  have hiρ := (integrable_iff_potentialEnergy_ne_top_and_ne_bot
    (μ := ρ) hm.aestronglyMeasurable).2 ⟨(hu.trans_lt (EReal.coe_lt_top _)).ne, hl⟩
  exact ⟨hiρ, EReal.coe_le_coe_iff.mp ((potentialEnergy_of_integrable hiρ).symm.le.trans hu)⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {κ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]

variable {μ : Measure E} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] in
/-- Displacement convexity of relative entropy against a Gibbs law along a convex gradient.
The modulus may have either sign. The remainder uses the actual squared displacement of the
graph plan, so an optimal map gives the squared Wasserstein distance. -/
theorem StrongConvexOn.klDiv_map_smul_add_smul_gradient_gibbsMeasure_le
    (hV : StrongConvexOn univ κ V)
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    (hk : klDiv μ (gibbsMeasure V) ≠ ∞) (hl : klDiv ν (gibbsMeasure V) ≠ ∞)
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤})
    (hT : ProbabilityTheory.HasLaw (∇ fun x ↦ (f x).toReal) ν μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let T := ∇ fun x ↦ (f x).toReal
    (klDiv (μ.map fun x ↦ (1 - t) • x + t • T x) (gibbsMeasure V) : EReal) ≤
      ((1 - t) * (klDiv μ (gibbsMeasure V)).toReal + t * (klDiv ν (gibbsMeasure V)).toReal -
        κ / 2 * t * (1 - t) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂graphPlan T μ : ℝ) := by
  intro T
  have := hT.isProbabilityMeasure_iff.mp inferInstance
  have hZ := integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top hk
  have hi := hV.integrable_of_hasFiniteMoment_of_klDiv_gibbsMeasure_ne_top hμ hk
  have hj := hV.integrable_of_hasFiniteMoment_of_klDiv_gibbsMeasure_ne_top hν hl
  have hmap : AEMeasurable (fun x ↦ (1 - t) • x + t • T x) μ :=
    (aemeasurable_id.const_smul _).add (hT.aemeasurable.const_smul _)
  have := (Measure.isProbabilityMeasure_map_iff hmap).2 inferInstance
  have h₀ := boltzmannEntropy_eq_toReal_klDiv_gibbsMeasure_sub hi hk
  have h₁ := boltzmannEntropy_eq_toReal_klDiv_gibbsMeasure_sub hj hl
  have hac := (klDiv_ne_top_iff.1 hk).1.trans (gibbsMeasure_absolutelyContinuous V)
  have hb := boltzmannEntropy_map_smul_add_smul_gradient_le volume
    hf hbot hac hD
    (by rw [h₀]; exact EReal.coe_ne_bot _)
    (by rw [hT.map_eq, h₁]; exact EReal.coe_ne_bot _) ht
  rw [hT.map_eq, h₀, h₁] at hb
  have hp := hV.integrable_and_integral_map_smul_add_smul_le hμ hν hi hj
    (isCoupling_graphPlan hT) ht
  rw [map_graphPlan hT.aemeasurable (by fun_prop)] at hp
  obtain ⟨hρ, hu⟩ := hp
  rw [klDiv_gibbsMeasure_eq_boltzmannEntropy_add hZ hρ]
  refine (add_le_add_left hb _).trans ?_
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [hu]

/-- **Talagrand's transport inequality** for a strongly convex Gibbs law
(Gozlan and Léonard, *Transport inequalities. A survey*, Corollary 7.2).
No differentiability of the potential or moment hypothesis on the comparison law is needed. -/
theorem wassersteinEDist_sq_le_klDiv_gibbsMeasure (hκ : 0 < κ) (hV : StrongConvexOn univ κ V)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν (gibbsMeasure V) ^ 2 ≤
      ENNReal.ofReal (2 / κ) * klDiv ν (gibbsMeasure V) := by
  by_cases hk : klDiv ν (gibbsMeasure V) = ∞
  · rw [hk, ENNReal.mul_top (by positivity)]
    exact le_top
  have := hV.isProbabilityMeasure_gibbsMeasure hκ
  have hself : klDiv (gibbsMeasure V) (gibbsMeasure V) ≠ ∞ := by simp
  have hμ := hV.hasFiniteMoment_two_of_klDiv_gibbsMeasure_ne_top hκ hself
  have hν := hV.hasFiniteMoment_two_of_klDiv_gibbsMeasure_ne_top hκ hk
  let M : WassersteinSpace 2 E := WassersteinSpace.mk ⟨gibbsMeasure V, inferInstance⟩ hμ
  let N : WassersteinSpace 2 E := WassersteinSpace.mk ⟨ν, inferInstance⟩ hν
  have hM : ((M : ProbabilityMeasure E) : Measure E) = gibbsMeasure V :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  have hN : ((N : ProbabilityMeasure E) : Measure E) = ν :=
    congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  -- Use the same laws for Brenier’s theorem and the metric cost identity.
  have hfin := transportCost_norm_sub_sq_div_two_ne_top M N
  simp only [hM, hN] at hfin
  obtain ⟨f, hf, -, hb, hd, hT, hπ, -⟩ := exists_isKantorovichOptimalTransportMap_gradient
    (gibbsMeasure_absolutelyContinuous V) hfin
  have ho := isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two ((hπ _).2 rfl)
  have hc := WassersteinSpace.dist_sq_eq_integral (ν₀ := M) (ν₁ := N) (π := graphPlan
    (∇ fun x ↦ (f x).toReal) (gibbsMeasure V)) (by
      simpa only [hM, hN] using ho)
  have he := WassersteinSpace.edist_def M N
  rw [edist_dist] at he
  simp only [hM, hN] at he
  rw [wassersteinEDist_comm measurable_edist, ← he, ← ENNReal.ofReal_pow dist_nonneg,
    ← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  suffices κ / 2 * dist M N ^ 2 ≤ (klDiv ν (gibbsMeasure V)).toReal by linarith only [this]
  rw [hc, ← zero_add (κ / 2 * _)]
  apply add_le_of_le_affine_sub
  intro t ht
  have hu := hV.klDiv_map_smul_add_smul_gradient_gibbsMeasure_le
    hμ hν hself hk hf hb
    (hd.mono fun _ hx ↦ mem_interior_iff_mem_nhds.mpr hx.1) hT.toHasLaw (Ioo_subset_Icc_self ht)
  have hp := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hu)
  simp only [klDiv_self, ENNReal.toReal_zero] at hp
  linarith only [hp]

end

end SGF.Port
