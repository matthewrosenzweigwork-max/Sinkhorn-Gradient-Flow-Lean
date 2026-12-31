/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Convex.Approximation
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Function.LowerBound
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gibbs laws of strongly convex potentials (port)

Provenance: TauCeti main, commit `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`, files
`TauCeti/Analysis/Convex/Continuous.lean` and `TauCeti/Analysis/Convex/Function/LowerBound.lean`
(one theorem each), `TauCeti/MeasureTheory/Integral/Exp/StrongConvex.lean` and
`TauCeti/Probability/Distributions/Gibbs/Potential.lean`.
Changes: declarations moved to the namespace `SGF.Port`; imports adapted to the pinned v4.37.0.
-/

public section

open MeasureTheory Set TauCeti
open scoped Nat

namespace SGF.Port
open SGF.Port

section

/-- A function that is `m`-strongly convex on an open subset of a finite-dimensional real inner
product space is continuous there, for a modulus `m` of either sign. -/
theorem StrongConvexOn.continuousOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {m : ℝ} {f : E → ℝ} (hf : StrongConvexOn s m f)
    (hs : IsOpen s) : ContinuousOn f s := by
  have hg := (strongConvexOn_iff_convex.1 hf).continuousOn hs
  have hq : ContinuousOn (fun x : E ↦ m / 2 * ‖x‖ ^ 2) s := by fun_prop
  exact (hg.add hq).congr fun x _ ↦ by simp

end

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : F → ℝ} {m : ℝ}

/-- A function that is `m`-strongly convex on a finite-dimensional real inner product space grows
at least like `c ‖x‖ ^ 2` for every `c < m / 2`: some constant `a` has `a + c ‖x‖ ^ 2 ≤ g x` for
every `x`. The modulus `m` may have either sign. -/
theorem StrongConvexOn.exists_add_mul_sq_norm_le (hg : StrongConvexOn univ m g) {c : ℝ}
    (hc : c < m / 2) : ∃ a, ∀ x, a + c * ‖x‖ ^ 2 ≤ g x := by
  have hconv := strongConvexOn_iff_convex.1 hg
  obtain ⟨l, b, hl, -⟩ := hconv.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ 0) (sub_one_lt _)
    isClosed_univ (hconv.continuousOn isOpen_univ).lowerSemicontinuousOn
  refine ⟨b - (m / 2 - c)⁻¹ * (‖l‖ / 2) ^ 2, fun x ↦ ?_⟩
  have haff : l x + b ≤ g x - m / 2 * ‖x‖ ^ 2 := by simpa using hl ⟨x, mem_univ x⟩
  have hlx : -(‖l‖ * ‖x‖) ≤ l x := neg_le_of_abs_le (by simpa using l.le_opNorm x)
  -- `‖l‖ ‖x‖ ≤ δ ‖x‖ ^ 2 + δ⁻¹ (‖l‖ / 2) ^ 2` with `δ = m / 2 - c` absorbs the linear part.
  have hamgm := two_mul_le_add_mul_sq (a := ‖x‖) (b := ‖l‖ / 2) (sub_pos.2 hc)
  linarith

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : E → ℝ} {m c : ℝ}

namespace StrongConvexOn

/-- If `V` is `m`-strongly convex on a finite-dimensional real inner product space, then
`exp (c ‖x‖ ^ 2 - V x)` is integrable against every additive Haar measure for every `c < m / 2`.
The modulus `m` may have either sign. -/
theorem integrable_exp_mul_sq_norm_sub (hV : StrongConvexOn univ m V) (hc : c < m / 2)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    Integrable (fun x ↦ Real.exp (c * ‖x‖ ^ 2 - V x)) μ := by
  obtain ⟨a, ha⟩ := hV.exists_add_mul_sq_norm_le (c := c + (m / 2 - c) / 2) (by linarith)
  have hδ : 0 < (m / 2 - c) / 2 := by linarith
  have hVc : Continuous V := continuousOn_univ.1 (hV.continuousOn isOpen_univ)
  refine ((TauCeti.integrable_exp_neg_mul_norm μ one_pos).const_mul
    (Real.exp (((m / 2 - c) / 2)⁻¹ * (1 / 2) ^ 2 - a))).mono'
    (by fun_prop : Continuous fun x ↦ Real.exp (c * ‖x‖ ^ 2 - V x)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  -- `‖x‖ ≤ δ ‖x‖ ^ 2 + δ⁻¹ / 4` absorbs the linear decay into the quadratic margin `δ`.
  have hamgm := two_mul_le_add_mul_sq (a := ‖x‖) (b := 1 / 2) hδ
  have := ha x
  linarith

/-- If `V` is `m`-strongly convex on a finite-dimensional real inner product space with `m > 0`,
then `exp (-V)` is integrable against every additive Haar measure. -/
theorem integrable_exp_neg (hV : StrongConvexOn univ m V) (hm : 0 < m) (μ : Measure E)
    [μ.IsAddHaarMeasure] : Integrable (fun x ↦ Real.exp (-V x)) μ := by
  simpa using hV.integrable_exp_mul_sq_norm_sub (c := 0) (by linarith) μ

end StrongConvexOn

end

section

section MeasureSpace

variable {E : Type*} [MeasureSpace E] {V : E → ℝ}

/-- The Gibbs law of a potential `V`, with density `exp (-V) / ∫ exp (-V)` against `volume`:
Mathlib's exponential tilt `volume.tilted (-V)`. It is a probability measure when `volume` is
nonzero and `exp (-V)` is `volume`-integrable, and the zero measure when `exp (-V)` is not
integrable. -/
noncomputable def gibbsMeasure (V : E → ℝ) : Measure E :=
  (volume : Measure E).tilted fun x ↦ -V x

/-- The Gibbs law of `V` is the exponential tilt of `volume` by `-V`. -/
theorem gibbsMeasure_def (V : E → ℝ) :
    gibbsMeasure V = (volume : Measure E).tilted fun x ↦ -V x := (rfl)

/-- The Gibbs law of a potential whose `exp (-V)` is not integrable is the zero measure. -/
@[simp]
theorem gibbsMeasure_of_not_integrable (hV : ¬Integrable fun x ↦ Real.exp (-V x)) :
    gibbsMeasure V = 0 :=
  tilted_of_not_integrable hV

/-- When `volume` is nonzero, the Gibbs law of a potential `V` with `volume`-integrable
`exp (-V)` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure [NeZero (volume : Measure E)]
    (hV : Integrable fun x ↦ Real.exp (-V x)) : IsProbabilityMeasure (gibbsMeasure V) :=
  isProbabilityMeasure_tilted hV

/-- A Gibbs law is either the zero measure or a probability measure. -/
instance : IsZeroOrProbabilityMeasure (gibbsMeasure V) := by
  rw [gibbsMeasure_def]
  infer_instance

/-- A Gibbs law is absolutely continuous with respect to the reference measure `volume`. -/
theorem gibbsMeasure_absolutelyContinuous (V : E → ℝ) : gibbsMeasure V ≪ volume :=
  tilted_absolutelyContinuous _ _

/-- The Gibbs law of a set `s` is the integral over `s` of the density `exp (-V) / ∫ exp (-V)`. -/
theorem gibbsMeasure_apply [SFinite (volume : Measure E)] (V : E → ℝ) (s : Set E) :
    gibbsMeasure V s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y)) :=
  tilted_apply _ _ _

/-- The Radon-Nikodym derivative of the Gibbs law of an a.e.-measurable potential `V` with respect
to `volume` is the density `exp (-V) / ∫ exp (-V)`. -/
theorem rnDeriv_gibbsMeasure [SigmaFinite (volume : Measure E)] (hV : AEMeasurable V) :
    (gibbsMeasure V).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y)) :=
  rnDeriv_tilted_left_self hV.neg

section integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrating against the Gibbs law of `V` is integrating against `volume` with the density
`exp (-V) / ∫ exp (-V)`. -/
theorem integral_gibbsMeasure (V : E → ℝ) (g : E → F) :
    ∫ x, g x ∂gibbsMeasure V = ∫ x, (Real.exp (-V x) / ∫ y, Real.exp (-V y)) • g x :=
  integral_tilted _ _

/-- When `exp (-V)` is integrable, a function is integrable against the Gibbs law of `V` if and
only if its product with `exp (-V)` is integrable against `volume`. -/
theorem integrable_gibbsMeasure_iff (hV : Integrable fun x ↦ Real.exp (-V x)) {g : E → F} :
    Integrable g (gibbsMeasure V) ↔ Integrable fun x ↦ Real.exp (-V x) • g x :=
  integrable_tilted_iff hV g

end integral

end MeasureSpace

namespace StrongConvexOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {V : E → ℝ} {m c : ℝ}

/-- The Gibbs law of an `m`-strongly convex potential with `m > 0` on a finite-dimensional real
inner product space is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure (hV : StrongConvexOn univ m V) (hm : 0 < m) :
    IsProbabilityMeasure (gibbsMeasure V) :=
  SGF.Port.isProbabilityMeasure_gibbsMeasure (hV.integrable_exp_neg hm volume)

/-- The Gibbs law of an `m`-strongly convex potential on a finite-dimensional real inner product
space integrates `exp (c ‖x‖ ^ 2)` for every `c < m / 2`. -/
theorem integrable_exp_mul_sq_norm_gibbsMeasure (hV : StrongConvexOn univ m V) (hc : c < m / 2) :
    Integrable (fun x ↦ Real.exp (c * ‖x‖ ^ 2)) (gibbsMeasure V) := by
  by_cases hZ : Integrable fun x ↦ Real.exp (-V x)
  · rw [integrable_gibbsMeasure_iff hZ]
    refine (hV.integrable_exp_mul_sq_norm_sub hc volume).congr (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, ← Real.exp_add, neg_add_eq_sub]
  · rw [gibbsMeasure_of_not_integrable hZ]
    exact integrable_zero_measure

/-- The Gibbs law of an `m`-strongly convex potential on a finite-dimensional real inner product
space integrates `(1 + ‖x‖) ^ n * exp (c ‖x‖ ^ 2)` for every `n : ℕ` and `c < m / 2`. -/
theorem integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure (hV : StrongConvexOn univ m V)
    (hc : c < m / 2) (n : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ n * Real.exp (c * ‖x‖ ^ 2)) (gibbsMeasure V) := by
  let c' : ℝ := (c + m / 2) / 2
  have hc' : c' < m / 2 := by dsimp [c']; linarith
  have hδ : 0 < c' - c := by dsimp [c']; linarith
  let M : ℝ := n ! / ((c' - c) / 2) ^ n * Real.exp (c' - c)
  refine ((hV.integrable_exp_mul_sq_norm_gibbsMeasure hc').const_mul M).mono'
    (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (c * ‖x‖ ^ 2) =
      Real.exp (-(c' - c) * ‖x‖ ^ 2) * Real.exp (c' * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + ‖x‖) ^ n * Real.exp (c * ‖x‖ ^ 2)
      = ((1 + ‖x‖) ^ n * Real.exp (-(c' - c) * ‖x‖ ^ 2)) * Real.exp (c' * ‖x‖ ^ 2) := by
        rw [hexp]; ring
    _ ≤ M * Real.exp (c' * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (one_add_pow_mul_exp_neg_mul_sq_le hδ n) (Real.exp_pos _).le

/-- The Gibbs law of an `m`-strongly convex potential with `m > 0` on a finite-dimensional real
inner product space has moments of every order: it integrates `‖x‖ ^ n` for every `n`. -/
theorem integrable_norm_pow_gibbsMeasure (hV : StrongConvexOn univ m V) (hm : 0 < m) (n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ n) (gibbsMeasure V) := by
  refine (hV.integrable_one_add_norm_pow_mul_exp_mul_sq_norm_gibbsMeasure (c := 0)
    (by positivity) n).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  simp only [zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg x) n)]
  exact pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) n

end StrongConvexOn

end

end SGF.Port
