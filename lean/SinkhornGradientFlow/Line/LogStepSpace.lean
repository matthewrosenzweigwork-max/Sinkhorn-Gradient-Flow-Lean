module
public import Mathlib
public import SinkhornGradientFlow.Line.NecessaryLog
public import SinkhornGradientFlow.Plans.Payoff
public import SinkhornGradientFlow.Plans.SelfFactor
public import TauCeti.MeasureTheory.Measure.Tilted
public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# N073b: the necessary logarithm in every dimension (manuscript lines 3629-3634)

The line is put into `V` by a linear isometry; dual pairs, the divergence and one step of the
particle iteration carry over, and `SGF.Line.log_step_bound` applies.
-/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace LineEmbed

variable (ι : ℝ →ₗᵢ[ℝ] V)

lemma memLp (q : PTwo ℝ) : MemLp (fun t => ι t) 2 q.meas :=
  ι.toContinuousLinearMap.comp_memLp' q.memLp_id

/-- the image of a law on the line -/
def push (q : PTwo ℝ) : PTwo V := lawOf ((memLp ι q).toLp _)

lemma push_meas (q : PTwo ℝ) : (push ι q).meas = q.meas.map ι := by
  unfold push
  rw [lawOf_meas]
  exact Measure.map_congr (memLp ι q).coeFn_toLp

lemma integral_push (q : PTwo ℝ) (h : V → ℝ) (hh : Measurable h) :
    ∫ y, h y ∂(push ι q).meas = ∫ t, h (ι t) ∂q.meas := by
  rw [push_meas, integral_map ι.continuous.measurable.aemeasurable hh.aestronglyMeasurable]

/-- the coordinate along the line -/
def coord : V →L[ℝ] ℝ := innerSL ℝ (ι 1)

lemma coord_apply (t : ℝ) : coord ι (ι t) = t := by
  rw [coord, innerSL_apply_apply, ι.inner_map_map]
  simp

lemma isDualPair_push {ε : Coeff} {q ν : PTwo ℝ} {f g : ℝ → ℝ} (h : IsDualPair ε q ν f g) :
    IsDualPair ε (push ι q) (push ι ν) (fun x => f (coord ι x)) (fun y => g (coord ι y)) := by
  have hι : Measurable ι := ι.continuous.measurable
  have hc : Measurable (coord ι) := (coord ι).continuous.measurable
  have hf := h.measurable_left
  have hg := h.measurable_right
  refine ⟨hf.comp hc, hg.comp hc, ?_⟩
  have e : ((push ι q).meas.prod (push ι ν).meas).withDensity (fun z => ENNReal.ofReal (Real.exp
      ((⟪z.1, z.2⟫ - f (coord ι z.1) - g (coord ι z.2)) / ε.1))) =
      ((q.meas.prod ν.meas).withDensity fun z => ENNReal.ofReal (Real.exp
        ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1))).map (Prod.map ι ι) := by
    rw [push_meas, push_meas, Measure.map_prod_map _ _ hι hι,
      ← Measure.map_withDensity_comp (hι.prodMap hι).aemeasurable
        (by fun_prop : Measurable _).aemeasurable]
    congr 2
    funext z
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, coord_apply, ι.inner_map_map]
  rw [e, push_meas, push_meas]
  exact h.isCoupling.map hι hι

lemma payoff_push (ε : Coeff) (q ν : PTwo ℝ) :
    payoff ε (push ι q) (push ι ν) = payoff ε q ν := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have hf := h.measurable_left
  have hg := h.measurable_right
  have hc : Measurable (coord ι) := (coord ι).continuous.measurable
  rw [(payoff_spec ε _ _).1 _ _ (isDualPair_push ι h), (payoff_spec ε q ν).1 f g h,
    integral_push ι q (fun x => f (coord ι x)) (hf.comp hc),
    integral_push ι ν (fun y => g (coord ι y)) (hg.comp hc)]
  simp only [coord_apply]

lemma sinkhornDiv_push (ε : Coeff) (q ν : PTwo ℝ) :
    sinkhornDiv ε (push ι q) (push ι ν) = sinkhornDiv ε q ν := by
  rw [sinkhornDiv_eq_payoff, sinkhornDiv_eq_payoff, payoff_push, payoff_push, payoff_push]

lemma condMean_push (ε : Coeff) (q ν : PTwo ℝ) (t : ℝ) :
    condMean ε (push ι q) (push ι ν) (ι t) = ι (condMean ε q ν t) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have hι : Measurable ι := ι.continuous.measurable
  have hg := h.measurable_right
  have hc : Measurable (coord ι) := (coord ι).continuous.measurable
  have row : rowLaw ε (push ι ν) (fun y => g (coord ι y)) (ι t)
      = (rowLaw ε ν g t).map ι := by
    rw [rowLaw, rowLaw, push_meas, ← Measure.map_tilted _ hι (by fun_prop)]
    congr 2
    funext s
    simp only [Function.comp_apply, coord_apply, ι.inner_map_map]
  rw [(isDualPair_push ι h).condMean_eq, h.condMean_eq, row,
    integral_map hι.aemeasurable (by fun_prop)]
  exact ι.integral_comp_comm _

lemma velocity_push (ε : Coeff) (q p : PTwo ℝ) (t : ℝ) :
    velocity ε (push ι q) (push ι p) (ι t) = ι (velocity ε q p t) := by
  rw [velocity, velocity, condMean_push, condMean_push, map_sub]

lemma empirical_push {N : ℕ} [NeZero N] (X : Fin N → ℝ) :
    empirical (fun i => ι (X i)) = push ι (empirical X) := by
  refine PTwo.ext_meas ?_
  have hι : Measurable ι := ι.continuous.measurable
  have e : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      [MeasurableSpace W] [BorelSpace W] (Y : Fin N → W),
      (empirical Y).meas = empiricalMeasure Y := fun Y => PTwo.meas_mk _ _
  rw [push_meas, e, e]
  unfold empiricalMeasure
  rw [Measure.map_smul _ hι.aemeasurable]
  congr 1
  rw [Measure.map_finset_sum (s := Finset.univ) (m := fun i => Measure.dirac (X i)) hι.aemeasurable]
  exact Finset.sum_congr rfl fun i _ => (Measure.map_dirac' hι _).symm

lemma particleStep_push (ε : Coeff) (ν : PTwo ℝ) (h : ℝ) {N : ℕ} [NeZero N] (X : Fin N → ℝ) :
    particleStep ε (push ι ν) h (fun i => ι (X i))
      = fun i => ι (particleStep ε ν h X i) := by
  funext i
  unfold particleStep
  rw [empirical_push, velocity_push, map_add, map_smul]

lemma finite_support_push {ν : PTwo ℝ} (hν : ν.meas.support.Finite) :
    (push ι ν).meas.support.Finite := by
  refine (hν.image ι).subset (Measure.support_subset_of_isClosed (hν.image ι).isClosed ?_)
  rw [mem_ae_iff, push_meas, Measure.map_apply ι.continuous.measurable
    (hν.image ι).isClosed.measurableSet.compl, preimage_compl,
    preimage_image_eq _ ι.injective]
  exact Measure.measure_compl_support

end LineEmbed

open LineEmbed in
theorem log_step_bound_space [Nontrivial V] (ε : Coeff) (c : ℕ → ℝ)
    (hc : ∀ (N : ℕ) [NeZero N] (X : Fin N → V) (ν : PTwo V), ν.meas.support.Finite →
      sinkhornDiv ε (empirical (particleStep ε ν (c N) X)) ν ≤ sinkhornDiv ε (empirical X) ν) :
    limsup (fun N : ℕ => ((c N * Real.log N : ℝ) : EReal)) atTop ≤ 6 := by
  obtain ⟨e, he⟩ := exists_norm_eq V (zero_le_one' ℝ)
  set ι : ℝ →ₗᵢ[ℝ] V := LinearIsometry.toSpanSingleton ℝ V he with hι
  refine SGF.Line.log_step_bound ε c fun N _ X ν hν => ?_
  have h := hc N (fun i => ι (X i)) (push ι ν) (finite_support_push ι hν)
  rwa [particleStep_push, empirical_push, empirical_push, sinkhornDiv_push,
    sinkhornDiv_push] at h

end SGF
