module
public import SinkhornGradientFlow.Plans.OptimalPlan
public import SinkhornGradientFlow.Plans.Potentials
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-! # Dual pairs for the quadratic cost

Existence, integrability, optimality and uniqueness up to a constant of the potentials `f`, `g` in (gibbs) of the
manuscript (line 2430), for arbitrary marginals of finite second moment. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g f' g' : V → ℝ}

/-- the quadratic cost divided by the coefficient -/
theorem integrable_scaledCost (ε : Coeff) (q ν : PTwo V) :
    Integrable (fun z : V × V => ‖z.1 - z.2‖ ^ 2 / 2 / ε.1) (q.meas.prod ν.meas) :=
  (integrable_sq_sub_of_isCoupling (isCoupling_prod _ _)).div_const _

theorem dualDensity_eq (ε : Coeff) (f g : V → ℝ) (z : V × V) :
    (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 =
      (‖z.1‖ ^ 2 / 2 - f z.1) / ε.1 + (‖z.2‖ ^ 2 / 2 - g z.2) / ε.1 - ‖z.1 - z.2‖ ^ 2 / 2 / ε.1 := by
  rw [norm_sub_sq_real]; ring

theorem exists_isDualPair (ε : Coeff) (q ν : PTwo V) : ∃ f g, IsDualPair ε q ν f g := by
  have hε := ε.2
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := exists_potentials (by fun_prop) (fun z => by positivity) (integrable_scaledCost ε q ν)
  refine ⟨fun x => ‖x‖ ^ 2 / 2 - ε.1 * φ x, fun y => ‖y‖ ^ 2 / 2 - ε.1 * ψ y, by fun_prop, by fun_prop, ?_⟩
  convert h using 6 with z
  rw [norm_sub_sq_real]
  field_simp
  ring

namespace IsDualPair

theorem measurable_density (h : IsDualPair ε q ν f g) :
    Measurable fun z : V × V => Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1) := by
  have := h.measurable_left; have := h.measurable_right; fun_prop

theorem integrable (h : IsDualPair ε q ν f g) : Integrable f q.meas ∧ Integrable g ν.meas := by
  have hε := ε.2
  have hf := h.measurable_left
  have hg := h.measurable_right
  obtain ⟨h1, h2⟩ := integrable_potentials (φ := fun x => (‖x‖ ^ 2 / 2 - f x) / ε.1)
    (ψ := fun y => (‖y‖ ^ 2 / 2 - g y) / ε.1) (by fun_prop) (by fun_prop) (by fun_prop) (fun z => by positivity)
    (integrable_scaledCost ε q ν) (by simpa only [dualDensity_eq] using h.isCoupling)
  constructor
  · refine ((q.integrable_sq.div_const 2).sub (h1.const_mul ε.1)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; field_simp; ring
  · refine ((ν.integrable_sq.div_const 2).sub (h2.const_mul ε.1)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; field_simp; ring

theorem isOptimalPlan (h : IsDualPair ε q ν f g) : IsOptimalPlan ε q ν ((q.meas.prod ν.meas).withDensity fun z =>
    ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1))) := by
  refine ⟨h.isCoupling, h.isCoupling.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    measurable_halfSqCost.aemeasurable (ae_of_all _ halfSqCost_ne_top) ε.nn_ne_zero
    (φ := fun x => ‖x‖ ^ 2 / 2 - f x) (ψ := fun y => ‖y‖ ^ 2 / 2 - g y) ?_
    ((q.integrable_sq.div_const 2).sub h.integrable.1) ((ν.integrable_sq.div_const 2).sub h.integrable.2)⟩
  congr 1 with z
  rw [dualDensity_eq, toReal_halfSqCost, Coeff.coe_nn]
  congr 3
  ring

theorem optimalPlan_eq (h : IsDualPair ε q ν f g) : optimalPlan ε q ν = (q.meas.prod ν.meas).withDensity fun z =>
    ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) :=
  ((existsUnique_optimalPlan ε q ν).choose_spec.2 _ h.isOptimalPlan).symm

theorem swap (h : IsDualPair ε q ν f g) : IsDualPair ε ν q g f := by
  refine ⟨h.measurable_right, h.measurable_left, ?_⟩
  convert isCoupling_withDensity_swap h.measurable_density.ennreal_ofReal h.isCoupling using 6 with z
  rw [Prod.fst_swap, Prod.snd_swap, real_inner_comm]
  ring

/-- potentials are unique up to an additive constant -/
theorem unique (h : IsDualPair ε q ν f g) (h' : IsDualPair ε q ν f' g') :
    ∃ a, f =ᵐ[q.meas] (fun x => f' x + a) ∧ g =ᵐ[ν.meas] fun y => g' y - a := by
  have hε := ε.2
  have he := h.optimalPlan_eq.symm.trans h'.optimalPlan_eq
  rw [withDensity_eq_iff_of_sigmaFinite h.measurable_density.ennreal_ofReal.aemeasurable
    h'.measurable_density.ennreal_ofReal.aemeasurable] at he
  obtain ⟨a, ha, hb⟩ := exists_ae_eq_const_of_ae_prod_eq (μ := q.meas) (ν := ν.meas) (f := fun x => f x - f' x)
    (g := fun y => g' y - g y) (IsProbabilityMeasure.ne_zero _) (IsProbabilityMeasure.ne_zero _) <|
    he.mono fun z hz => by
      have := Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hz)
      rw [div_left_inj₀ hε.ne'] at this
      linarith
  exact ⟨a, ha.mono fun x hx => by simp only at hx; linarith, hb.mono fun x hx => by simp only at hx; linarith⟩

/-- changing a dual pair by an additive constant and on null sets -/
theorem congr (h : IsDualPair ε q ν f g) (hf' : Measurable f') (hg' : Measurable g') (a : ℝ)
    (hf : f =ᵐ[q.meas] fun x => f' x + a) (hg : g =ᵐ[ν.meas] fun y => g' y - a) : IsDualPair ε q ν f' g' := by
  refine ⟨hf', hg', ?_⟩
  convert h.isCoupling using 1
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf, Measure.quasiMeasurePreserving_snd.ae hg] with z h1 h2
  rw [h1, h2]
  congr 3
  ring

end IsDualPair

/-- in the self problem the two potentials can be taken equal -/
theorem exists_isDualPair_self (ε : Coeff) (q : PTwo V) : ∃ f, IsDualPair ε q q f f := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q q
  obtain ⟨a, ha, -⟩ := h.unique h.swap
  have hm : Measurable fun x => (f x + g x) / 2 := by
    have := h.measurable_left; have := h.measurable_right; fun_prop
  exact ⟨_, h.congr hm hm (a / 2) (ha.mono fun x hx => by linarith) (ha.mono fun x hx => by linarith)⟩

end SGF
