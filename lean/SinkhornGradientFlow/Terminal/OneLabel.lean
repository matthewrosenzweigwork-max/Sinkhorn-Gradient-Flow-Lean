module
public import SinkhornGradientFlow.Terminal.Order
public import SinkhornGradientFlow.Empirical.Labels
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Defs.Flow
import SinkhornGradientFlow.Flow.Characteristic
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Ranks.RankAtom

/-! # At most one label at an expanding zero

Manuscript, (sc:one-label), lines 8332–8337: Lemma 6.1 for the empirical laws of the positions. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

/-- a law of finite support has a Gaussian moment -/
theorem hasGaussianMoment_of_finite_support {ν : PTwo V} (hν : ν.meas.support.Finite) : HasGaussianMoment ν.meas := by
  refine ⟨1, one_pos, ?_⟩
  obtain ⟨C, hC⟩ := hν.isCompact.exists_bound_of_continuousOn (f := fun x : V => Real.exp (1 * ‖x‖ ^ 2)) (by fun_prop)
  exact Integrable.of_bound (by fun_prop) C (Filter.mem_of_superset Measure.support_mem_ae fun x hx => hC x hx)

theorem toLabel_add (X Z : Fin N → V) : toLabel (X + Z) = toLabel X + toLabel Z := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (toLabel X) (toLabel Z)] with i hi
  rw [hi, Pi.add_apply, toLabel_apply, toLabel_apply, toLabel_apply, Pi.add_apply]

theorem toLabel_smul (c : ℝ) (X : Fin N → V) : toLabel (c • X) = c • toLabel X := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (toLabel X)] with i hi
  rw [hi, Pi.smul_apply, toLabel_apply, toLabel_apply, Pi.smul_apply]

/-- positions as square-integrable functions of the label -/
@[expose] def positionMap (N : ℕ) [NeZero N] : (Fin N → V) →L[ℝ] Lp V 2 (labelLaw N) :=
  LinearMap.toContinuousLinearMap
    { toFun := toLabel
      map_add' := toLabel_add
      map_smul' := toLabel_smul }

theorem positionMap_apply (X : Fin N → V) : positionMap N X = toLabel X := by simp [positionMap]

/-- the empirical law depends continuously on the positions -/
theorem continuous_empirical : Continuous (empirical : (Fin N → V) → PTwo V) := by
  have h : (empirical : (Fin N → V) → PTwo V) = fun X => lawOf (positionMap N X) := funext fun X => by
    rw [positionMap_apply, lawOf_toLabel]
  rw [h]
  exact continuous_lawOf.comp (positionMap N).continuous

theorem positionMap_posVelocity (ε : Coeff) (ν : PTwo V) (X : Fin N → V) :
    positionMap N (posVelocity ε ν X) = drift ε ν (positionMap N X) := by
  rw [positionMap_apply, positionMap_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_drift ε ν (toLabel X)] with i hi
  rw [hi, toLabel_apply, toLabel_apply, lawOf_toLabel]
  rfl

/-- the empirical laws of the positions in continuous time are a characteristic solution -/
theorem isFlow_empirical (ε : Coeff) (ν : PTwo V) {x : ℝ → Fin N → V}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) :
    IsFlow (fun _ => ε) ν fun t => empirical (x t) := by
  have hc : ContinuousOn (fun t => positionMap N (x t)) (Ici 0) :=
    (positionMap N).continuous.comp_continuousOn fun t ht => (hx t ht).continuousWithinAt
  have hd : ContinuousOn (fun s => drift ε ν (positionMap N (x s))) (Ici 0) :=
    continuousOn_comp_curve (F := fun _ X => drift ε ν X) (continuous_uncurry_drift (T := ℝ) continuous_const ν) hc
  refine ⟨Fin N, inferInstance, labelLaw N, inferInstance, fun t => positionMap N (x t), ?_, fun t _ => by
    simp only [positionMap_apply, lawOf_toLabel]⟩
  refine IsCharacteristicCurve.of_eq_add_integral continuous_const hc fun t ht => ?_
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hc.mono Icc_subset_Ici_self)
    (f' := fun s => drift ε ν (positionMap N (x s))) (fun s hs => by
      have h2 := HasFDerivAt.comp_hasDerivWithinAt (f := x) s (positionMap N (V := V)).hasFDerivAt (hx s hs.1.le)
      rw [positionMap_posVelocity] at h2
      exact h2.mono (Ioi_subset_Ici hs.1.le))
    ((hd.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
  rw [h1]
  abel
/-- a configuration at rest has a stationary law -/
theorem isStationary_empirical {ε : Coeff} {ν : PTwo V} {y : Fin N → V}
    (h : posVelocity ε ν y = 0) : IsStationary ε (empirical y) ν := by
  intro x hx
  rw [support_empirical] at hx
  obtain ⟨i, rfl⟩ := hx
  exact congrFun h i

end general

variable {N : ℕ} [NeZero N] (ε : Coeff) {ν : PTwo ℝ}

/-- **(sc:one-label)**, discrete time: for distinct initial positions, `V'_{s,ν}(z) > 0` implies `s({z}) ≤ 1/N` for the law
`s` of the limiting positions -/
theorem one_label_step (hν : HasGaussianMoment ν.meas) {h : ℝ} (hh : 0 < h) (hh' : h < (descentConst N)⁻¹)
    {X : ℕ → Fin N → ℝ} (hX : ∀ k, X (k + 1) = particleStep ε ν h (X k)) (h0 : Function.Injective (X 0)) {Y : Fin N → ℝ}
    (hY : Tendsto X atTop (𝓝 Y)) {z : ℝ} (hz : 0 < deriv (velocity ε (empirical Y) ν) z) :
    (empirical Y).meas {z} ≤ (N : ℝ≥0∞)⁻¹ := by
  rcases (zero_le (a := (empirical Y).meas {z})).eq_or_lt with h1 | h1
  · rw [← h1]; exact zero_le
  have hw : Tendsto (fun k => (empirical (X k) : ProbabilityMeasure ℝ)) atTop (𝓝 (empirical Y)) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)).comp continuous_empirical).tendsto Y |>.comp hY
  exact ((rank_atom ε hν h1 hz).2 h (fun k => empirical (X k)) hh (fun k => by rw [hX, step_empirical])
    (fun k => strictMonoOn_step ε ν hh hh' (X k)) hw).2.trans (iSup_le (empirical_singleton_le h0))

/-- **(sc:one-label)**, continuous time -/
theorem one_label_flow (hν : HasGaussianMoment ν.meas) {x : ℝ → Fin N → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (posVelocity ε ν (x t)) (Ici 0) t) (h0 : Function.Injective (x 0)) {y : Fin N → ℝ}
    (hy : Tendsto x atTop (𝓝 y)) {z : ℝ} (hz : 0 < deriv (velocity ε (empirical y) ν) z) :
    (empirical y).meas {z} ≤ (N : ℝ≥0∞)⁻¹ := by
  rcases (zero_le (a := (empirical y).meas {z})).eq_or_lt with h1 | h1
  · rw [← h1]; exact zero_le
  have hw : Tendsto (fun t => (empirical (x t) : ProbabilityMeasure ℝ)) atTop (𝓝 (empirical y)) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)).comp continuous_empirical).tendsto y |>.comp hy
  exact ((rank_atom ε hν h1 hz).1 (fun t => empirical (x t)) (isFlow_empirical ε ν hx) hw).2.trans
    (iSup_le (empirical_singleton_le h0))

end SGF
