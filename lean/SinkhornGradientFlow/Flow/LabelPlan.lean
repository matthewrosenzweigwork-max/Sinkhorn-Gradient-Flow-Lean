module
public import SinkhornGradientFlow.Flow.RowMean
public import SinkhornGradientFlow.Flow.Empirical

/-! # The lift of the optimal plan to the space of labels

For `X ∼ q` and `Y ∼ ν` on two spaces of labels, the density of the optimal plan evaluated at `(X(u), Y(v))` is a
coupling of the two laws of labels, see (lift) of the manuscript (line 2829). Its row averages of `Y` are
`B_{q,ν}(X)`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {l₁ : Measure Ω₁} {l₂ : Measure Ω₂}
  [IsProbabilityMeasure l₁] [IsProbabilityMeasure l₂]
  {ε ε' : Coeff} {q ν q' ν' : PTwo V} {f g f' g' : V → ℝ} {X X' : Ω₁ → V} {Y Y' : Ω₂ → V}

/-- the exponent of the dual density at the positions of two labels -/
def labelExp (ε : Coeff) (f g : V → ℝ) (X : Ω₁ → V) (Y : Ω₂ → V) (z : Ω₁ × Ω₂) : ℝ :=
  (⟪X z.1, Y z.2⟫ - f (X z.1) - g (Y z.2)) / ε.1

theorem measurable_labelExp (ε : Coeff) (hf : Measurable f) (hg : Measurable g) (hX : Measurable X)
    (hY : Measurable Y) : Measurable (labelExp ε f g X Y) := by
  unfold labelExp; fun_prop

namespace IsDualPair

theorem measurable_label (h : IsDualPair ε q ν f g) (hX : Measurable X) (hY : Measurable Y) :
    Measurable (labelExp ε f g X Y) := measurable_labelExp ε h.measurable_left h.measurable_right hX hY

/-- (lift): the lifted density couples the two laws of labels -/
theorem isCoupling_label (h : IsDualPair ε q ν f g) (hX : MeasurePreserving X l₁ q.meas)
    (hY : MeasurePreserving Y l₂ ν.meas) : IsCoupling (expPlan l₁ l₂ (labelExp ε f g X Y)) l₁ l₂ := by
  have hD := h.measurable_density.ennreal_ofReal
  refine isCoupling_withDensity_of_lintegral_eq (by simp)
    (h.measurable_label hX.measurable hY.measurable).exp.ennreal_ofReal.aemeasurable (κ := 1) ?_ ?_
  · filter_upwards [hX.quasiMeasurePreserving.ae (ae_lintegral_row_eq_one hD h.isCoupling)] with u hu
    exact (hY.lintegral_comp (hD.comp (measurable_prodMk_left (x := X u)))).trans hu
  · filter_upwards [hY.quasiMeasurePreserving.ae (ae_lintegral_col_eq_one hD h.isCoupling)] with v hv
    exact (hX.lintegral_comp (hD.comp (measurable_prodMk_right (y := Y v)))).trans hv

/-- the row averages of the positions are the conditional mean -/
theorem rowMean_label (h : IsDualPair ε q ν f g) (hX : MeasurePreserving X l₁ q.meas)
    (hY : MeasurePreserving Y l₂ ν.meas) :
    rowMean l₂ (labelExp ε f g X Y) Y =ᵐ[l₁] fun u => condMean ε q ν (X u) := by
  have hf := h.measurable_left
  have hg := h.measurable_right
  filter_upwards [hX.quasiMeasurePreserving.ae h.ae_rowLaw_eq] with u hu
  have hm : Measurable fun y => Real.exp ((⟪X u, y⟫ - f (X u) - g y) / ε.1) := by fun_prop
  rw [h.condMean_eq, hu, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top), ← hY.map_eq,
    integral_map hY.measurable.aemeasurable (by fun_prop)]
  simp only [rowMean, labelExp, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- testing the lifted plan against a field of the first label gives the conditional mean -/
theorem integral_inner_label (h : IsDualPair ε q ν f g) (hX : MeasurePreserving X l₁ q.meas)
    (hY : MeasurePreserving Y l₂ ν.meas) {H : Ω₁ → V} (hH : MemLp H 2 l₁) :
    Integrable (fun z : Ω₁ × Ω₂ => ⟪H z.1, Y z.2⟫) (expPlan l₁ l₂ (labelExp ε f g X Y)) ∧
    ∫ z, ⟪H z.1, Y z.2⟫ ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) = ∫ u, ⟪H u, condMean ε q ν (X u)⟫ ∂l₁ := by
  have hY2 : MemLp Y 2 l₂ := ν.memLp_id.comp_measurePreserving hY
  obtain ⟨h1, h2⟩ := integral_inner_expPlan (h.measurable_label hX.measurable hY.measurable)
    (h.isCoupling_label hX hY) hH hY.measurable hY2
  refine ⟨h1, h2.trans (integral_congr_ae ?_)⟩
  filter_upwards [h.rowMean_label hX hY] with u hu
  rw [hu]

/-- the exponents of two lifted plans differ by the scaled dot products up to functions of one label; hence
(ng:eq:transfer-entropy) of the manuscript (line 2850), for possibly different coefficients -/
theorem label_transfer (h : IsDualPair ε q ν f g) (h' : IsDualPair ε' q' ν' f' g')
    (hX : MeasurePreserving X l₁ q.meas) (hY : MeasurePreserving Y l₂ ν.meas)
    (hX' : MeasurePreserving X' l₁ q'.meas) (hY' : MeasurePreserving Y' l₂ ν'.meas)
    {k : Ω₁ × Ω₂ → ℝ} (hk : ∀ z, k z = ⟪X z.1, Y z.2⟫ / ε.1 - ⟪X' z.1, Y' z.2⟫ / ε'.1)
    (i : Integrable k (expPlan l₁ l₂ (labelExp ε f g X Y)))
    (i' : Integrable k (expPlan l₁ l₂ (labelExp ε' f' g' X' Y'))) :
    Integrable (fun z => labelExp ε f g X Y z - labelExp ε' f' g' X' Y' z)
      (expPlan l₁ l₂ (labelExp ε f g X Y)) ∧
    Integrable (fun z => labelExp ε f g X Y z - labelExp ε' f' g' X' Y' z)
      (expPlan l₁ l₂ (labelExp ε' f' g' X' Y')) ∧
    ∫ z, (labelExp ε f g X Y z - labelExp ε' f' g' X' Y' z) ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) -
      ∫ z, (labelExp ε f g X Y z - labelExp ε' f' g' X' Y' z) ∂(expPlan l₁ l₂ (labelExp ε' f' g' X' Y')) =
      ∫ z, k z ∂(expPlan l₁ l₂ (labelExp ε f g X Y)) -
        ∫ z, k z ∂(expPlan l₁ l₂ (labelExp ε' f' g' X' Y')) := by
  have a1 := (hX.integrable_comp_of_integrable h.integrable.1).div_const ε.1
  have a2 := (hX'.integrable_comp_of_integrable h'.integrable.1).div_const ε'.1
  have b1 := (hY.integrable_comp_of_integrable h.integrable.2).div_const ε.1
  have b2 := (hY'.integrable_comp_of_integrable h'.integrable.2).div_const ε'.1
  refine integral_sub_integral_of_split (h.isCoupling_label hX hY) (h'.isCoupling_label hX' hY') i i'
    (a1.sub a2) (b1.sub b2) fun z => ?_
  simp only [labelExp, hk, Pi.sub_apply, Function.comp_apply]
  ring

end IsDualPair

section lp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lawOf_meas (X : Lp V 2 P) : (lawOf X).meas = P.map X := PTwo.meas_mk _ _

/-- a square-integrable variable transports the law of labels to its law -/
theorem measurePreserving_lawOf (X : Lp V 2 P) : MeasurePreserving X P (lawOf X).meas :=
  ⟨(Lp.stronglyMeasurable X).measurable, (lawOf_meas X).symm⟩

theorem lawOf_eq_of_measurePreserving {X : Lp V 2 P} {q : PTwo V} (h : MeasurePreserving X P q.meas) :
    lawOf X = q := PTwo.ext_meas ((lawOf_meas X).trans h.map_eq)

theorem memLp_condMean_comp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) :
    MemLp (fun w => condMean ε (lawOf X) ν (X w)) 2 P :=
  (memLp_condMean ε (lawOf X) ν).comp_measurePreserving (measurePreserving_lawOf X)

/-- `N_ν(X) = B_{q_X,ν}(X)` as an element of `L²` -/
def condMeanLp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) : Lp V 2 P := (memLp_condMean_comp ε ν X).toLp _

theorem coeFn_condMeanLp (ε : Coeff) (ν : PTwo V) (X : Lp V 2 P) :
    condMeanLp ε ν X =ᵐ[P] fun w => condMean ε (lawOf X) ν (X w) := MemLp.coeFn_toLp _

/-- `F_p(X) = N_p(X) - M(X)`, the velocity on the space of labels -/
def drift (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) : Lp V 2 P := condMeanLp ε p X - condMeanLp ε (lawOf X) X

theorem coeFn_drift (ε : Coeff) (p : PTwo V) (X : Lp V 2 P) :
    drift ε p X =ᵐ[P] fun w => velocity ε (lawOf X) p (X w) := by
  filter_upwards [Lp.coeFn_sub (condMeanLp ε p X) (condMeanLp ε (lawOf X) X), coeFn_condMeanLp ε p X,
    coeFn_condMeanLp ε (lawOf X) X] with w h1 h2 h3
  rw [drift, h1, Pi.sub_apply, h2, h3, velocity]

end lp
end SGF
