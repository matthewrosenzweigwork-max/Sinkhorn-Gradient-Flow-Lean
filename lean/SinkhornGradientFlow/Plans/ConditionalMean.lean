module
public import SinkhornGradientFlow.Plans.DualPair

/-! # Existence and uniqueness of the everywhere version of the conditional mean

The conditional law (s2:row) of the manuscript (line 748) does not depend on the choice of the dual pair, at any
point. Hence the conditional mean `B_{q,ν}` (line 760) and the velocity are well defined. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the conditional law depends only on the class of `g` modulo constants and null sets -/
theorem rowLaw_congr (ε : Coeff) (ν : PTwo V) {g g' : V → ℝ} {a : ℝ} (h : g =ᵐ[ν.meas] fun y => g' y - a) (x : V) :
    rowLaw ε ν g x = rowLaw ε ν g' x := by
  have h1 : (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) =ᵐ[ν.meas]
      fun y => Real.exp ((⟪x, y⟫ - g' y) / ε.1) * Real.exp (a / ε.1) := by
    filter_upwards [h] with y hy
    rw [hy, ← Real.exp_add]
    ring_nf
  rw [rowLaw, rowLaw, Measure.tilted, Measure.tilted, integral_congr_ae h1, integral_mul_const]
  refine withDensity_congr_ae ?_
  filter_upwards [h1] with y hy
  rw [hy, mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem IsDualPair.rowLaw_eq {ε : Coeff} {q ν : PTwo V} {f g f' g' : V → ℝ} (h : IsDualPair ε q ν f g)
    (h' : IsDualPair ε q ν f' g') (x : V) : rowLaw ε ν g x = rowLaw ε ν g' x :=
  let ⟨_, _, hg⟩ := h.unique h'
  rowLaw_congr ε ν hg x

theorem existsUnique_conditionalMean (ε : Coeff) (q ν : PTwo V) :
    ∃! B, IsConditionalMean ε q ν B := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  refine ⟨fun x => ∫ y, y ∂(rowLaw ε ν g x), ⟨f, g, h, fun x => rfl⟩, ?_⟩
  rintro B ⟨f', g', h', hB⟩
  funext x
  rw [hB, h'.rowLaw_eq h]
def condMean (ε : Coeff) (q ν : PTwo V) : V → V := (existsUnique_conditionalMean ε q ν).choose

/-- `V_{q,p} = B_{q,p} - B_{q,q}` -/
def velocity (ε : Coeff) (q p : PTwo V) (x : V) : V := condMean ε q p x - condMean ε q q x

def IsStationary (ε : Coeff) (s p : PTwo V) : Prop := ∀ x ∈ s.meas.support, velocity ε s p x = 0

theorem IsDualPair.condMean_eq {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ} (h : IsDualPair ε q ν f g) (x : V) :
    condMean ε q ν x = ∫ y, y ∂(rowLaw ε ν g x) := by
  obtain ⟨f', g', h', hB⟩ := (existsUnique_conditionalMean ε q ν).choose_spec.1
  exact (hB x).trans (by rw [h'.rowLaw_eq h])

end SGF
