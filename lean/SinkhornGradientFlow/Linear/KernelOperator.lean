module
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Operators with square-integrable kernels acting on fields

For `k ∈ L²(ν ⊗ μ; W)` the operator `H ↦ ∫ ⟨k(·,y), H(y)⟩ dμ(y)` from `L²(μ; W)` to `L²(ν)` is bounded and compact. -/

public section
open MeasureTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Lin
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {μ : Measure β} [SigmaFinite μ] [SigmaFinite ν]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- the operator of a square-integrable kernel -/
theorem exists_kernelOperator {k : α × β → W} (hk : MemLp k 2 (ν.prod μ)) :
    ∃ Q : Lp W 2 μ →L[ℝ] Lp ℝ 2 ν, IsCompactOperator Q ∧ ∀ H, Q H =ᵐ[ν] fun z => ∫ y, ⟪k (z, y), H y⟫ ∂μ := by
  let b := stdOrthonormalBasis ℝ W
  have hki : ∀ i, MemLp (fun z => ⟪k z, b i⟫) 2 (ν.prod μ) := fun i => hk.inner_const (b i)
  -- the operators of the components
  let T : ∀ i, Lp W 2 μ →L[ℝ] Lp ℝ 2 ν := fun i =>
    (integralOperatorL2 ν μ (hki i).toLp).comp ((innerSL ℝ (b i)).compLpL 2 μ)
  refine ⟨∑ i, T i, ?_, fun H => ?_⟩
  · have h1 : ∀ i, IsCompactOperator (integralOperatorL2 ν μ (hki i).toLp) := fun i => by
      obtain ⟨_, a, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
      refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := a) ?_
      rw [hilbertSchmidtEnergy_integralOperatorL2]
      exact ENNReal.pow_ne_top eNorm_ne_top
    have h2 : ∀ i, IsCompactOperator (T i) := fun i => (h1 i).comp_clm _
    have h3 : ∀ s : Finset (Fin (Module.finrank ℝ W)), IsCompactOperator (⇑(∑ i ∈ s, T i)) := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simpa using isCompactOperator_zero
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (h2 i).add ih
    exact h3 _
  · have h1 : ∀ i, T i H =ᵐ[ν] fun z => ∫ y, ⟪k (z, y), b i⟫ * ⟪b i, H y⟫ ∂μ := fun i => by
      refine (coeFn_integralOperatorL2 (hki i).toLp _).trans ?_
      filter_upwards [Measure.ae_ae_of_ae_prod (hki i).coeFn_toLp] with z hz
      refine integral_congr_ae ?_
      filter_upwards [hz, (innerSL ℝ (b i)).coeFn_compLp H] with y h2 h3
      rw [h2]
      change _ * ((innerSL ℝ (b i)).compLp H) y = _
      rw [h3]; rfl
    have h2 : ∀ i, ∀ᵐ z ∂ν, Integrable (fun y => ⟪k (z, y), b i⟫ * ⟪b i, H y⟫) μ := fun i => by
      filter_upwards [MemLp.ae_memLp_prod_right (hki i)] with z hz
      exact hz.integrable_mul ((Lp.memLp H).const_inner (b i))
    rw [sum_apply]
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ) (fun i => T i H), eventually_countable_forall.2 h1, eventually_countable_forall.2 h2]
      with z h3 h4 h5
    rw [h3, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h4 i, ← integral_finsetSum _ fun i _ => h5 i]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact b.sum_inner_mul_inner _ _

end SGF.Lin
