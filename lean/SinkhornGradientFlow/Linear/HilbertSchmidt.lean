module
public import SinkhornGradientFlow.Linear.KernelOperator

/-! # Hilbert–Schmidt operators given by square-integrable kernels

Operators between spaces of square-integrable fields. The energy `∑ ‖T e_i‖²` does not depend on the orthonormal basis
(`ContinuousLinearMap.hilbertSchmidtEnergy_indep`). Support for l. 5152 and l. 5216 of the manuscript. -/

@[expose] public section
open MeasureTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Lin
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- `T` has finite Hilbert–Schmidt energy in an orthonormal basis -/
def IsHilbertSchmidt (T : E →L[ℝ] F) : Prop := ∃ (w : Set E) (b : HilbertBasis w ℝ E), T.hilbertSchmidtEnergy b ≠ ∞

theorem IsHilbertSchmidt.energy_ne_top {T : E →L[ℝ] F} (h : IsHilbertSchmidt T) {ι : Type*} (b : HilbertBasis ι ℝ E) :
    T.hilbertSchmidtEnergy b ≠ ∞ := by
  obtain ⟨w, b', h'⟩ := h
  rwa [ContinuousLinearMap.hilbertSchmidtEnergy_indep T b b']

theorem IsHilbertSchmidt.isCompactOperator {T : E →L[ℝ] F} (h : IsHilbertSchmidt T) : IsCompactOperator T := by
  obtain ⟨w, b', h'⟩ := h
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b') h'

theorem IsHilbertSchmidt.comp_left {T : E →L[ℝ] F} (h : IsHilbertSchmidt T) (A : F →L[ℝ] G) : IsHilbertSchmidt (A ∘L T) := by
  obtain ⟨w, b, h'⟩ := h
  exact ⟨w, b, ((ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_left A T b).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) h'.lt_top)).ne⟩

theorem IsHilbertSchmidt.comp_right {T : F →L[ℝ] G} (h : IsHilbertSchmidt T) (B : E →L[ℝ] F) : IsHilbertSchmidt (T ∘L B) := by
  obtain ⟨w, b, h'⟩ := h
  obtain ⟨w', b', -⟩ := exists_hilbertBasis ℝ E
  exact ⟨w', b', ((ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right T B b' b).trans_lt
    (ENNReal.mul_lt_top h'.lt_top (ENNReal.pow_lt_top eNorm_lt_top))).ne⟩

theorem isHilbertSchmidt_zero : IsHilbertSchmidt (0 : E →L[ℝ] F) := by
  obtain ⟨w', b', -⟩ := exists_hilbertBasis ℝ E
  exact ⟨w', b', by simp⟩

theorem IsHilbertSchmidt.add {S T : E →L[ℝ] F} (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) : IsHilbertSchmidt (S + T) := by
  obtain ⟨w, b, h⟩ := hS
  have h' := hT.energy_ne_top b
  refine ⟨w, b, fun h0 => ?_⟩
  have h1 := ContinuousLinearMap.rpow_hilbertSchmidtEnergy_add_le S T b
  rw [h0, ENNReal.top_rpow_of_pos (by norm_num), top_le_iff] at h1
  exact (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) h, ENNReal.rpow_ne_top_of_nonneg (by norm_num) h'⟩) h1

theorem isHilbertSchmidt_sum {ι : Type*} (s : Finset ι) {T : ι → E →L[ℝ] F} (h : ∀ i, IsHilbertSchmidt (T i)) : IsHilbertSchmidt (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isHilbertSchmidt_zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

section kernels
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {μ : Measure β} [SigmaFinite μ] [SigmaFinite ν]
  {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [FiniteDimensional ℝ W']

theorem isHilbertSchmidt_integralOperatorL2 (k : Lp ℝ 2 (ν.prod μ)) : IsHilbertSchmidt (integralOperatorL2 ν μ k) := by
  obtain ⟨w, a, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  refine ⟨w, a, ?_⟩
  rw [hilbertSchmidtEnergy_integralOperatorL2]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- **an operator-valued kernel in `L²` defines a Hilbert–Schmidt operator** -/
theorem exists_hilbertSchmidt_operator {k : α × β → W →L[ℝ] W'} (hk : MemLp k 2 (ν.prod μ)) :
    ∃ T : Lp W 2 μ →L[ℝ] Lp W' 2 ν, IsHilbertSchmidt T ∧ ∀ H, T H =ᵐ[ν] fun z => ∫ y, k (z, y) (H y) ∂μ := by
  let b := stdOrthonormalBasis ℝ W
  let c := stdOrthonormalBasis ℝ W'
  have hki : ∀ i j, MemLp (fun z => ⟪c j, k z (b i)⟫) 2 (ν.prod μ) := fun i j =>
    ((ContinuousLinearMap.apply ℝ W' (b i)).comp_memLp' hk).const_inner (c j)
  let S : ∀ i j, Lp W 2 μ →L[ℝ] Lp ℝ 2 ν := fun i j =>
    (integralOperatorL2 ν μ (hki i j).toLp) ∘L ((innerSL ℝ (b i)).compLpL 2 μ)
  let T : ∀ i j, Lp W 2 μ →L[ℝ] Lp W' 2 ν := fun i j => ((ContinuousLinearMap.toSpanSingleton ℝ (c j)).compLpL 2 ν) ∘L S i j
  refine ⟨∑ i, ∑ j, T i j, isHilbertSchmidt_sum _ fun i => isHilbertSchmidt_sum _ fun j =>
    ((isHilbertSchmidt_integralOperatorL2 _).comp_right _).comp_left _, fun H => ?_⟩
  have h1 : ∀ i j, S i j H =ᵐ[ν] fun z => ∫ y, ⟪c j, k (z, y) (b i)⟫ * ⟪b i, H y⟫ ∂μ := fun i j => by
    refine (coeFn_integralOperatorL2 (hki i j).toLp _).trans ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (hki i j).coeFn_toLp] with z hz
    refine integral_congr_ae ?_
    filter_upwards [hz, (innerSL ℝ (b i)).coeFn_compLp H] with y h2 h3
    rw [h2]
    change _ * ((innerSL ℝ (b i)).compLp H) y = _
    rw [h3]; rfl
  have h1' : ∀ i j, T i j H =ᵐ[ν] fun z => (∫ y, ⟪c j, k (z, y) (b i)⟫ * ⟪b i, H y⟫ ∂μ) • c j := fun i j => by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (c j)).coeFn_compLp (S i j H), h1 i j] with z h2 h3
    change ((ContinuousLinearMap.toSpanSingleton ℝ (c j)).compLp (S i j H)) z = _
    rw [h2, h3]; rfl
  have h2 : ∀ i j, ∀ᵐ z ∂ν, Integrable (fun y => ⟪c j, k (z, y) (b i)⟫ * ⟪b i, H y⟫) μ := fun i j => by
    filter_upwards [MemLp.ae_memLp_prod_right (hki i j)] with z hz
    exact hz.integrable_mul ((Lp.memLp H).const_inner (b i))
  have h3 : ⇑((∑ i, ∑ j, T i j) H) =ᵐ[ν] fun z => ∑ i, ∑ j, T i j H z := by
    rw [sum_apply]
    simp only [sum_apply]
    refine (Lp.coeFn_finsetSum Finset.univ fun i => ∑ j, T i j H).trans ?_
    filter_upwards [eventually_countable_forall.2 fun i => Lp.coeFn_finsetSum Finset.univ fun j => T i j H] with z hz
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hz i, Finset.sum_apply]
  filter_upwards [h3, eventually_countable_forall.2 fun i => eventually_countable_forall.2 (h1' i),
    eventually_countable_forall.2 fun i => eventually_countable_forall.2 (h2 i)] with z h4 h5 h6
  have h7 : ∀ y, k (z, y) (H y) = ∑ i, ∑ j, (⟪c j, k (z, y) (b i)⟫ * ⟪b i, H y⟫) • c j := fun y => by
    conv_lhs => rw [← b.sum_repr (H y), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [map_smul, ← c.sum_repr (k (z, y) (b i)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, b.repr_apply_apply, c.repr_apply_apply, mul_comm]
  simp only [h7]
  rw [h4, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h6 i j).smul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h6 i j).smul_const _]
  exact Finset.sum_congr rfl fun j _ => by rw [h5 i j, integral_smul_const]

end kernels
end SGF.Lin
