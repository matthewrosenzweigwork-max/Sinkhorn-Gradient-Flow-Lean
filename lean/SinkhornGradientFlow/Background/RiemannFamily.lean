module
public import SinkhornGradientFlow.Background.RiemannSum

/-! # Riemann sums of a varying function

Support for the convergence on complex boxes (manuscript, Section 5.7, line 7850, "by Riemann summation"): the sums of
`RiemannSum` for functions that depend on the index, real or complex valued. With the index filter `L ×ˢ 𝓝 z₀` this gives
convergence locally uniformly in a parameter. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

variable (b : Module.Basis κ ℤ 𝓛) {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0))
  {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V} {S : ι → Finset (Fin N × 𝓛)} {W B₀ : ℝ}
  (hW : ∀ᶠ i in L, ∀ k, ‖w' i k‖ ≤ W) (hX : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ a i) (hB : 0 < B₀)
  (hS : ∀ᶠ i in L, ∀ j : Fin N × 𝓛, ‖a i • (w' i j.1 + (j.2 : V))‖ ≤ B₀ / a i → j ∈ S i)
  {G : ι → V → ℝ} {G₀ : V → ℝ} (hG : ∀ z, Tendsto (fun q : ι × V => G q.1 q.2) (L ×ˢ 𝓝 z) (𝓝 (G₀ z))) {C c : ℝ}
  (hC : 0 ≤ C) (hc : 0 < c) (hGb : ∀ᶠ i in L, ∀ z, |G i z| ≤ C * Real.exp (-(c * ‖z‖ ^ 2)))

include b ha hW hX hB hS hG hC hc hGb in
/-- the Riemann sum for one node of the cubature -/
theorem tendsto_riemann_node_family (k : Fin N) : Tendsto (fun i => (a i ^ Module.finrank ℝ V * ZLattice.covolume 𝓛) *
    ∑ l ∈ (S i).preimage (fun l => (k, l)) (Prod.mk_right_injective k).injOn, G i (nodeSite (a i) (w' i) (X i) (k, l)))
      L (𝓝 (∫ z, G₀ z)) := by
  classical
  obtain ⟨fl, C₁, hfl, hC₁, hdist, hcell⟩ := exists_floor b
  have : Countable 𝓛 := inferInstance
  let h : ι → 𝓛 → ℝ := fun i l => if (k, l) ∈ S i then G i (nodeSite (a i) (w' i) (X i) (k, l)) else 0
  have hsum : ∀ᶠ i in L, (a i ^ Module.finrank ℝ V * ZLattice.covolume 𝓛) *
      ∑ l ∈ (S i).preimage (fun l => (k, l)) (Prod.mk_right_injective k).injOn, G i (nodeSite (a i) (w' i) (X i) (k, l)) =
        ∫ z, h i (fl ((a i)⁻¹ • z)) := by
    filter_upwards [eventually_pos ha] with i h1
    rw [← sum_eq_integral_floor hfl hcell h1 ((S i).preimage (fun l => (k, l)) (Prod.mk_right_injective k).injOn)
      (h := h i) fun l hl => by
        rw [Finset.mem_preimage] at hl
        exact ite_eq_right hl]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_preimage] at hl
    exact (ite_eq_left hl).symm
  have hW0 : ∀ᶠ i in L, 0 ≤ W := hW.mono fun i h => (norm_nonneg _).trans (h k)
  -- the site of the cell of `z` is close to `z`
  have hnear : ∀ᶠ i in L, ∀ z, ‖nodeSite (a i) (w' i) (X i) (k, fl ((a i)⁻¹ • z)) - z‖ ≤ a i * (C₁ + W + 1) ∧
      ‖a i • (w' i k + (fl ((a i)⁻¹ • z) : V))‖ ≤ ‖z‖ + a i * (C₁ + W + 1) := by
    filter_upwards [eventually_pos ha, hW, hX] with i h1 h2 h3 z
    have h4 := hdist ((a i)⁻¹ • z)
    have h5 : a i • (w' i k + (fl ((a i)⁻¹ • z) : V)) - z =
        a i • (w' i k - ((a i)⁻¹ • z - (fl ((a i)⁻¹ • z) : V))) := by
      rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ h1.ne', one_smul, smul_add]; abel
    have h6 : ‖a i • (w' i k + (fl ((a i)⁻¹ • z) : V)) - z‖ ≤ a i * (W + C₁) := by
      rw [h5, norm_smul, Real.norm_of_nonneg h1.le]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (h2 k) h4)
    constructor
    · have h7 : nodeSite (a i) (w' i) (X i) (k, fl ((a i)⁻¹ • z)) - z =
          (a i • (w' i k + (fl ((a i)⁻¹ • z) : V)) - z) + X i (k, fl ((a i)⁻¹ • z)) := by rw [nodeSite]; abel
      rw [h7]
      refine (norm_add_le _ _).trans ((add_le_add h6 (h3 _)).trans (le_of_eq (by ring)))
    · have h8 := norm_sub_norm_le (a i • (w' i k + (fl ((a i)⁻¹ • z) : V))) z
      nlinarith
  refine Tendsto.congr' (hsum.mono fun i h => h.symm) ?_
  have ha0 : Tendsto a L (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have hK0 : Tendsto (fun i => a i * (C₁ + W + 1)) L (𝓝 0) := by simpa using ha0.mul_const (C₁ + W + 1)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => C * Real.exp (c * (C₁ + W + 1) ^ 2) * Real.exp (-(c / 2 * ‖z‖ ^ 2))) (.of_forall fun i => ?_) ?_
    ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _) (ae_of_all _ fun z => ?_)
  · exact ((measurable_of_countable (h i)).comp (hfl.comp (measurable_const_smul _))).aestronglyMeasurable
  · filter_upwards [hnear, eventually_lt ha one_pos, eventually_pos ha, hW0, hGb] with i h1 h2 h3 h4 hGi
    refine ae_of_all _ fun z => ?_
    simp only [h]
    split_ifs with h5
    · refine (hGi _).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      set y := nodeSite (a i) (w' i) (X i) (k, fl ((a i)⁻¹ • z))
      have h6 : ‖y - z‖ ≤ C₁ + W + 1 := ((h1 z).1).trans (mul_le_of_le_one_left (by positivity) h2.le)
      have h7 : ‖z‖ ≤ ‖y‖ + (C₁ + W + 1) := by
        have := norm_sub_norm_le z y
        rw [norm_sub_rev] at this; linarith
      have h8 : ‖z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * (C₁ + W + 1) ^ 2 := by
        calc _ ≤ (‖y‖ + (C₁ + W + 1)) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (‖y‖ - (C₁ + W + 1))]
      nlinarith
    · rw [norm_zero]; positivity
  · have h1 : Tendsto (fun i => nodeSite (a i) (w' i) (X i) (k, fl ((a i)⁻¹ • z))) L (𝓝 z) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun i => norm_nonneg _)
        (hnear.mono fun i h => (h z).1) hK0)
    refine ((hG z).comp (tendsto_id.prodMk h1)).congr' ?_
    have h2 : ∀ᶠ i in L, ‖z‖ + 1 ≤ B₀ / a i := by
      have := ((tendsto_inv_atTop ha).const_mul_atTop hB).eventually_ge_atTop (‖z‖ + 1)
      simpa [div_eq_mul_inv] using this
    filter_upwards [hnear, h2, hS, hK0.eventually (gt_mem_nhds one_pos)] with i h3 h4 h5 h6
    have h7 := h5 (k, fl ((a i)⁻¹ • z)) (by linarith [(h3 z).2])
    exact (ite_eq_left h7).symm

include b ha hW hX hB hS hG hC hc hGb in
/-- the Riemann sums over the retained sites -/
theorem tendsto_riemann_family {om : Fin N → ℝ} (hom : ∑ k, om k = 1) :
    Tendsto (fun i => ∑ j ∈ S i, siteMass 𝓛 (a i) (om j.1) * G i (nodeSite (a i) (w' i) (X i) j)) L
      (𝓝 (gaussConst V * ∫ z, G₀ z)) := by
  classical
  have h1 := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_riemann_node_family b ha hW hX hB hS hG hC hc hGb k).const_mul (gaussConst V * om k)
  have h2 : ∑ k, gaussConst V * om k * ∫ z, G₀ z = gaussConst V * ∫ z, G₀ z := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hom, mul_one]
  rw [h2] at h1
  refine h1.congr fun i => ?_
  have h3 : ∑ j ∈ S i, siteMass 𝓛 (a i) (om j.1) * G i (nodeSite (a i) (w' i) (X i) j) =
      ∑ k, ∑ j ∈ (S i).filter (fun j => j.1 = k), siteMass 𝓛 (a i) (om j.1) * G i (nodeSite (a i) (w' i) (X i) j) :=
    (Finset.sum_fiberwise _ _ _).symm
  rw [h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_bij (fun l _ => (k, l)) (fun l hl => ?_) (fun l _ l' _ h => (Prod.mk.inj h).2) (fun j hj => ?_)
    fun l _ => by rw [siteMass_eq]
  · exact Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hl, rfl⟩
  · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hj
    exact ⟨j.2, Finset.mem_preimage.2 (by rw [← h5]; exact h4), by rw [← h5]⟩

omit hG hGb in
include b ha hW hX hB hS hC hc in
/-- the Riemann sums of complex functions -/
theorem tendsto_riemann_complex {om : Fin N → ℝ} (hom : ∑ k, om k = 1) {G : ι → V → ℂ} {G₀ : V → ℂ}
    (hG : ∀ z, Tendsto (fun q : ι × V => G q.1 q.2) (L ×ˢ 𝓝 z) (𝓝 (G₀ z)))
    (hGb : ∀ᶠ i in L, ∀ z, ‖G i z‖ ≤ C * Real.exp (-(c * ‖z‖ ^ 2))) (hG₀ : Integrable G₀) :
    Tendsto (fun i => ∑ j ∈ S i, (siteMass 𝓛 (a i) (om j.1) : ℂ) * G i (nodeSite (a i) (w' i) (X i) j)) L
      (𝓝 (gaussConst V * ∫ z, G₀ z)) := by
  have h1 := tendsto_riemann_family b ha hW hX hB hS (G := fun i z => (G i z).re) (G₀ := fun z => (G₀ z).re)
    (fun z => (Complex.continuous_re.tendsto _).comp (hG z)) hC hc
    (hGb.mono fun i h z => (Complex.abs_re_le_norm _).trans (h z)) hom
  have h2 := tendsto_riemann_family b ha hW hX hB hS (G := fun i z => (G i z).im) (G₀ := fun z => (G₀ z).im)
    (fun z => (Complex.continuous_im.tendsto _).comp (hG z)) hC hc
    (hGb.mono fun i h z => (Complex.abs_im_le_norm _).trans (h z)) hom
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
  have h4 : ((gaussConst V * ∫ z, (G₀ z).re : ℝ) : ℂ) + ((gaussConst V * ∫ z, (G₀ z).im : ℝ) : ℂ) * Complex.I =
      gaussConst V * ∫ z, G₀ z := by
    have h5 := integral_re_add_im hG₀
    simp only [Complex.coe_algebraMap, RCLike.I_to_complex, RCLike.re_to_complex, RCLike.im_to_complex] at h5
    rw [← h5]; push_cast; ring
  rw [h4] at h3
  refine h3.congr fun i => ?_
  simp only [Function.comp]
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Complex.re_add_im (G i (nodeSite (a i) (w' i) (X i) j))]
  push_cast; ring
end SGF
