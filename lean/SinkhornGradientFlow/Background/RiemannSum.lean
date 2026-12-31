module
public import SinkhornGradientFlow.Background.ArrayError

/-! # Riemann sums over the arrays

Support for Proposition 5.5 (manuscript, Section 5.4, "Convergence", line 6660): the sums of a continuous function with
Gaussian decay over the retained sites, with the masses of the sites, tend to the Gaussian constant times its integral. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] {N : ℕ} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

/-- a measurable map to the lattice at bounded distance, with cells of the volume of the lattice -/
theorem exists_floor (b : Module.Basis κ ℤ 𝓛) : ∃ (fl : V → 𝓛) (C : ℝ), Measurable fl ∧ 0 ≤ C ∧ (∀ z, ‖z - fl z‖ ≤ C) ∧
    ∀ l : 𝓛, volume (fl ⁻¹' {l}) = ENNReal.ofReal (ZLattice.covolume 𝓛) := by
  classical
  have : Countable 𝓛 := inferInstance
  set B := b.ofZLatticeBasis ℝ 𝓛
  have hspan : Submodule.span ℤ (Set.range B) = 𝓛 := b.ofZLatticeBasis_span ℝ 𝓛
  have hmem : ∀ z, (ZSpan.floor B z : V) ∈ 𝓛 := fun z => by
    have h1 := (ZSpan.floor B z).2
    exact hspan ▸ h1
  let fl : V → 𝓛 := fun z => ⟨ZSpan.floor B z, hmem z⟩
  have hfl : ∀ l : 𝓛, fl ⁻¹' {l} = (fun z => z + -(l : V)) ⁻¹' ZSpan.fundamentalDomain B := fun l => by
    have hl : (l : V) ∈ Submodule.span ℤ (Set.range B) := by rw [hspan]; exact l.2
    ext z
    rw [mem_preimage, mem_singleton_iff, mem_preimage, ← ZSpan.fract_eq_self, ZSpan.fract_add_ZSpan B z (neg_mem hl),
      ZSpan.fract_apply, sub_eq_add_neg, add_right_inj, neg_inj, Subtype.ext_iff]
  have hcov : volume (ZSpan.fundamentalDomain B) = ENNReal.ofReal (ZLattice.covolume 𝓛) := by
    have h1 := ZLattice.isAddFundamentalDomain b (volume : Measure V)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain 𝓛 volume h1]
    exact (ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded B).measure_lt_top.ne).symm
  refine ⟨fl, ∑ i, ‖B i‖, measurable_to_countable' fun l => ?_, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun z => ZSpan.norm_fract_le B z, fun l => ?_⟩
  · rw [hfl]; exact (measurable_add_const _) (ZSpan.fundamentalDomain_measurableSet B)
  · rw [hfl, measure_preimage_add_right, hcov]

omit [MeasurableSpace V] [BorelSpace V] [IsZLattice ℝ 𝓛] [DiscreteTopology 𝓛] in
theorem siteMass_eq [MeasurableSpace V] [BorelSpace V] (a t : ℝ) :
    siteMass 𝓛 a t = gaussConst V * t * (a ^ Module.finrank ℝ V * ZLattice.covolume 𝓛) := by
  have h1 : (√(2 * π))⁻¹ ^ Module.finrank ℝ V = gaussConst V := by
    have h2 : (0 : ℝ) < 2 * π := by positivity
    rw [gaussConst, Real.sqrt_eq_rpow, ← Real.rpow_neg h2.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    congr 1; ring
  rw [siteMass, latticeMass, ← h1, div_eq_mul_inv, mul_pow]; ring

section floor
variable {fl : V → 𝓛} (hfl : Measurable fl) (hcell : ∀ l : 𝓛, volume (fl ⁻¹' {l}) = ENNReal.ofReal (ZLattice.covolume 𝓛))

include hfl hcell in
/-- a finite sum over the lattice as an integral -/
theorem sum_eq_integral_floor {a : ℝ} (ha : 0 < a) (S : Finset 𝓛) {h : 𝓛 → ℝ} (hS : ∀ l ∉ S, h l = 0) :
    (a ^ Module.finrank ℝ V * ZLattice.covolume 𝓛) * ∑ l ∈ S, h l = ∫ z, h (fl (a⁻¹ • z)) := by
  have : Countable 𝓛 := inferInstance
  have hm : Measurable fun z : V => fl (a⁻¹ • z) := hfl.comp (measurable_const_smul _)
  have hv : 0 ≤ a ^ Module.finrank ℝ V * ZLattice.covolume 𝓛 := mul_nonneg (by positivity) (ZLattice.covolume_pos 𝓛).le
  have h1 : (volume : Measure V).map (fun z => fl (a⁻¹ • z)) =
      ENNReal.ofReal (a ^ Module.finrank ℝ V * ZLattice.covolume 𝓛) • Measure.count := by
    refine Measure.ext_of_singleton fun l => ?_
    rw [Measure.map_apply hm (measurableSet_singleton l), smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    have h2 : (fun z : V => fl (a⁻¹ • z)) ⁻¹' {l} = (a⁻¹ • ·) ⁻¹' (fl ⁻¹' {l}) := rfl
    rw [h2, Measure.addHaar_preimage_smul _ (inv_ne_zero ha.ne'), hcell, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 2
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  have h3 : ∫ z, h (fl (a⁻¹ • z)) = ∫ l, h l ∂((volume : Measure V).map fun z => fl (a⁻¹ • z)) :=
    (integral_map hm.aemeasurable (measurable_of_countable h).aestronglyMeasurable).symm
  rw [h3, h1, integral_smul_measure, ENNReal.toReal_ofReal hv, smul_eq_mul]
  congr 1
  have h4 : Summable fun l => ‖h l‖ := summable_of_ne_finset_zero (s := S) fun l hl => by rw [hS l hl, norm_zero]
  rw [integral_count_eq_tsum h4, tsum_eq_sum hS]
end floor

variable (b : Module.Basis κ ℤ 𝓛) {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0))
  {w' : ι → Fin N → V} {X : ι → Fin N × 𝓛 → V} {S : ι → Finset (Fin N × 𝓛)} {W B₀ : ℝ}
  (hW : ∀ᶠ i in L, ∀ k, ‖w' i k‖ ≤ W) (hX : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ a i) (hB : 0 < B₀)
  (hS : ∀ᶠ i in L, ∀ j : Fin N × 𝓛, ‖a i • (w' i j.1 + (j.2 : V))‖ ≤ B₀ / a i → j ∈ S i)
  {G : V → ℝ} (hG : Continuous G) {C c : ℝ} (hc : 0 < c) (hGb : ∀ z, |G z| ≤ C * Real.exp (-(c * ‖z‖ ^ 2)))

include b ha hW hX hB hS hG hc hGb in
/-- the Riemann sum for one node of the cubature -/
theorem tendsto_riemann_node (k : Fin N) : Tendsto (fun i => (a i ^ Module.finrank ℝ V * ZLattice.covolume 𝓛) *
    ∑ l ∈ (S i).preimage (fun l => (k, l)) (Prod.mk_right_injective k).injOn, G (nodeSite (a i) (w' i) (X i) (k, l)))
      L (𝓝 (∫ z, G z)) := by
  classical
  obtain ⟨fl, C₁, hfl, hC₁, hdist, hcell⟩ := exists_floor b
  have : Countable 𝓛 := inferInstance
  let h : ι → 𝓛 → ℝ := fun i l => if (k, l) ∈ S i then G (nodeSite (a i) (w' i) (X i) (k, l)) else 0
  have hsum : ∀ᶠ i in L, (a i ^ Module.finrank ℝ V * ZLattice.covolume 𝓛) *
      ∑ l ∈ (S i).preimage (fun l => (k, l)) (Prod.mk_right_injective k).injOn, G (nodeSite (a i) (w' i) (X i) (k, l)) =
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
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hGb 0)
    simpa using this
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
  · filter_upwards [hnear, eventually_lt ha one_pos, eventually_pos ha, hW0] with i h1 h2 h3 h4
    refine ae_of_all _ fun z => ?_
    simp only [h]
    split_ifs with h5
    · refine (hGb _).trans ?_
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
    refine ((hG.tendsto z).comp h1).congr' ?_
    have h2 : ∀ᶠ i in L, ‖z‖ + 1 ≤ B₀ / a i := by
      have := ((tendsto_inv_atTop ha).const_mul_atTop hB).eventually_ge_atTop (‖z‖ + 1)
      simpa [div_eq_mul_inv] using this
    filter_upwards [hnear, h2, hS, hK0.eventually (gt_mem_nhds one_pos)] with i h3 h4 h5 h6
    have h7 := h5 (k, fl ((a i)⁻¹ • z)) (by linarith [(h3 z).2])
    exact (ite_eq_left h7).symm

include b ha hW hX hB hS hG hc hGb in
/-- the Riemann sums over the retained sites -/
theorem tendsto_riemann_sites {om : Fin N → ℝ} (hom : ∑ k, om k = 1) :
    Tendsto (fun i => ∑ j ∈ S i, siteMass 𝓛 (a i) (om j.1) * G (nodeSite (a i) (w' i) (X i) j)) L
      (𝓝 (gaussConst V * ∫ z, G z)) := by
  classical
  have h1 := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_riemann_node b ha hW hX hB hS hG hc hGb k).const_mul (gaussConst V * om k)
  have h2 : ∑ k, gaussConst V * om k * ∫ z, G z = gaussConst V * ∫ z, G z := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hom, mul_one]
  rw [h2] at h1
  refine h1.congr fun i => ?_
  have h3 : ∑ j ∈ S i, siteMass 𝓛 (a i) (om j.1) * G (nodeSite (a i) (w' i) (X i) j) =
      ∑ k, ∑ j ∈ (S i).filter (fun j => j.1 = k), siteMass 𝓛 (a i) (om j.1) * G (nodeSite (a i) (w' i) (X i) j) :=
    (Finset.sum_fiberwise _ _ _).symm
  rw [h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_bij (fun l _ => (k, l)) (fun l hl => ?_) (fun l _ l' _ h => (Prod.mk.inj h).2) (fun j hj => ?_)
    fun l _ => by rw [siteMass_eq]
  · exact Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hl, rfl⟩
  · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hj
    exact ⟨j.2, Finset.mem_preimage.2 (by rw [← h5]; exact h4), by rw [← h5]⟩
end SGF
