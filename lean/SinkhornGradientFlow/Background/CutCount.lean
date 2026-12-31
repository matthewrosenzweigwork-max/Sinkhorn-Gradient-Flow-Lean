module
public import SinkhornGradientFlow.Background.CutSum
public import SinkhornGradientFlow.Background.RiemannSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Counting the sites

Support for the geometry of the array (manuscript, l. 6348-6358 and l. 10058-10063). A sum over the sites with the masses
of the array is at most an integral, for all displacements of the nodes and all motions of size at most `a`. The constants
depend on the lattice, on the weights and on a bound `W` of the nodes only. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ}

/-- a real series from the bound of the extended series -/
theorem summable_of_ennreal {ι : Type*} {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) {B : ℝ} (hB : 0 ≤ B) (h : ∑' j, ENNReal.ofReal (f j) ≤ ENNReal.ofReal B) :
    Summable f ∧ ∑' j, f j ≤ B := by
  have h1 : ∀ s : Finset ι, ∑ j ∈ s, f j ≤ B := fun s => by
    have h2 := (sum_le_tsum s).trans h
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hf j] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 h2
  exact ⟨summable_of_sum_le hf h1, Real.tsum_le_of_sum_le hf h1⟩

/-- sums over the lattice are integrals over the cells -/
theorem exists_cells (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] : ∃ (fl : E d → 𝓛) (C : ℝ), 0 ≤ C ∧ (∀ z, ‖z - fl z‖ ≤ C) ∧
    ∀ a : ℝ, 0 < a → ∀ h : 𝓛 → ℝ≥0∞, ENNReal.ofReal (a ^ d * ZLattice.covolume 𝓛) * ∑' l, h l = ∫⁻ z, h (fl (a⁻¹ • z)) := by
  have : Module.Free ℤ 𝓛 := ZLattice.module_free ℝ 𝓛
  have : Module.Finite ℤ 𝓛 := ZLattice.module_finite ℝ 𝓛
  obtain ⟨fl, C, hfl, hC, hd, hcell⟩ := exists_floor (Module.Free.chooseBasis ℤ 𝓛)
  have : Countable 𝓛 := inferInstance
  refine ⟨fl, C, hC, hd, fun a ha h => ?_⟩
  have hm : Measurable fun z : E d => fl (a⁻¹ • z) := hfl.comp (measurable_const_smul _)
  have h1 : (volume : Measure (E d)).map (fun z => fl (a⁻¹ • z)) = ENNReal.ofReal (a ^ d * ZLattice.covolume 𝓛) • Measure.count := by
    refine Measure.ext_of_singleton fun l => ?_
    rw [Measure.map_apply hm (measurableSet_singleton l), smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    have h2 : (fun z : E d => fl (a⁻¹ • z)) ⁻¹' {l} = (a⁻¹ • ·) ⁻¹' (fl ⁻¹' {l}) := rfl
    rw [h2, Measure.addHaar_preimage_smul _ (inv_ne_zero ha.ne'), hcell, ← ENNReal.ofReal_mul (abs_nonneg _), finrank_euclideanSpace_fin]
    congr 2
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [← lintegral_map (measurable_of_countable h) hm, h1, lintegral_smul_measure, lintegral_count, smul_eq_mul]

omit [IsZLattice ℝ 𝓛] in
theorem finite_ball (w : Fin N → E d) {a : ℝ} (ha : 0 < a) (ρ : ℝ) : {j | ‖pos 𝓛 w a j‖ ≤ ρ}.Finite := by
  have h1 : ∀ k, {l : 𝓛 | ‖pos 𝓛 w a (k, l)‖ ≤ ρ}.Finite := fun k => by
    have hcl : IsClosed (𝓛 : Set (E d)) := AddSubgroup.isClosed_of_discreteTopology (U := 𝓛.toAddSubgroup)
    have : DiscreteTopology (𝓛 : Set (E d)) := ‹DiscreteTopology 𝓛›
    have h2 := (Metric.finite_isBounded_inter_isClosed (s := (𝓛 : Set (E d))) ⟨this⟩ (Metric.isBounded_closedBall (x := (0 : E d)) (r := ρ / a + ‖w k‖)) hcl)
    refine (h2.preimage (f := fun l : 𝓛 => (l : E d)) Subtype.val_injective.injOn).subset fun l hl => ⟨?_, l.2⟩
    rw [mem_closedBall_zero_iff]
    simp only [mem_ofPred_eq, pos, norm_smul, Real.norm_of_nonneg ha.le] at hl
    have h3 : ‖w k + (l : E d)‖ ≤ ρ / a := by rwa [le_div_iff₀' ha]
    have h4 := norm_sub_le (w k + (l : E d)) (w k)
    rw [add_sub_cancel_left] at h4
    linarith
  refine (Set.finite_iUnion fun k => (h1 k).image fun l => (k, l)).subset fun j hj => ?_
  exact mem_iUnion.2 ⟨j.1, j.2, hj, rfl⟩

section
variable (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1) (W : ℝ)
include hom h1

/-- sums over the sites are bounded by integrals: `h j ≤ H z` for all `z` within `C a` of the site `j` -/
theorem sum_le_lintegral : ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → 0 < a → (∀ j, ‖X j‖ ≤ a) →
    ∀ (h : Fin N × 𝓛 → ℝ≥0∞) (H : E d → ℝ≥0∞), (∀ j z, ‖z - (pos 𝓛 w a j + X j)‖ ≤ C * a → h j ≤ H z) →
      ∑' j, ENNReal.ofReal (mass 𝓛 om a j) * h j ≤ ∫⁻ z, H z := by
  obtain ⟨fl, C, hC, hd, hc⟩ := exists_cells 𝓛
  refine ⟨C + |W| + 1, by positivity, fun w a X hw ha hX h H hH => ?_⟩
  have h2 : ∀ k, ENNReal.ofReal (a ^ d * ZLattice.covolume 𝓛) * ∑' l, h (k, l) ≤ ∫⁻ z, H z := fun k => by
    rw [hc a ha]
    refine lintegral_mono fun z => hH _ z ?_
    have e : z - (pos 𝓛 w a (k, fl (a⁻¹ • z)) + X (k, fl (a⁻¹ • z))) = a • (a⁻¹ • z - fl (a⁻¹ • z)) - a • w k - X (k, fl (a⁻¹ • z)) := by
      rw [pos, smul_sub, smul_inv_smul₀ ha.ne', smul_add]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_sub_le (a • (a⁻¹ • z - (fl (a⁻¹ • z) : E d))) (a • w k)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le] at h3
    have h4 := mul_le_mul_of_nonneg_left (hd (a⁻¹ • z)) ha.le
    have h5 := mul_le_mul_of_nonneg_left ((hw k).trans (le_abs_self W)) ha.le
    have h6 := hX (k, fl (a⁻¹ • z))
    nlinarith
  have hcov := (ZLattice.covolume_pos 𝓛).le
  calc _ = ∑ k, ENNReal.ofReal (om k) * (ENNReal.ofReal (a ^ d * ZLattice.covolume 𝓛) * ∑' l, h (k, l)) := by
        have e : ∑' j, ENNReal.ofReal (mass 𝓛 om a j) * h j = ∑' (k) (l), ENNReal.ofReal (mass 𝓛 om a (k, l)) * h (k, l) :=
          tsum_prod (f := fun k l => ENNReal.ofReal (mass 𝓛 om a (k, l)) * h (k, l))
        rw [e, tsum_fintype]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun l => ?_
        rw [mass, ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm (ENNReal.ofReal (om k))]
    _ ≤ ∑ k, ENNReal.ofReal (om k) * ∫⁻ z, H z := by gcongr with k; exact h2 k
    _ = _ := by rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => hom k, h1, ENNReal.ofReal_one, one_mul]

/-- the weights at any scale `t ≥ a` -/
theorem sum_weight_scale : ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → 0 < a → (∀ j, ‖X j‖ ≤ a) →
    ∀ (t : ℝ) (y : E d), a ≤ t → (Summable fun j => mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w a j + X j)‖ / t)⁻¹ ^ (d + 1)) ∧
      ∑' j, mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w a j + X j)‖ / t)⁻¹ ^ (d + 1) ≤ C * t ^ d := by
  obtain ⟨C, hC, h⟩ := sum_le_lintegral (𝓛 := 𝓛) hom h1 W
  have hint : Integrable fun z : E d => (1 + ‖z‖)⁻¹ ^ (d + 1) := by
    have h2 := integrable_one_add_norm (E := E d) (μ := volume) (r := (d + 1 : ℕ)) (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    refine h2.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  set I := ∫ z : E d, (1 + ‖z‖)⁻¹ ^ (d + 1) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => by positivity
  refine ⟨(1 + C) ^ (d + 1) * I + 1, by positivity, fun w a X hw ha hX t y hat => ?_⟩
  have ht : 0 < t := ha.trans_le hat
  have h3 : ∫⁻ z, ENNReal.ofReal ((1 + C) ^ (d + 1) * (1 + ‖y - z‖ / t)⁻¹ ^ (d + 1)) = ENNReal.ofReal ((1 + C) ^ (d + 1) * I * t ^ d) := by
    have h4 : ∀ z, (1 + ‖y - z‖ / t)⁻¹ ^ (d + 1) = (fun x : E d => (1 + ‖t⁻¹ • x‖)⁻¹ ^ (d + 1)) (y - z) := fun z => by
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), div_eq_inv_mul]
    have h5 : Integrable fun x : E d => (1 + ‖t⁻¹ • x‖)⁻¹ ^ (d + 1) := hint.comp_smul (inv_ne_zero ht.ne')
    rw [← ofReal_integral_eq_lintegral_ofReal ((Integrable.congr (h5.comp_sub_left y) (ae_of_all _ fun z => (h4 z).symm)).const_mul _)
      (ae_of_all _ fun z => by positivity), integral_const_mul]
    congr 1
    simp_rw [h4]
    rw [integral_sub_left_eq_self (fun x : E d => (1 + ‖t⁻¹ • x‖)⁻¹ ^ (d + 1)) volume y,
      Measure.integral_comp_smul volume (fun x : E d => (1 + ‖x‖)⁻¹ ^ (d + 1)) t⁻¹, finrank_euclideanSpace_fin,
      inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]
    ring
  have h6 := h w a X hw ha hX (fun j => ENNReal.ofReal ((1 + ‖y - (pos 𝓛 w a j + X j)‖ / t)⁻¹ ^ (d + 1)))
    (fun z => ENNReal.ofReal ((1 + C) ^ (d + 1) * (1 + ‖y - z‖ / t)⁻¹ ^ (d + 1))) fun j z hz => ENNReal.ofReal_le_ofReal (by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      have h7 : ‖y - z‖ ≤ ‖y - (pos 𝓛 w a j + X j)‖ + C * t := by
        have := norm_sub_le (y - (pos 𝓛 w a j + X j)) (z - (pos 𝓛 w a j + X j))
        rw [sub_sub_sub_cancel_right] at this
        nlinarith
      have h8 : ‖y - z‖ / t ≤ ‖y - (pos 𝓛 w a j + X j)‖ / t + C := by
        rw [div_add' _ _ _ ht.ne']; gcongr
      have : 0 ≤ ‖y - (pos 𝓛 w a j + X j)‖ / t := by positivity
      nlinarith)
  rw [h3] at h6
  have h9 := summable_of_ennreal (f := fun j => mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w a j + X j)‖ / t)⁻¹ ^ (d + 1)) (B := (1 + C) ^ (d + 1) * I * t ^ d)
    (fun j => mul_nonneg (mass_nonneg hom ha.le j) (by positivity)) (by positivity)
    (by simp_rw [ENNReal.ofReal_mul (mass_nonneg hom ha.le _)]; exact h6)
  exact ⟨h9.1, h9.2.trans (by have := pow_pos ht d; nlinarith)⟩

/-- all motions of the array are spread, with one bound -/
theorem exists_spread : ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → 0 < a → a ≤ 1 → (∀ j, ‖X j‖ ≤ a) →
    Spread (mass 𝓛 om a) (fun j => pos 𝓛 w a j + X j) C := by
  obtain ⟨C, hC, h⟩ := sum_weight_scale (𝓛 := 𝓛) hom h1 W
  exact ⟨C, hC, fun w a X hw ha ha1 hX => .mk (mass_nonneg hom ha.le) fun y => by simpa using h w a X hw ha hX 1 y ha1⟩

theorem sum_weight_le : ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → 0 < a → (∀ j, ‖X j‖ ≤ a) → ∀ y : E d,
    ((Summable fun j => mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w a j + X j)‖ / a)⁻¹ ^ (d + 1)) ∧
      ∑' j, mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w a j + X j)‖ / a)⁻¹ ^ (d + 1) ≤ C * a ^ d) ∧
      (a ≤ 1 → (Summable fun j => mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w a j + X j)‖)⁻¹ ^ (d + 1)) ∧
        ∑' j, mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w a j + X j)‖)⁻¹ ^ (d + 1) ≤ C) := by
  obtain ⟨C, hC, h⟩ := sum_weight_scale (𝓛 := 𝓛) hom h1 W
  exact ⟨C, hC, fun w a X hw ha hX y => ⟨h w a X hw ha hX a y le_rfl, fun ha1 => by simpa using h w a X hw ha hX 1 y ha1⟩⟩

/-- the mass of the sites in a ball -/
theorem mass_ball_le : ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin N → E d) (a : ℝ) (X : Fin N × 𝓛 → E d), (∀ k, ‖w k‖ ≤ W) → 0 < a → (∀ j, ‖X j‖ ≤ a) →
    ∀ (y : E d) (ρ : ℝ) (F : Finset (Fin N × 𝓛)), 0 ≤ ρ → (∀ j ∈ F, ‖pos 𝓛 w a j + X j - y‖ ≤ ρ) → ∑ j ∈ F, mass 𝓛 om a j ≤ C * (ρ + a) ^ d := by
  classical
  obtain ⟨C, hC, h⟩ := sum_le_lintegral (𝓛 := 𝓛) hom h1 W
  set v := (volume : Measure (E d)).real (Metric.ball 0 1) with hv
  refine ⟨(1 + C) ^ d * v + 1, by positivity, fun w a X hw ha hX y ρ F hρ hF => ?_⟩
  have h2 := h w a X hw ha hX (fun j => if j ∈ F then 1 else 0) ((Metric.closedBall y (ρ + C * a)).indicator 1) fun j z hz => by
    split_ifs with hj
    · rw [indicator_of_mem]
      · exact le_rfl
      · rw [mem_closedBall_iff_norm]
        have := norm_add_le (z - (pos 𝓛 w a j + X j)) (pos 𝓛 w a j + X j - y)
        rw [sub_add_sub_cancel] at this
        linarith [hF j hj]
    · exact zero_le
  rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet, Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
    tsum_eq_sum (s := F) fun j hj => by simp [hj]] at h2
  have h3 : ∑ j ∈ F, ENNReal.ofReal (mass 𝓛 om a j) * (if j ∈ F then 1 else 0) = ENNReal.ofReal (∑ j ∈ F, mass 𝓛 om a j) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mass_nonneg hom ha.le j]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj, mul_one]
  rw [h3, ← ofReal_measureReal (measure_ball_lt_top.ne), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  calc _ ≤ (ρ + C * a) ^ d * v := h2
    _ ≤ ((1 + C) * (ρ + a)) ^ d * v := by gcongr; nlinarith [mul_nonneg hC.le hρ]
    _ = (1 + C) ^ d * v * (ρ + a) ^ d := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; linarith

/-- a site of positive mass near every point -/
theorem exists_site_near : ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin N → E d) (a : ℝ), (∀ k, ‖w k‖ ≤ W) → 0 < a → ∀ y : E d, ∃ j : Fin N × 𝓛, 0 < om j.1 ∧ ‖pos 𝓛 w a j - y‖ ≤ C * a := by
  obtain ⟨fl, C, hC, hd, -⟩ := exists_cells 𝓛
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < om k := by
    by_contra! h
    have := Finset.sum_nonpos h
    rw [h1] at this; linarith
  refine ⟨C + 1, by positivity, fun w a _ ha y => ⟨(k, fl (a⁻¹ • y - w k)), hk, ?_⟩⟩
  have e : pos 𝓛 w a (k, fl (a⁻¹ • y - w k)) - y = -(a • ((a⁻¹ • y - w k) - fl (a⁻¹ • y - w k))) := by
    rw [pos, smul_sub, smul_sub, smul_inv_smul₀ ha.ne', smul_add]; abel
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg ha.le]
  nlinarith [hd (a⁻¹ • y - w k)]
end
end SGF.Cut
