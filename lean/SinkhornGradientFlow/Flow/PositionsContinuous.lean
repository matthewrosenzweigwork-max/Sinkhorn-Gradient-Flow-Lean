module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Flow.Continuity

/-! # The labelled positions depend continuously on the steps and the two samples

Manuscript, l. 8748–8751: the velocity at the particles is continuous in both samples, by the continuity of the conditional means in
the laws of random variables on finite uniform spaces; so a lower bound over all rational steps is a lower bound over all steps. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StartText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : ℕ}

/-- the uniform law on the labels -/
private def unif (N : ℕ) : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac i

private theorem unif_apply (N : ℕ) (s : Set (Fin N)) : unif N s = (N : ℝ≥0∞)⁻¹ * ∑ i, Measure.dirac i s := by
  simp [unif]

private instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (unif N) :=
  ⟨by simp [unif_apply, ENNReal.inv_mul_cancel, NeZero.ne N]⟩

private theorem eNorm_le_eLpNorm_unif {N : ℕ} [NeZero N] (f : Fin N → V) (i : Fin N) :
    ‖f i‖ₑ ≤ (N : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 (unif N) := by
  have hN : (N : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne N]
  have h1 : (N : ℝ≥0∞)⁻¹ • Measure.dirac i ≤ unif N := by
    refine Measure.le_iff.2 fun s _ => ?_
    rw [unif_apply, smul_apply, smul_eq_mul]
    gcongr
    exact Finset.single_le_sum (f := fun i => Measure.dirac i s) (fun _ _ => zero_le) (Finset.mem_univ i)
  have h2 := eLpNorm_mono_measure (p := 2) f h1
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ aestronglyMeasurable_dirac, eLpNorm_dirac _ _ two_ne_zero] at h2
  have h3 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [h3, smul_eq_mul] at h2
  calc ‖f i‖ₑ = (N : ℝ≥0∞) ^ (1 / 2 : ℝ) * ((N : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) * ‖f i‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel hN (by simp), ENNReal.one_rpow, one_mul]
    _ ≤ _ := by gcongr

/-- the labelled points as a random variable on the labels -/
private def label (N : ℕ) [NeZero N] : (Fin N → V) →ₗ[ℝ] Lp V 2 (unif N) where
  toFun x := (MemLp.of_discrete (f := x)).toLp x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coeFn_label {N : ℕ} [NeZero N] (x : Fin N → V) : label N x =ᵐ[unif N] x :=
  MemLp.coeFn_toLp (MemLp.of_discrete (f := x))

private theorem lawOf_label {N : ℕ} [NeZero N] (x : Fin N → V) : lawOf (label N x) = empirical x := by
  refine PTwo.ext_meas ?_
  rw [lawOf_meas, Measure.map_congr (coeFn_label x), empirical_meas, empiricalMeasure, unif, Measure.map_smul _ (by fun_prop),
    ← Measure.mapₗ_apply_of_measurable (by fun_prop), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.mapₗ_apply_of_measurable (by fun_prop), Measure.map_dirac' (by fun_prop)]

private theorem continuous_label (N : ℕ) [NeZero N] : Continuous (label (V := V) N) := LinearMap.continuous_of_finiteDimensional _

theorem continuous_condMean_empirical (ε : Coeff) {N M : ℕ} [NeZero N] [NeZero M] (i : Fin N) :
    Continuous fun z : (Fin N → V) × (Fin M → V) => condMean ε (empirical z.1) (empirical z.2) (z.1 i) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have dX : Tendsto (fun w : (Fin N → V) × (Fin M → V) => ‖label N z.1 - label N w.1‖) (𝓝 z) (𝓝 0) := by
    have := ((continuous_const (y := label N z.1)).sub ((continuous_label N).comp continuous_fst)).norm.tendsto z
    simpa using this
  have dY : Tendsto (fun w : (Fin N → V) × (Fin M → V) => ‖label M z.2 - label M w.2‖) (𝓝 z) (𝓝 0) := by
    have := ((continuous_const (y := label M z.2)).sub ((continuous_label M).comp continuous_snd)).norm.tendsto z
    simpa using this
  have h := tendsto_eLpNorm_condMean_sub (L := 𝓝 z) (l₁ := fun _ => unif N) (l₂ := fun _ => unif M) (ε := ε) (εn := fun _ => ε)
    tendsto_const_nhds (X := fun _ => label N z.1) (X' := fun w => label N w.1) (Y := fun _ => label M z.2) (Y' := fun w => label M w.2)
    (fun _ => lawOf_label z.1) (fun _ => lawOf_label z.2) dX dY
  have h2 : Tendsto (fun w : (Fin N → V) × (Fin M → V) => (N : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm (fun j => condMean ε (empirical z.1) (empirical z.2) (z.1 j) -
      condMean ε (empirical w.1) (empirical w.2) (w.1 j)) 2 (unif N)) (𝓝 z) (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞) ^ (1 / 2 : ℝ)) h (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)))
    rw [mul_zero] at h3
    refine h3.congr fun w => ?_
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_label z.1, coeFn_label w.1] with j h4 h5
    rw [lawOf_label, lawOf_label, h4, h5]
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun w => ?_)
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact eNorm_le_eLpNorm_unif (fun j => condMean ε (empirical z.1) (empirical z.2) (z.1 j) - condMean ε (empirical w.1) (empirical w.2) (w.1 j)) i

theorem continuous_particles (ε : Coeff) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) :
    Continuous fun z : (ℕ → ℝ) × (Fin N → V) × (Fin M → V) => particles ε (empirical z.2.2) z.1 z.2.1 k := by
  induction k with
  | zero => exact continuous_fst.comp continuous_snd
  | succ k ih =>
    refine continuous_pi fun i => ?_
    have h1 := (continuous_condMean_empirical (V := V) ε (M := M) i).comp (ih.prodMk (continuous_snd.comp continuous_snd))
    have h2 := (continuous_condMean_empirical (V := V) ε (M := N) i).comp (ih.prodMk ih)
    exact ((continuous_apply i).comp ih).add (((continuous_apply k).comp continuous_fst).smul (h1.sub h2))

theorem continuous_gap_empirical {φ : V → ℝ} (hφ : Continuous φ) (p : PTwo V) (N : ℕ) [NeZero N] :
    Continuous fun x : Fin N → V => gap φ (empirical x) p := by
  have h : ∀ x : Fin N → V, ∫ y, φ y ∂(empirical x).meas = (N : ℝ)⁻¹ * ∑ i, φ (x i) := fun x => by
    rw [empirical_meas, empiricalMeasure, integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
    simp [integral_dirac]
  simp only [gap, h]
  fun_prop

theorem continuous_gap_iterate (ε : Coeff) {N M : ℕ} [NeZero N] [NeZero M] {φ : V → ℝ} (hφ : Continuous φ) (p : PTwo V) (x : Fin N → V)
    (y : Fin M → V) (k : ℕ) : Continuous fun h : ℕ → ℝ => gap φ (iterate ε (empirical y) h (empirical x) k) p := by
  have h1 : (fun h : ℕ → ℝ => gap φ (iterate ε (empirical y) h (empirical x) k) p) =
      fun h => gap φ (empirical (particles ε (empirical y) h x k)) p := funext fun h => by rw [iterate_empirical]
  have h2 : Continuous fun h : ℕ → ℝ => particles ε (empirical y) h x k :=
    (continuous_particles ε N M k).comp (g := fun z : (ℕ → ℝ) × (Fin N → V) × (Fin M → V) => particles ε (empirical z.2.2) z.1 z.2.1 k)
      (f := fun h => (h, x, y)) (by fun_prop)
  rw [h1]
  exact (continuous_gap_empirical hφ p N).comp h2

/-- **l. 8748–8751**: for a fixed number of steps the positions depend continuously on the steps and the two samples; so a lower bound over
all rational steps is a lower bound over all steps -/
theorem positions_continuous (ε : Coeff) (N M : ℕ) [NeZero N] [NeZero M] :
    ∃ X : ℕ → (ℕ → ℝ) × (Fin N → V) × (Fin M → V) → Fin N → V, (∀ k, Continuous (X k)) ∧
      (∀ k h x y, iterate ε (empirical y) h (empirical x) k = empirical (X k (h, x, y))) ∧
      ∀ φ : V → ℝ, Continuous φ → ∀ (p : PTwo V) (x : Fin N → V) (y : Fin M → V) (h₀ c : ℝ),
        (∀ h : ℕ → ℚ, (∀ j, 0 < h j ∧ (h j : ℝ) ≤ h₀) → ∀ k,
          c ≤ gap φ (iterate ε (empirical y) (fun j => (h j : ℝ)) (empirical x) k) p) →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, c ≤ gap φ (iterate ε (empirical y) h (empirical x) k) p := by
  have hX : ∀ k (h : ℕ → ℝ) (x : Fin N → V) (y : Fin M → V), iterate ε (empirical y) h (empirical x) k = empirical (particles ε (empirical y) h x k) :=
    fun k h x y => iterate_empirical ε _ h x k
  refine ⟨fun k z => particles ε (empirical z.2.2) z.1 z.2.1 k, continuous_particles ε N M, hX, fun φ hφ p x y h₀ c H h hh k => ?_⟩
  have hr : ∀ n j : ℕ, ∃ r : ℚ, max 0 (h j - 1 / ((n : ℝ) + 1)) < r ∧ (r : ℝ) < h j := fun n j =>
    exists_rat_btwn (max_lt (hh j).1 (sub_lt_self _ (by positivity)))
  choose r hr1 hr2 using hr
  have hlim : Tendsto (fun n j => (r n j : ℝ)) atTop (𝓝 h) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    have h1 : Tendsto (fun n : ℕ => h j - 1 / ((n : ℝ) + 1)) atTop (𝓝 (h j)) := by
      simpa using (tendsto_const_nhds (x := h j)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => (le_max_right _ _).trans (hr1 n j).le) fun n => (hr2 n j).le
  refine ge_of_tendsto (((continuous_gap_iterate ε hφ p x y k).tendsto h).comp hlim) (Eventually.of_forall fun n => ?_)
  exact H (r n) (fun j => ⟨by exact_mod_cast (le_max_left _ _).trans_lt (hr1 n j), (hr2 n j).le.trans (hh j).2⟩) k

end SGF.StartText
