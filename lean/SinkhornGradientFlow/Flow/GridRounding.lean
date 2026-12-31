module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import SinkhornGradientFlow.Flow.SampleMean
import SinkhornGradientFlow.Empirical.SelfSystem
import SinkhornGradientFlow.Plans.Moments

/-! # Rounding a sample to a finite grid

Manuscript, lines 12267–12276: the fourth power of the `W₄` distance of a law to its image on a finite grid, the distance of the images of a law and
of a sample by the errors of the finitely many weights, and the mean of these errors. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

/-- the fourth power of the distance is at most the fourth moment of the difference under any coupling -/
theorem dist_four_le {μ ν : Measure ℝ} {γ : Measure (ℝ × ℝ)} (hc : TauCeti.IsCoupling γ μ ν) :
    wassersteinEDist 4 μ ν ^ 4 ≤ ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 4) ∂γ := by
  refine (pow_le_pow_left₀ zero_le (wassersteinEDist_le hc 4) 4).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (by fun_prop)]
  have : (4 : ℝ≥0∞).toReal = (4 : ℕ) := by norm_num
  rw [this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.rpow_natCast, eNorm_eq_self, edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), Even.pow_abs (by decide)]

/-- rounding with mesh `δ` on `[-A, A]` and to zero outside -/
theorem dist_rounding_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {A δ : ℝ} {π : ℝ → ℝ} (hπ : Measurable π) (hπ1 : ∀ x, |x| ≤ A → |π x - x| ≤ δ)
    (hπ2 : ∀ x, A < |x| → π x = 0) :
    wassersteinEDist 4 μ (μ.map π) ^ 4 ≤ ENNReal.ofReal (δ ^ 4) + ∫⁻ x in {x : ℝ | A < |x|}, ENNReal.ofReal (x ^ 4) ∂μ := by
  have hc : TauCeti.IsCoupling (μ.map fun x => (x, π x)) μ (μ.map π) :=
    isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id μ) ⟨hπ, rfl⟩
  have mA : MeasurableSet {x : ℝ | A < |x|} := measurableSet_lt measurable_const (by fun_prop)
  refine (dist_four_le hc).trans ?_
  rw [lintegral_map (by fun_prop) (by fun_prop), ← lintegral_indicator mA]
  calc ∫⁻ x, ENNReal.ofReal ((x - π x) ^ 4) ∂μ ≤ ∫⁻ x, (ENNReal.ofReal (δ ^ 4) + {x : ℝ | A < |x|}.indicator (fun x => ENNReal.ofReal (x ^ 4)) x) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases h : A < |x|
        · rw [indicator_of_mem (by exact h), hπ2 x h, sub_zero]; exact le_add_self
        · rw [indicator_of_notMem (by exact h), add_zero]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Even.pow_abs (by decide : Even 4) (x - π x), abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) (hπ1 x (not_lt.1 h)) 4
    _ = _ := by rw [lintegral_add_left measurable_const]; simp

/-- two laws rounded to one finite grid: the distance by the errors of the weights -/
theorem dist_rounded_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ} {G : Finset ℝ} (hG : ∀ z ∈ G, |z| ≤ A) {π : ℝ → ℝ}
    (hπ : Measurable π) (hπG : ∀ x, π x ∈ G) :
    wassersteinEDist 4 (μ.map π) (ν.map π) ^ 4 ≤ ENNReal.ofReal ((2 * A) ^ 4) * ∑ z ∈ G, ENNReal.ofReal |μ.real (π ⁻¹' {z}) - ν.real (π ⁻¹' {z})| := by
  set ρ : ℝ → G := fun x => ⟨π x, hπG x⟩ with hρ
  have mρ : Measurable ρ := hπ.subtype_mk
  have p1 : IsProbabilityMeasure (μ.map ρ) := (Measure.isProbabilityMeasure_map_iff mρ.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν.map ρ) := (Measure.isProbabilityMeasure_map_iff mρ.aemeasurable).2 inferInstance
  obtain ⟨γ, hγ, e⟩ := exists_isCoupling_etvDist_eq_two_mul_measure_ne (μ := μ.map ρ) (ν := ν.map ρ) (by simp)
  set S := ∑ z ∈ G, ENNReal.ofReal |μ.real (π ⁻¹' {z}) - ν.real (π ⁻¹' {z})| with hS
  have pt : ∀ z : G, μ.map ρ {z} ≤ ν.map ρ {z} + ENNReal.ofReal |μ.real (π ⁻¹' {(z : ℝ)}) - ν.real (π ⁻¹' {(z : ℝ)})| := fun z => by
    have s : ρ ⁻¹' {z} = π ⁻¹' {(z : ℝ)} := by ext x; simp only [mem_preimage, mem_singleton_iff, hρ, Subtype.ext_iff]
    rw [Measure.map_apply mρ (measurableSet_singleton z), Measure.map_apply mρ (measurableSet_singleton z), s, ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
      ← ENNReal.ofReal_add measureReal_nonneg (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (μ.real (π ⁻¹' {(z : ℝ)}) - ν.real (π ⁻¹' {(z : ℝ)}))])
  have tv : etvDist (μ.map ρ) (ν.map ρ) ≤ 2 * S := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro B _
    have fs : ∀ (m : Measure G), m B = ∑ z ∈ B.toFinite.toFinset, m {z} := fun m => by
      rw [sum_measure_singleton]; simp
    rw [fs, fs]
    refine (Finset.sum_le_sum fun z _ => pt z).trans ?_
    rw [Finset.sum_add_distrib]
    gcongr
    rw [hS, ← Finset.sum_coe_sort G]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [e] at tv
  have off : γ {z | z.1 ≠ z.2} ≤ S := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 tv
  have hc : TauCeti.IsCoupling (γ.map fun z => ((z.1 : ℝ), (z.2 : ℝ))) (μ.map π) (ν.map π) := by
    have a : ∀ m : Measure ℝ, (m.map ρ).map (fun z : G => (z : ℝ)) = m.map π := fun m => by
      rw [Measure.map_map measurable_subtypeVal mρ]; rfl
    refine isCoupling_map_prodMk_of_measurePreserving (f := fun z : G × G => (z.1 : ℝ)) (g := fun z : G × G => (z.2 : ℝ)) ⟨by fun_prop, ?_⟩ ⟨by fun_prop, ?_⟩
    · rw [← a μ, ← hγ.fst_eq, Measure.fst, Measure.map_map measurable_subtypeVal measurable_fst]; rfl
    · rw [← a ν, ← hγ.snd_eq, Measure.snd, Measure.map_map measurable_subtypeVal measurable_snd]; rfl
  refine (dist_four_le hc).trans ?_
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have mD : MeasurableSet {z : G × G | z.1 ≠ z.2} := .of_discrete
  calc ∫⁻ z : G × G, ENNReal.ofReal (((z.1 : ℝ) - z.2) ^ 4) ∂γ ≤ ∫⁻ z, {z : G × G | z.1 ≠ z.2}.indicator (fun _ => ENNReal.ofReal ((2 * A) ^ 4)) z ∂γ := by
        refine lintegral_mono fun z => ?_
        by_cases h : z.1 = z.2
        · simp [h]
        · rw [indicator_of_mem (by exact h)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Even.pow_abs (by decide : Even 4) ((z.1 : ℝ) - z.2)]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
          have := (abs_sub (z.1 : ℝ) z.2); linarith [hG _ z.1.2, hG _ z.2.2]
    _ = ENNReal.ofReal ((2 * A) ^ 4) * γ {z | z.1 ≠ z.2} := by rw [lintegral_indicator_const mD]
    _ ≤ _ := by gcongr

/-- the mean of an average over a sample, for nonnegative functions -/
theorem lintegral_sample_average {r : PTwo ℝ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) (l : ℕ) [NeZero l] : ∫⁻ w, ∫⁻ x, F x ∂(empirical fun i : Fin l => ξ i w).meas ∂Pr = ∫⁻ x, F x ∂r.meas := by
  have a : ∀ i, ∫⁻ w, F (ξ i w) ∂Pr = ∫⁻ x, F x ∂r.meas := fun i => (hξ i).lintegral_comp hF.aemeasurable
  simp only [lintegral_empirical _ hF]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne l))),
    lintegral_finsetSum' (f := fun (i : Fin l) w => F (ξ i w)) _ fun (i : Fin l) _ => hF.comp_aemeasurable (hξ i).aemeasurable, Finset.sum_congr rfl fun (i : Fin l) _ => a i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne l)) (ENNReal.natCast_ne_top l), one_mul]

/-- the errors of the weights are random variables -/
theorem aemeasurable_weight_error {r : PTwo ℝ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, HasLaw (ξ i) r.meas Pr)
    (hi : iIndepFun ξ Pr) {s : Set ℝ} (hs : MeasurableSet s) (l : ℕ) [NeZero l] :
    AEMeasurable (fun w => ENNReal.ofReal |(empirical fun i : Fin l => ξ i w).meas.real s - r.meas.real s|) Pr := by
  have ind (μ : Measure ℝ) : ∫ t, s.indicator (fun _ => (1 : ℝ)) t ∂μ = μ.real s := by
    rw [integral_indicator hs]; simp
  have m := (sample_average_variance hξ hi (f := s.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hs) ((memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet) l).1
  simp only [ind] at m
  exact ((m.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs).ennreal_ofReal

theorem grid_rounding (r : PTwo ℝ) (h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂r.meas < ⊤) (Ω : Type) [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, HasLaw (ξ i) r.meas Pr) (hi : iIndepFun ξ Pr)
    (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ) (G : Finset ℝ) (hG : ∀ z ∈ G, |z| ≤ A) (h0 : (0 : ℝ) ∈ G) (π : ℝ → ℝ)
    (hπ : Measurable π) (hπG : ∀ x, π x ∈ G) (hπ1 : ∀ x, |x| ≤ A → |π x - x| ≤ δ) (hπ2 : ∀ x, A < |x| → π x = 0)
    (l : ℕ) [NeZero l] :
    ∫⁻ w, wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas ((empirical fun i : Fin l => ξ i w).meas.map π) ^ 4 ∂Pr +
        wassersteinEDist 4 r.meas (r.meas.map π) ^ 4 ≤
      ENNReal.ofReal (2 * δ ^ 4) + 2 * ∫⁻ x in {x : ℝ | A < |x|}, ENNReal.ofReal (x ^ 4) ∂r.meas ∧
    ∫⁻ w, wassersteinEDist 4 ((empirical fun i : Fin l => ξ i w).meas.map π) (r.meas.map π) ^ 4 ∂Pr ≤
      ENNReal.ofReal ((2 * A) ^ 4) * ∑ z ∈ G, ∫⁻ w, ENNReal.ofReal
        |(empirical fun i : Fin l => ξ i w).meas.real (π ⁻¹' {z}) - r.meas.real (π ⁻¹' {z})| ∂Pr ∧
    ENNReal.ofReal ((2 * A) ^ 4) * ∑ z ∈ G, ∫⁻ w, ENNReal.ofReal
        |(empirical fun i : Fin l => ξ i w).meas.real (π ⁻¹' {z}) - r.meas.real (π ⁻¹' {z})| ∂Pr ≤
      ENNReal.ofReal ((2 * A) ^ 4 * G.card / √l) := by
  have _ := h4
  have _ := h0
  have _ := hδ
  have mA : MeasurableSet {x : ℝ | A < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have ind (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) : ∫ t, s.indicator (fun _ => (1 : ℝ)) t ∂μ = μ.real s := by
    rw [integral_indicator hs]; simp
  have ms : ∀ z, MeasurableSet (π ⁻¹' {z}) := fun z => hπ (measurableSet_singleton z)
  have two : ENNReal.ofReal (2 * δ ^ 4) = ENNReal.ofReal (δ ^ 4) + ENNReal.ofReal (δ ^ 4) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · set F : ℝ → ℝ≥0∞ := {x : ℝ | A < |x|}.indicator fun x => ENNReal.ofReal (x ^ 4)
    have mF : Measurable F := (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 4)).indicator mA
    have b1 : ∫⁻ w, wassersteinEDist 4 (empirical fun i : Fin l => ξ i w).meas ((empirical fun i : Fin l => ξ i w).meas.map π) ^ 4 ∂Pr ≤
        ENNReal.ofReal (δ ^ 4) + ∫⁻ x in {x : ℝ | A < |x|}, ENNReal.ofReal (x ^ 4) ∂r.meas := by
      refine (lintegral_mono fun w => dist_rounding_le (empirical fun i : Fin l => ξ i w).meas hπ hπ1 hπ2).trans ?_
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one, ← lintegral_indicator mA]
      exact add_le_add le_rfl (lintegral_sample_average hξ mF l).le
    refine (add_le_add b1 (dist_rounding_le r.meas hπ hπ1 hπ2)).trans_eq ?_
    rw [two, two_mul]; abel
  · refine (lintegral_mono fun w => dist_rounded_le (empirical fun i : Fin l => ξ i w).meas r.meas hG hπ hπG).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact (lintegral_finsetSum' _ fun z _ => aemeasurable_weight_error hξ hi (ms z) l).le
  · rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity)]
    gcongr
    have k : ∀ z ∈ G, ∫⁻ w, ENNReal.ofReal |(empirical fun i : Fin l => ξ i w).meas.real (π ⁻¹' {z}) - r.meas.real (π ⁻¹' {z})| ∂Pr ≤ ENNReal.ofReal (1 / √l) := fun z _ => by
      have d := sample_deviation hξ hi (f := (π ⁻¹' {z}).indicator fun _ => (1 : ℝ)) (measurable_const.indicator (ms z)) ((memLp_const (1 : ℝ)).indicator (ms z).nullMeasurableSet) l
      simp only [ind _ (ms z)] at d
      refine d.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sqrt_div' _ (Nat.cast_nonneg l)]
      refine div_le_div_of_nonneg_right (Real.sqrt_le_one.2 ?_) (Real.sqrt_nonneg _)
      refine le_trans (le_of_eq ?_) (measureReal_le_one (μ := r.meas) (s := π ⁻¹' {z}))
      rw [← ind _ (ms z)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ π ⁻¹' {z} <;> simp only [ht, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> norm_num
    refine (Finset.sum_le_sum k).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_one_div (G.card : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end SGF.IterationText
