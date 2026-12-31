module
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.WaveHeat
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Functions with a compact frequency band

Support for the inversion of the Gaussian convolution (manuscript, l. 6425-6488 and l. 10066-10103). A superposition of
plane waves over any measure space is the Fourier transform of a finite measure on the frequencies with a phase: the phase
is disintegrated over the frequency. Hence bands are closed under sums, products and trigonometric polynomials. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {K K' m m' : ℝ} {f f' F u : E d → ℝ}

theorem norm_plane (s y : E d) : ‖Complex.exp (Complex.I * (⟪s, y⟫ : ℝ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem hasBand_of_measurable {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → E d} {C : Ω → ℂ} (hS : Measurable S)
    (hCm : Measurable C) (hC : Integrable C M) (hK : ∀ᵐ x ∂M, C x ≠ 0 → ‖S x‖ ≤ K) (hm : ∫ x, ‖C x‖ ∂M ≤ m)
    (hf : ∀ y, (f y : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪S x, y⟫ : ℝ)) * C x ∂M) : HasBand K m f := by
  set M' : Measure Ω := M.withDensity fun x => (‖C x‖₊ : ℝ≥0∞) with hM'
  have : IsFiniteMeasure M' := isFiniteMeasure_withDensity hC.2.ne
  let p : Ω → ℂ := fun x => C x / ‖C x‖
  have hp : Measurable p := hCm.div (Complex.measurable_ofReal.comp hCm.norm)
  have hp1 : ∀ x, ‖p x‖ ≤ 1 := fun x => by
    simp only [p, norm_div, Complex.norm_real, norm_norm]; exact div_self_le_one _
  let q : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then z else 0
  have hq : Measurable q := Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hq1 : ∀ z, ‖q z‖ ≤ 1 := fun z => by simp only [q]; split_ifs with h; exacts [h, by simp]
  have hSp : Measurable fun x => (S x, p x) := hS.prodMk hp
  set ρ : Measure (E d × ℂ) := M'.map fun x => (S x, p x) with hρ
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  let θ : E d → ℂ := fun ξ => ∫ z, q z ∂(ρ.condKernel ξ)
  have hθm : Measurable θ :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := ρ.condKernel) (f := fun x : E d × ℂ => q x.2)
      (hq.comp measurable_snd).stronglyMeasurable).measurable
  have hfst : ρ.fst = M'.map S := by rw [hρ]; exact Measure.fst_map_prodMk hS hp
  refine ⟨ρ.fst, θ, inferInstance, hθm, fun ξ => ?_, ?_, ?_, fun y => ?_⟩
  · refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ hq1)).trans ?_
    simp
  · rw [hfst, Measure.map_apply hS Metric.isClosed_closedBall.measurableSet.compl, hM',
      withDensity_apply _ (hS Metric.isClosed_closedBall.measurableSet.compl)]
    refine (setLIntegral_congr_fun_ae (hS Metric.isClosed_closedBall.measurableSet.compl) (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hK] with x hx hx'
    by_contra h
    simp only [ENNReal.coe_eq_zero, nnNorm_eq_zero] at h
    simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff] at hx'
    exact hx' (hx h)
  · rw [hfst, Measure.map_apply hS MeasurableSet.univ, preimage_univ, hM', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h := ofReal_integral_eq_lintegral_ofReal hC.norm (ae_of_all _ fun x => norm_nonneg _)
    have h2 : ∫⁻ x, (‖C x‖₊ : ℝ≥0∞) ∂M = ENNReal.ofReal (∫ x, ‖C x‖ ∂M) := by
      rw [h]; exact lintegral_congr fun x => by rw [ofReal_norm]; rfl
    rw [h2]; exact ENNReal.ofReal_le_ofReal hm
  · have he : Measurable fun s : E d => Complex.exp (Complex.I * (⟪s, y⟫ : ℝ)) := by fun_prop
    have hG : Measurable fun x : E d × ℂ => Complex.exp (Complex.I * (⟪x.1, y⟫ : ℝ)) * q x.2 :=
      (he.comp measurable_fst).mul (hq.comp measurable_snd)
    have hGi : ∀ (ρ' : Measure (E d × ℂ)) [IsFiniteMeasure ρ'],
        Integrable (fun x : E d × ℂ => Complex.exp (Complex.I * (⟪x.1, y⟫ : ℝ)) * q x.2) ρ' := fun ρ' _ =>
      (integrable_const (1 : ℝ)).mono' hG.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [norm_mul, norm_plane, one_mul]; exact hq1 _)
    have h1 : ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ρ.fst =
        ∫ x, Complex.exp (Complex.I * (⟪x.1, y⟫ : ℝ)) * q x.2 ∂ρ := by
      conv_rhs => rw [← ρ.disintegrate ρ.condKernel]
      rw [Measure.integral_compProd (hGi _)]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      exact (integral_const_mul _ _).symm
    rw [h1, hρ, integral_map hSp.aemeasurable hG.aestronglyMeasurable, hM',
      integral_withDensity_eq_integral_smul hCm.nnNorm, hf]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hqp : q (p x) = p x := ite_eq_left (hp1 x)
    simp only [hqp, NNReal.smul_def, coe_nnNorm, Complex.real_smul, p]
    rcases eq_or_ne (C x) 0 with h | h
    · simp [h]
    · have : (‖C x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      field_simp

/-- a superposition of plane waves with integrable amplitudes and frequencies in a ball has a band -/
theorem hasBand_of_integral {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → E d} {C : Ω → ℂ} (hS : Measurable S) (hC : Integrable C M)
    (hK : ∀ᵐ x ∂M, C x ≠ 0 → ‖S x‖ ≤ K) (hm : ∫ x, ‖C x‖ ∂M ≤ m) (hf : ∀ y, (f y : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪S x, y⟫ : ℝ)) * C x ∂M) :
    HasBand K m f := by
  have h := hC.1.ae_eq_mk
  refine hasBand_of_measurable hS hC.1.stronglyMeasurable_mk.measurable (hC.congr h) ?_ (le_of_eq_of_le ?_ hm) fun y => (hf y).trans ?_
  · filter_upwards [h, hK] with x h1 h2 h3 using h2 (h1 ▸ h3)
  · exact integral_congr_ae (h.symm.mono fun x hx => congrArg norm hx)
  · exact integral_congr_ae (h.mono fun x hx => by beta_reduce; rw [hx])

theorem _root_.SGF.FactorRep.hasBand {ν : Measure (E d)} {θ : E d → ℂ} (h : FactorRep ν θ K u) : HasBand K (ν.real univ) u :=
  have := h.finite
  ⟨ν, θ, h.finite, h.meas, h.phase, h.band, (ofReal_measureReal (measure_ne_top ν _)).ge, h.fourier⟩

theorem _root_.SGF.Arr.HasBand.exists_factorRep (h : HasBand K m f) (hK : 0 ≤ K) (hm : 0 ≤ m) : ∃ ν θ, FactorRep ν θ K f ∧ ν.real univ ≤ m := by
  obtain ⟨ν, θ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ν, θ, ⟨h1, h2, h3, hK, h4, h6⟩, ENNReal.toReal_le_of_le_ofReal hm h5⟩

theorem _root_.SGF.Arr.HasBand.mono (h : HasBand K m f) (hK : K ≤ K') (hm : m ≤ m') : HasBand K' m' f := by
  obtain ⟨ν, θ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ν, θ, h1, h2, h3, measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall hK)) h4,
    h5.trans (ENNReal.ofReal_le_ofReal hm), h6⟩

/-- the data of a band as a plane wave superposition -/
theorem _root_.SGF.Arr.HasBand.exists_amplitude (h : HasBand K m f) (hm : 0 ≤ m) : ∃ (ν : Measure (E d)) (θ : E d → ℂ), IsFiniteMeasure ν ∧
    Measurable θ ∧ (∀ ξ, ‖θ ξ‖ ≤ 1) ∧ Integrable θ ν ∧ (∀ᵐ ξ ∂ν, ‖ξ‖ ≤ K) ∧ ν.real univ ≤ m ∧ ∫ ξ, ‖θ ξ‖ ∂ν ≤ m ∧
    ∀ y, (f y : ℂ) = ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y⟫ : ℝ)) * θ ξ ∂ν := by
  obtain ⟨ν, θ, h1, h2, h3, h4, h5, h6⟩ := h
  have hi : Integrable θ ν := (integrable_const (1 : ℝ)).mono' h2.aestronglyMeasurable (ae_of_all _ h3)
  have h7 : ν.real univ ≤ m := ENNReal.toReal_le_of_le_ofReal hm h5
  have h8 : ∀ᵐ ξ ∂ν, ξ ∈ Metric.closedBall (0 : E d) K := mem_ae_iff.2 h4
  refine ⟨ν, θ, h1, h2, h3, hi, h8.mono fun x hx => by simpa using hx, h7, ?_, h6⟩
  refine (integral_mono hi.norm (integrable_const 1) h3).trans ?_
  simpa using h7

theorem hasBand_zero (hf : ∀ y, f y = 0) : HasBand K m f :=
  ⟨0, fun _ => 0, inferInstance, measurable_const, by simp, by simp, by simp, by simp [hf]⟩

/-- the sum of two superpositions of plane waves over different measure spaces -/
theorem hasBand_add_integral {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {M : Measure Ω} {M' : Measure Ω'} {S : Ω → E d} {S' : Ω' → E d}
    {C : Ω → ℂ} {C' : Ω' → ℂ} (hS : Measurable S) (hS' : Measurable S') (hC : Integrable C M) (hC' : Integrable C' M') (hK : ∀ᵐ x ∂M, C x ≠ 0 → ‖S x‖ ≤ K)
    (hK' : ∀ᵐ x ∂M', C' x ≠ 0 → ‖S' x‖ ≤ K) (hm : ∫ x, ‖C x‖ ∂M + ∫ x, ‖C' x‖ ∂M' ≤ m)
    (hf : ∀ y, (f y : ℂ) = ∫ x, Complex.exp (Complex.I * (⟪S x, y⟫ : ℝ)) * C x ∂M + ∫ x, Complex.exp (Complex.I * (⟪S' x, y⟫ : ℝ)) * C' x ∂M') :
    HasBand K m f := by
  have hl : MeasurableEmbedding (Sum.inl : Ω → Ω ⊕ Ω') := ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩
  have hr : MeasurableEmbedding (Sum.inr : Ω' → Ω ⊕ Ω') := ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩
  have hsp : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Ω ⊕ Ω' → G), Integrable (fun x => F (Sum.inl x)) M → Integrable (fun x => F (Sum.inr x)) M' →
      Integrable F (M.map Sum.inl + M'.map Sum.inr) ∧ ∫ x, F x ∂(M.map Sum.inl + M'.map Sum.inr) = ∫ x, F (Sum.inl x) ∂M + ∫ x, F (Sum.inr x) ∂M' := by
    intro G _ _ F i1 i2
    have j1 : Integrable F (M.map Sum.inl) := hl.integrable_map_iff.2 i1
    have j2 : Integrable F (M'.map Sum.inr) := hr.integrable_map_iff.2 i2
    exact ⟨j1.add_measure j2, by rw [integral_add_measure j1 j2, hl.integral_map, hr.integral_map]⟩
  refine hasBand_of_integral (M := M.map Sum.inl + M'.map Sum.inr) (S := Sum.elim S S') (C := Sum.elim C C')
    (hS.sumElim hS') (hsp (Sum.elim C C') hC hC').1 ?_ ?_ fun y => ?_
  · rw [ae_add_measure_iff]
    exact ⟨hl.ae_map_iff.2 hK, hr.ae_map_iff.2 hK'⟩
  · rw [(hsp (fun x => ‖Sum.elim C C' x‖) hC.norm hC'.norm).2]; exact hm
  · rw [(hsp (fun x => Complex.exp (Complex.I * (⟪Sum.elim S S' x, y⟫ : ℝ)) * Sum.elim C C' x)
      (integrable_wave_integrand hS.aestronglyMeasurable hC y) (integrable_wave_integrand hS'.aestronglyMeasurable hC' y)).2]
    exact hf y

theorem _root_.SGF.Arr.HasBand.add (h : HasBand K m f) (h' : HasBand K m' f') (hm : 0 ≤ m) (hm' : 0 ≤ m') : HasBand K (m + m') (fun y => f y + f' y) := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, -, h7, h6⟩ := h.exists_amplitude hm
  obtain ⟨ν', θ', h1', h2', h3', hi', hK', -, h7', h6'⟩ := h'.exists_amplitude hm'
  refine hasBand_add_integral (S := fun x => x) (S' := fun x => x) measurable_id measurable_id hi hi' (hK.mono fun x hx _ => hx) (hK'.mono fun x hx _ => hx)
    (add_le_add h7 h7') fun y => ?_
  push_cast; rw [h6, h6']

/-- the real part of a superposition of plane waves has a band -/
theorem hasBand_re {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {S : Ω → E d} {C : Ω → ℂ} (hS : Measurable S) (hC : Integrable C M)
    (hK : ∀ᵐ x ∂M, C x ≠ 0 → ‖S x‖ ≤ K) (hm : ∫ x, ‖C x‖ ∂M ≤ m) : HasBand K m (rwave M S C) := by
  have hC' : Integrable (fun x => (starRingEnd ℂ) (C x)) M := Complex.conjLIE.integrable_comp_iff.2 hC
  refine hasBand_add_integral (S := S) (S' := fun x => -S x) (C := fun x => C x / 2) (C' := fun x => (starRingEnd ℂ) (C x) / 2) hS hS.neg (hC.div_const 2)
    (hC'.div_const 2) (hK.mono fun x hx h => hx fun h0 => h (by simp [h0])) (hK.mono fun x hx h => by rw [norm_neg]; exact hx fun h0 => h (by simp [h0]))
    ?_ fun y => ?_
  · simp only [norm_div, RCLike.norm_conj, integral_div]
    rw [show ‖(2 : ℂ)‖ = 2 by simp]; linarith
  · have h1 : ∫ x, Complex.exp (Complex.I * (⟪S x, y⟫ : ℝ)) * (C x / 2) ∂M = wave M S C y / 2 := by
      rw [wave, ← integral_div]; congr 1; funext x; ring
    have h2 : ∫ x, Complex.exp (Complex.I * (⟪-S x, y⟫ : ℝ)) * ((starRingEnd ℂ) (C x) / 2) ∂M = (starRingEnd ℂ) (wave M S C y) / 2 := by
      rw [wave, ← integral_conj, ← integral_div]; congr 1; funext x
      have h3 : (starRingEnd ℂ) (Complex.exp (Complex.I * (⟪S x, y⟫ : ℝ))) = Complex.exp (Complex.I * (⟪-S x, y⟫ : ℝ)) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left]; push_cast; congr 1; ring
      rw [map_mul, h3]; ring
    rw [h1, h2, rwave, ← add_div, Complex.add_conj]; push_cast; ring

theorem _root_.SGF.Arr.HasBand.const_mul (h : HasBand K m f) (hm : 0 ≤ m) (c : ℝ) : HasBand K (|c| * m) (fun y => c * f y) := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, -, h7, h6⟩ := h.exists_amplitude hm
  refine hasBand_of_integral (M := ν) (S := fun x => x) (C := fun x => c * θ x) measurable_id (hi.const_mul _) (hK.mono fun x hx _ => hx) ?_ fun y => ?_
  · simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [integral_const_mul]; gcongr
  · push_cast; rw [h6, ← integral_const_mul]; congr 1; funext x; ring

theorem _root_.SGF.Arr.HasBand.sub (h : HasBand K m f) (h' : HasBand K m' f') (hm : 0 ≤ m) (hm' : 0 ≤ m') : HasBand K (m + m') (fun y => f y - f' y) := by
  have := h.add (h'.const_mul hm' (-1)) hm (by positivity)
  simpa [sub_eq_add_neg] using this

theorem hasBand_sum {ι : Type*} (F : Finset ι) {f : ι → E d → ℝ} {m : ι → ℝ} (hm : ∀ i ∈ F, 0 ≤ m i) (h : ∀ i ∈ F, HasBand K (m i) (f i)) :
    HasBand K (∑ i ∈ F, m i) (fun y => ∑ i ∈ F, f i y) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact hasBand_zero (by simp)
  | insert i F hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hm j (Finset.mem_insert_of_mem hj)) fun j hj => h j (Finset.mem_insert_of_mem hj))
      (hm i (Finset.mem_insert_self _ _)) (Finset.sum_nonneg fun j hj => hm j (Finset.mem_insert_of_mem hj))

theorem _root_.SGF.Arr.HasBand.mul (h : HasBand K m f) (h' : HasBand K' m' f') (hm : 0 ≤ m) (hm' : 0 ≤ m') :
    HasBand (K + K') (m * m') (fun y => f y * f' y) := by
  obtain ⟨ν, θ, h1, h2, h3, hi, hK, -, h7, h6⟩ := h.exists_amplitude hm
  obtain ⟨ν', θ', h1', h2', h3', hi', hK', -, h7', h6'⟩ := h'.exists_amplitude hm'
  refine hasBand_of_integral (M := ν.prod ν') (S := fun x => x.1 + x.2) (C := fun x => θ x.1 * θ' x.2) (measurable_fst.add measurable_snd)
    (hi.mul_prod hi') ?_ ?_ fun y => ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hK, Measure.quasiMeasurePreserving_snd.ae hK'] with x h1 h2 _
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · simp_rw [norm_mul]
    rw [integral_prod_mul (fun x => ‖θ x‖) fun x => ‖θ' x‖]
    exact mul_le_mul h7 h7' (integral_nonneg fun x => norm_nonneg _) hm
  · push_cast; rw [h6, h6', ← integral_prod_mul]
    congr 1; funext x
    rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

/-- `P_t` after a linear map `B` with adjoint `B'`; only the lengths `‖B' l‖` enter -/
theorem hasBand_trigPoly {𝓛 : Submodule ℤ (E d)} {n₀ S : ℝ} {P : E d → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) {B : E d → E d} {B' : E d → E d}
    (hB : ∀ l y, ⟪l, B y⟫ = ⟪B' l, y⟫) (hK : ∀ l, ‖l‖ ^ 2 ≤ n₀ → ‖B' l‖ ≤ K) : HasBand K S (fun y => P (B y)) := by
  obtain ⟨F, c, h1, h2, h3⟩ := hP
  refine hasBand_of_integral (Ω := F) (M := Measure.count) (S := fun l => B' l) (C := fun l => c l) (Measurable.of_discrete) (Integrable.of_finite)
    (ae_of_all _ fun l _ => hK _ (h1 l l.2).2) ?_ fun y => ?_
  · rw [integral_count, Finset.sum_coe_sort F fun l => ‖c l‖]; exact h2
  · rw [h3, integral_count, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hB, mul_comm]
end SGF.Cut
