module
public import SinkhornGradientFlow.Strict.RowPotential
public import SinkhornGradientFlow.GaussianTarget.CrossEntropy

/-! # The entropies of the rows, l. 5590–5595, the comparison of the self potentials, l. 5605–5608, and the positive definite
kernel, l. 5611–5615 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p q s : PTwo V}

/-- l. 5590–5595: the entropies of the rows of a coupling with respect to the rows built from `g`; here `g = -ε log v`,
`rowPotential ε p g = ε log F_*` -/
theorem row_entropy_identity {π : Measure (V × V)} [IsFiniteMeasure π] (hπ : IsCoupling π q.meas p.meas) {g : V → ℝ} (hg : Measurable g)
    (ig : Integrable g p.meas) (hR : ∀ x, Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) p.meas)
    (iF : Integrable (rowPotential ε p g) q.meas) :
    (∫⁻ x, klDiv (π.condKernel x) (rowLaw ε p g x) ∂q.meas = ⊤ ↔ klDiv π (q.meas.prod p.meas) = ⊤) ∧
    (klDiv π (q.meas.prod p.meas) ≠ ⊤ →
      ε.1 * (∫⁻ x, klDiv (π.condKernel x) (rowLaw ε p g x) ∂q.meas).toReal =
        ε.1 * (klDiv π (q.meas.prod p.meas)).toReal - ∫ z, ⟪z.1, z.2⟫ ∂π + ∫ x, rowPotential ε p g x ∂q.meas +
          ∫ y, g y ∂p.meas) := by
  have hε := ε.2
  have hP := hπ.isProbabilityMeasure
  have hF := measurable_rowPotential ε p hg
  have hK : IsMarkovKernel (rowKernel ε p hg) := ⟨fun x => isProbabilityMeasure_tilted (hR x)⟩
  have hf : π.fst = q.meas := hπ.fst_eq
  have h1 := klDiv_compProd_right (μ := q.meas) (κ := π.condKernel) (η := rowKernel ε p hg)
  have h2 : q.meas ⊗ₘ π.condKernel = π := by rw [← hf]; exact π.disintegrate _
  rw [h2] at h1
  simp only [rowKernel_apply] at h1
  rw [← h1]
  have hS : q.meas ⊗ₘ rowKernel ε p hg = (q.meas.prod p.meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - rowPotential ε p g z.1 - g z.2) / ε.1)) := by
    ext A hA
    rw [Measure.compProd_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [rowKernel_apply, rowLaw, tilted_apply' _ _ (measurable_prodMk_left hA), ← lintegral_indicator (measurable_prodMk_left hA)]
    refine lintegral_congr fun y => ?_
    by_cases h : (x, y) ∈ A
    · rw [indicator_of_mem (show y ∈ Prod.mk x ⁻¹' A from h), indicator_of_mem h, ← exp_rowPotential (hR x), ← Real.exp_sub]
      congr 2; ring
    · rw [indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' A from h), indicator_of_notMem h]
  have i1 := integrable_inner_of_isCoupling hπ
  have i2 : Integrable (fun z : V × V => rowPotential ε p g z.1) π := hπ.integrable_comp_fst iF
  have i3 : Integrable (fun z : V × V => g z.2) π := hπ.integrable_comp_snd ig
  have hφ : Measurable fun z : V × V => (⟪z.1, z.2⟫ - rowPotential ε p g z.1 - g z.2) / ε.1 := by fun_prop
  have h3 := klDiv_withDensity_exp (π := π) hφ hS (((i1.sub i2).sub i3).div_const ε.1)
  refine ⟨h3.1, fun hne => ?_⟩
  have e1 := h3.2 hne
  have e2 : ∫ z, (⟪z.1, z.2⟫ - rowPotential ε p g z.1 - g z.2) / ε.1 ∂π =
      (∫ z, ⟪z.1, z.2⟫ ∂π - ∫ x, rowPotential ε p g x ∂q.meas - ∫ y, g y ∂p.meas) / ε.1 := by
    have i4 : Integrable (fun z : V × V => ⟪z.1, z.2⟫ - rowPotential ε p g z.1) π := i1.sub i2
    rw [integral_div, integral_sub i4 i3, integral_sub i1 i2, hπ.integral_comp_fst hF.aestronglyMeasurable,
      hπ.integral_comp_snd hg.aestronglyMeasurable]
  rw [e1, e2]
  field_simp; ring

/-- l. 5605–5608: comparison of the self potentials, with the middle term -/
theorem self_potential_comparison {φ f : V → ℝ} (hφ : IsDualPair ε q q φ φ) (hf : IsDualPair ε s s f f)
    (iF : Integrable (rowPotential ε s f) q.meas) :
    ∫ x, (rowPotential ε s f x - φ x) / ε.1 ∂q.meas ≤
      Real.log (∫ z, Real.exp ((⟪z.1, z.2⟫ - φ z.1 - f z.2) / ε.1) ∂(q.meas.prod s.meas)) ∧
    Real.log (∫ z, Real.exp ((⟪z.1, z.2⟫ - φ z.1 - f z.2) / ε.1) ∂(q.meas.prod s.meas)) ≤ 0 := by
  have hε := ε.2
  obtain ⟨h1, h2⟩ := hφ.integrable_and_integral_exp_le_one hf
  have h0 : 0 < ∫ z, Real.exp ((⟪z.1, z.2⟫ - φ z.1 - f z.2) / ε.1) ∂(q.meas.prod s.meas) := integral_exp_pos h1
  refine ⟨?_, Real.log_nonpos h0.le h2⟩
  have hR := fun x => (hf.rowFinite (.inr rfl) x).1
  have e : ∀ x, ∫ y, Real.exp ((⟪x, y⟫ - φ x - f y) / ε.1) ∂s.meas = Real.exp ((rowPotential ε s f x - φ x) / ε.1) := fun x => by
    rw [sub_div, Real.exp_sub, exp_rowPotential (hR x), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← Real.exp_sub]; congr 1; ring
  have i1 : Integrable (fun x => (rowPotential ε s f x - φ x) / ε.1) q.meas := (iF.sub hφ.integrable.1).div_const _
  have i2 : Integrable (fun x => Real.exp ((rowPotential ε s f x - φ x) / ε.1)) q.meas := by
    simpa only [e] using h1.integral_prod_left
  rw [Real.le_log_iff_exp_le h0, integral_prod _ h1]
  simp only [e]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) i1 i2

/-- l. 5611–5615: the kernel is positive definite; the square of the tensor norm is written in coordinates -/
theorem exp_kernel_quadratic_form {d : ℕ} (ε : Coeff) {N : ℕ} (c : Fin N → ℝ) (x : Fin N → E d) :
    HasSum (fun j : ℕ => 1 / ((j.factorial : ℝ) * ε.1 ^ j) * ∑ k : Fin j → Fin d, (∑ i, c i * ∏ l, x i (k l)) ^ 2)
      (∑ i, ∑ i', c i * c i' * Real.exp (⟪x i, x i'⟫ / ε.1)) := by
  have h1 : ∀ i i', HasSum (fun j : ℕ => c i * c i' * ((⟪x i, x i'⟫ / ε.1) ^ j / (j.factorial : ℝ)))
      (c i * c i' * Real.exp (⟪x i, x i'⟫ / ε.1)) := fun i i' => by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (⟪x i, x i'⟫ / ε.1)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have h2 := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun i' _ => h1 i i'
  convert h2 using 1
  funext j
  have h3 : ∀ i i', ⟪x i, x i'⟫ ^ j = ∑ k : Fin j → Fin d, (∏ l, x i (k l)) * ∏ l, x i' (k l) := fun i i' => by
    have e : ⟪x i, x i'⟫ = ∑ m, x i m * x i' m := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]
    rw [e, ← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun k _ => Finset.prod_mul_distrib
  have h4 : ∀ k : Fin j → Fin d, (∑ i, c i * ∏ l, x i (k l)) ^ 2 =
      ∑ i, ∑ i', c i * c i' * ((∏ l, x i (k l)) * ∏ l, x i' (k l)) := fun k => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  simp only [h4]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.mul_sum, ← h3, div_pow]
  have := ε.2.ne'
  field_simp

end SGF
